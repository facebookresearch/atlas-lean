/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.ImaginarySplits

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# Split Orbit-Finiteness for Non-Distributive Modular Closure Systems

`DclSystem` (`CSLibExt.Foundations.Nominal.DclSupport`) axiomatizes **unary** (distributive)
deductive closures `dcl(A ∪ B) = dcl(A) ∪ dcl(B)`, which covers equality atoms `(ℕ, =)` and
finite-depth equivalence hierarchies `(ℕ^(d+1), =₁, …, =_d, =)`. In oligomorphic `ω`-stable
structures with nontrivial algebraic geometry — most fundamentally the infinite-dimensional vector
spaces `(𝔽_q^(ℕ), +, (λ ·)_{λ ∈ 𝔽_q}, 0)` that form the non-trivial building blocks in the
Cherlin–Harrington–Lachlan classification — algebraic closure `cl(S) = span(S)` is
**non-distributive**: `span(A ∪ B)` strictly exceeds `span(A) ∪ span(B)`.

This module generalizes Klin, Lasota, and Toruńczyk's split theorem (Lemmas 1, 2, and 3 of
FoSSaCS 2021) to **non-distributive modular closure systems** (`ModClosureSystem G Imag`), where
`cl : Finset Imag → Finset Imag` is an arbitrary `G`-equivariant finitary closure operator obeying:
* bounded closure size `|cl S| ≤ clBound |S|` (locally finite `acl^eq`),
* stabilizer intersection on `cl`-closed sets,
* non-forking movement (`exists_fresh`) and profile amalgamation (`exists_fixing_eq_of_agree`) on
  `cl`-closed sets,
* the **modular drop property** (`modular_drop`): when `C ⊆ C'` and `H` are `cl`-closed and
  `C' ∩ cl(C ∪ H) ⊄ C`, some `h ∈ H \ C` lies in `C'` (which holds in every module / vector space by
  writing `z = c + h ∈ C' ∩ (C + H)` with `z ∉ C`, yielding `h = z - c ∈ H ∩ (C' \ C)`),
* universal `cl`-closed containers (`exists_universal`).

## Main definitions and results

* `ModClosureSystem G Imag`: non-distributive modular closure system on `(G, Imag)`.
* `ModClosureSystem.clSupp`: unique least `cl`-closed finite support of any element of a
  `DclNominalSet G Imag X`.
* `ModClosureSystem.hasAtMostOrbits_add_constants`: constant-expansion orbit bound for
  `ModClosureSystem`, bounding `dclFixing G (cl (G₀ ∪ T))`-orbits by
  `m * (clBound (c₀ + t) + 1) ^ d`.
* `ModClosureSystem.splits_clSupp_card_le`: closed support bound `(sys.clSupp U).card` for every
  split `(U, V)` of `ℱ`.
* `ModClosureSystem.hasAtMostOrbits_splits`, `ModClosureSystem.orbitFinite_splits`,
  `ModClosureSystem.modGenSuppBound_pow2_le_pow`, and
  `ModClosureSystem.modSplitOrbitBound_pow2_le_elementary`: orbit-finiteness of splits with
  explicit computable bound `modSplitOrbitBound` and fixed-height elementary growth for
  `clBound = (2 ^ ·)`.
-/

@[expose] public section

namespace Cslib.Nominal

open scoped Pointwise

/-- A **non-distributive modular closure system** for a group `G` acting on `Imag`: an equivariant,
monotone, idempotent finitary closure operator `cl : Finset Imag → Finset Imag` with bounded finite
closures, closed-set support intersection, fresh movement, profile patching, the modular drop law,
and bounded universal closed containers. -/
structure ModClosureSystem (G Imag : Type*) [Group G] [MulAction G Imag] [DecidableEq Imag] where
  /-- Finitary closure operator on finite sets of imaginaries (need not distribute over `∪`). -/
  cl : Finset Imag → Finset Imag
  /-- Extensivity: `S ⊆ cl S`. -/
  subset_cl : ∀ S : Finset Imag, S ⊆ cl S
  /-- Monotonicity: `S ⊆ T → cl S ⊆ cl T`. -/
  cl_mono : ∀ {S T : Finset Imag}, S ⊆ T → cl S ⊆ cl T
  /-- Idempotence: `cl (cl S) = cl S`. -/
  cl_idem : ∀ S : Finset Imag, cl (cl S) = cl S
  /-- `G`-equivariance of `cl`. -/
  cl_smul : ∀ (g : G) (S : Finset Imag), cl (S.image (g • ·)) = (cl S).image (g • ·)
  /-- Fixing `S` pointwise fixes `cl S` pointwise. -/
  smul_eq_of_mem_cl : ∀ {g : G} {S : Finset Imag} {v : Imag},
    (∀ u ∈ S, g • u = u) → v ∈ cl S → g • v = v
  /-- Cardinality upper bound for `cl S` as a function of `S.card`. -/
  clBound : ℕ → ℕ
  /-- Monotonicity of `clBound`. -/
  clBound_mono : Monotone clBound
  /-- Locally finite closure bound: `(cl S).card ≤ clBound S.card`. -/
  card_cl_le : ∀ S : Finset Imag, (cl S).card ≤ clBound S.card
  /-- Stabilizer intersection on `cl`-closed sets. -/
  support_inter : ∀ {U S : Finset Imag}, cl U = U → cl S = S →
    ∀ g : G, (∀ u ∈ U, u ∈ S → g • u = u) →
      g ∈ Subgroup.closure ({σ : G | ∀ u ∈ U, σ • u = u} ∪ {σ : G | ∀ u ∈ S, σ • u = u})
  /-- Moving `A \ C` disjointly from `B \ C` over a `cl`-closed base `C`. -/
  exists_fresh : ∀ {C A B : Finset Imag}, cl C = C → cl A = A → cl B = B →
    ∃ g : G, (∀ c ∈ C, g • c = c) ∧ Disjoint ((A \ C).image (g • ·)) (B \ C)
  /-- Profile amalgamation for `cl`-closed sets `B` and `A`. -/
  exists_fixing_eq_of_agree : ∀ {B A : Finset Imag}, cl B = B → cl A = A →
    ∀ g₁ g₂ : G,
      (∀ u ∈ A, (g₁ • u ∈ B ↔ g₂ • u ∈ B) ∧ (g₁ • u ∈ B → g₁ • u = g₂ • u)) →
        ∃ σ : G, (∀ b ∈ B, σ • b = b) ∧ ∀ u ∈ A, σ • (g₁ • u) = g₂ • u
  /-- Modular drop property: if `C ⊆ C'` and `H` are `cl`-closed and `C' ∩ cl (C ∪ H) ⊄ C`, then
  `H \ C` meets `C'`. -/
  modular_drop : ∀ {C C' H : Finset Imag}, cl C = C → cl C' = C' → cl H = H → C ⊆ C' →
    ¬ (C' ∩ cl (C ∪ H) ⊆ C) → ∃ h ∈ H, h ∈ C' ∧ h ∉ C
  /-- Size bound for universal `cl`-closed containers. -/
  univBound : ℕ → ℕ
  /-- Every `cl`-closed set of size `≤ N` embeds via `G` into a universal `cl`-closed set `S₀` of
  size `≤ univBound N`. -/
  exists_universal : ∀ N : ℕ, ∃ S₀ : Finset Imag, cl S₀ = S₀ ∧ S₀.card ≤ univBound N ∧
    ∀ S : Finset Imag, cl S = S → S.card ≤ N → ∃ g : G, S.image (g • ·) ⊆ S₀

namespace ModClosureSystem

section LeastSupport

variable {G Imag X : Type*} [Group G] [MulAction G Imag] [DecidableEq Imag]

/-- A finite set `S` is `cl`-closed when `sys.cl S = S`. -/
def IsClosed (sys : ModClosureSystem G Imag) (S : Finset Imag) : Prop :=
  sys.cl S = S

theorem isClosed_cl (sys : ModClosureSystem G Imag) (S : Finset Imag) :
    sys.IsClosed (sys.cl S) :=
  sys.cl_idem S

theorem IsClosed.inter {sys : ModClosureSystem G Imag} {U V : Finset Imag}
    (hU : sys.IsClosed U) (hV : sys.IsClosed V) : sys.IsClosed (U ∩ V) := by
  apply Finset.Subset.antisymm _ (sys.subset_cl _)
  exact Finset.subset_inter ((sys.cl_mono Finset.inter_subset_left).trans hU.le)
    ((sys.cl_mono Finset.inter_subset_right).trans hV.le)

theorem IsClosed.image_smul {sys : ModClosureSystem G Imag} {S : Finset Imag}
    (hS : sys.IsClosed S) (g : G) : sys.IsClosed (S.image (g • ·)) := by
  change sys.cl (S.image (g • ·)) = S.image (g • ·)
  rw [sys.cl_smul, hS]

theorem cl_eq_of_subset_of_isClosed {sys : ModClosureSystem G Imag} {S T : Finset Imag}
    (hST : S ⊆ T) (hT : sys.IsClosed T) : sys.cl S ⊆ T :=
  (sys.cl_mono hST).trans hT.le

section Action

variable [MulAction G X]

theorem supports_cl_iff (sys : ModClosureSystem G Imag) {S : Finset Imag} {x : X} :
    MulAction.Supports G (sys.cl S : Set Imag) x ↔
      MulAction.Supports G (S : Set Imag) x := by
  refine ⟨fun h g hg => h g fun {v} hv =>
    sys.smul_eq_of_mem_cl (fun u hu => hg (Finset.mem_coe.mpr hu)) (Finset.mem_coe.mp hv),
    fun h => h.mono (Finset.coe_subset.mpr (sys.subset_cl S))⟩

theorem IsClosed.supports_inter {sys : ModClosureSystem G Imag} {U S : Finset Imag}
    (hU : sys.IsClosed U) (hS : sys.IsClosed S) {x : X}
    (hxU : MulAction.Supports G (U : Set Imag) x)
    (hxS : MulAction.Supports G (S : Set Imag) x) :
    MulAction.Supports G ((U ∩ S : Finset Imag) : Set Imag) x := by
  intro g hg
  have hmem := sys.support_inter hU hS g fun u huU huS =>
    hg (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨huU, huS⟩))
  clear hg
  induction hmem using Subgroup.closure_induction with
  | mem σ hσ =>
    rcases hσ with hσ | hσ
    · exact hxU σ fun {u} hu => hσ u (Finset.mem_coe.mp hu)
    · exact hxS σ fun {u} hu => hσ u (Finset.mem_coe.mp hu)
  | one => exact one_smul G x
  | mul σ τ _ _ ih₁ ih₂ => rw [mul_smul, ih₂, ih₁]
  | inv σ _ ih => rw [inv_smul_eq_iff, ih]

variable [DclNominalSet G Imag X]

theorem exists_closed_support (sys : ModClosureSystem G Imag) (x : X) :
    ∃ n, ∃ S : Finset Imag,
      sys.IsClosed S ∧ S.card = n ∧ MulAction.Supports G (S : Set Imag) x := by
  obtain ⟨S, hS⟩ := DclNominalSet.finiteSupport (G := G) (Imag := Imag) x
  exact ⟨(sys.cl S).card, sys.cl S, sys.isClosed_cl S, rfl, (sys.supports_cl_iff).mpr hS⟩

/-- Unique least `cl`-closed finite support of `x`. -/
noncomputable def clSupp (sys : ModClosureSystem G Imag) (x : X) : Finset Imag := by
  classical
  exact (Nat.find_spec (sys.exists_closed_support x)).choose

theorem clSupp_spec (sys : ModClosureSystem G Imag) (x : X) :
    sys.IsClosed (sys.clSupp x) ∧ (sys.clSupp x).card =
      (by classical exact Nat.find (sys.exists_closed_support x)) ∧
      MulAction.Supports G (sys.clSupp x : Set Imag) x := by
  classical
  exact (Nat.find_spec (sys.exists_closed_support x)).choose_spec

theorem isClosed_clSupp (sys : ModClosureSystem G Imag) (x : X) :
    sys.IsClosed (sys.clSupp x) :=
  (sys.clSupp_spec x).1

theorem clSupp_supports (sys : ModClosureSystem G Imag) (x : X) :
    MulAction.Supports G (sys.clSupp x : Set Imag) x :=
  (sys.clSupp_spec x).2.2

/-- Every `cl`-closed finite support of `x` contains `sys.clSupp x`. -/
theorem clSupp_subset_of_isClosed (sys : ModClosureSystem G Imag) {x : X} {T : Finset Imag}
    (hT : sys.IsClosed T) (hsup : MulAction.Supports G (T : Set Imag) x) :
    sys.clSupp x ⊆ T := by
  classical
  by_contra hnot
  have hlt : (sys.clSupp x ∩ T).card < (sys.clSupp x).card :=
    Finset.card_lt_card ⟨Finset.inter_subset_left,
      fun h => hnot (h.trans Finset.inter_subset_right)⟩
  rw [(sys.clSupp_spec x).2.1] at hlt
  exact Nat.find_min (sys.exists_closed_support x) hlt
    ⟨sys.clSupp x ∩ T, (sys.isClosed_clSupp x).inter hT, rfl,
      (sys.isClosed_clSupp x).supports_inter hT (sys.clSupp_supports x) hsup⟩

/-- For any finite support `S` of `x`, `sys.clSupp x ⊆ sys.cl S`. -/
theorem clSupp_subset_cl (sys : ModClosureSystem G Imag) {x : X} {S : Finset Imag}
    (hsup : MulAction.Supports G (S : Set Imag) x) :
    sys.clSupp x ⊆ sys.cl S :=
  sys.clSupp_subset_of_isClosed (sys.isClosed_cl S) ((sys.supports_cl_iff).mpr hsup)

/-- Equivariance of `clSupp` under `G`. -/
theorem clSupp_smul (sys : ModClosureSystem G Imag) (g : G) (x : X) :
    sys.clSupp (g • x) = (sys.clSupp x).image (g • ·) := by
  apply Finset.Subset.antisymm
  · exact sys.clSupp_subset_of_isClosed ((sys.isClosed_clSupp x).image_smul g)
      (DclSystem.supports_image_smul (sys.clSupp_supports x) g)
  · have hsub : sys.clSupp x ⊆ (sys.clSupp (g • x)).image (g⁻¹ • ·) := by
      have h1 := sys.clSupp_subset_of_isClosed ((sys.isClosed_clSupp (g • x)).image_smul g⁻¹)
        (DclSystem.supports_image_smul (sys.clSupp_supports (g • x)) g⁻¹)
      rwa [inv_smul_smul] at h1
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hsub hu)
    rwa [smul_inv_smul]

end Action

end LeastSupport

/-! ### Orbit growth under adding generator constants in `ModClosureSystem` -/

section AddConstants

variable {G Imag Y : Type*} [Group G] [MulAction G Imag] [DecidableEq Imag]
  [MulAction G Y] [DclNominalSet G Imag Y]

omit [DclNominalSet G Imag Y] in
/-- Adding `T` to a closed base `cl G₀` yields the same closure as `cl (G₀ ∪ T)`. -/
theorem cl_cl_union (sys : ModClosureSystem G Imag) (G₀ T : Finset Imag) :
    sys.cl (sys.cl G₀ ∪ T) = sys.cl (G₀ ∪ T) := by
  apply Finset.Subset.antisymm
  · refine sys.cl_eq_of_subset_of_isClosed (Finset.union_subset ?_ ?_) (sys.isClosed_cl _)
    · exact sys.cl_mono Finset.subset_union_left
    · exact Finset.subset_union_right.trans (sys.subset_cl _)
  · exact sys.cl_mono (Finset.union_subset_union_left (sys.subset_cl G₀))

/-- Orbit upper bound when expanding a generated base `C = cl G₀` (`|G₀| ≤ c₀`) by `|T| ≤ t` new
generators, for a family with `m` orbits and global closed support size `|clSupp y| ≤ d`. -/
def modAddConstBound (clBound : ℕ → ℕ) (c₀ t m d : ℕ) : ℕ :=
  m * (clBound (c₀ + t) + 1) ^ d

/-- **Constant-expansion orbit bound for `ModClosureSystem`:** if `ℱ ⊆ Y` is
`dclFixing G (sys.cl G₀)`-invariant (`G₀.card ≤ c₀`) with at most `m` orbits under
`dclFixing G (sys.cl G₀)` and `(sys.clSupp y).card ≤ d` for all `y ∈ ℱ`, then for any
`T : Finset Imag` with `T.card ≤ t` and `C' = sys.cl (G₀ ∪ T)`, `ℱ` has at most
`modAddConstBound sys.clBound c₀ t m d` orbits under `dclFixing G C'`. -/
theorem hasAtMostOrbits_add_constants (sys : ModClosureSystem G Imag)
    {G₀ T : Finset Imag}
    {ℱ : Set Y} {c₀ t m d : ℕ} (hc₀ : G₀.card ≤ c₀) (ht : T.card ≤ t)
    (hℱinv : ∀ π : dclFixing G (sys.cl G₀), ∀ {y}, y ∈ ℱ → π • y ∈ ℱ)
    (hℱorb : HasAtMostOrbits (dclFixing G (sys.cl G₀)) ℱ m)
    (hℱdim : ∀ y ∈ ℱ, (sys.clSupp y).card ≤ d) :
    HasAtMostOrbits (dclFixing G (sys.cl (G₀ ∪ T))) ℱ
      (modAddConstBound sys.clBound c₀ t m d) := by
  classical
  let C := sys.cl G₀
  let C' := sys.cl (G₀ ∪ T)
  have hC' : sys.IsClosed C' := sys.isClosed_cl (G₀ ∪ T)
  have hC'_card : C'.card ≤ sys.clBound (c₀ + t) := by
    calc C'.card ≤ sys.clBound (G₀ ∪ T).card := sys.card_cl_le (G₀ ∪ T)
      _ ≤ sys.clBound (G₀.card + T.card) := sys.clBound_mono (Finset.card_union_le G₀ T)
      _ ≤ sys.clBound (c₀ + t) := sys.clBound_mono (Nat.add_le_add hc₀ ht)
  obtain ⟨reps, hreps_card, hreps_sub, hreps_cov⟩ := hℱorb
  have hper : ∀ r ∈ reps, HasAtMostOrbits (dclFixing G C')
      (MulAction.orbit (dclFixing G C) r)
      ((sys.clBound (c₀ + t) + 1) ^ d) := by
    intro r hr
    let Ar : Finset Imag := sys.clSupp r
    have hAr_cl : sys.IsClosed Ar := sys.isClosed_clSupp r
    have hAr_card : Ar.card ≤ d := hℱdim r (hreps_sub hr)
    let prof : dclFixing G C → (Ar → Option C') := fun π u =>
      if h : π.1 • u.1 ∈ C' then some ⟨π.1 • u.1, h⟩ else none
    let imProfs : Finset (Ar → Option C') :=
      Finset.univ.filter fun p => ∃ π : dclFixing G C, prof π = p
    have hchoose : ∀ p ∈ imProfs, ∃ π : dclFixing G C, prof π = p :=
      fun p hp => (Finset.mem_filter.mp hp).2
    choose π_of hπ_of using hchoose
    refine ⟨imProfs.attach.image fun p => (π_of p.1 p.2) • r, ?_, ?_, ?_⟩
    · calc (imProfs.attach.image fun p => (π_of p.1 p.2) • r).card
          ≤ imProfs.attach.card := Finset.card_image_le
        _ = imProfs.card := Finset.card_attach
        _ ≤ (Finset.univ : Finset (Ar → Option C')).card := Finset.card_le_univ _
        _ = (C'.card + 1) ^ Ar.card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option,
              Fintype.card_coe, Fintype.card_coe]
        _ ≤ (sys.clBound (c₀ + t) + 1) ^ d :=
            Nat.pow_le_pow_left (Nat.add_le_add_right hC'_card 1) Ar.card |>.trans
              (Nat.pow_le_pow_right (Nat.succ_pos _) hAr_card)
    · intro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact ⟨π_of p.1 p.2, rfl⟩
    · rintro _ ⟨π, rfl⟩
      have hp_mem : prof π ∈ imProfs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, π, rfl⟩
      let π₀ := π_of (prof π) hp_mem
      have hprof_eq : prof π₀ = prof π := hπ_of (prof π) hp_mem
      have hagree : ∀ u ∈ Ar, (π₀.1 • u ∈ C' ↔ π.1 • u ∈ C') ∧
          (π₀.1 • u ∈ C' → π₀.1 • u = π.1 • u) := by
        intro u hu
        have hu_eq := congrFun hprof_eq ⟨u, hu⟩
        by_cases h0 : π₀.1 • u ∈ C' <;> by_cases h1 : π.1 • u ∈ C' <;>
          simp only [prof, h0, h1, ↓reduceDIte] at hu_eq
        · exact ⟨⟨fun _ => h1, fun _ => h0⟩, fun _ => congrArg Subtype.val (Option.some.inj hu_eq)⟩
        · nomatch hu_eq
        · nomatch hu_eq
        · exact ⟨⟨fun h => absurd h h0, fun h => absurd h h1⟩, fun h => absurd h h0⟩
      obtain ⟨σ, hσC', hσAr⟩ := sys.exists_fixing_eq_of_agree hC' hAr_cl π₀.1 π.1 hagree
      let σ' : dclFixing G C' := ⟨σ, mem_dclFixing_iff.mpr hσC'⟩
      refine ⟨π₀ • r, Finset.mem_image.mpr ⟨⟨prof π, hp_mem⟩, Finset.mem_attach _ _, rfl⟩, σ', ?_⟩
      change σ • (π₀.1 • r) = π.1 • r
      rw [← mul_smul]
      have hfix : (π.1⁻¹ * (σ * π₀.1)) • r = r := by
        apply sys.clSupp_supports r
        intro u hu
        calc (π.1⁻¹ * (σ * π₀.1)) • u = π.1⁻¹ • (σ • (π₀.1 • u)) := by rw [mul_smul, mul_smul]
          _ = π.1⁻¹ • (π.1 • u) := by rw [hσAr u (Finset.mem_coe.mp hu)]
          _ = u := inv_smul_smul π.1 u
      calc (σ * π₀.1) • r = (π.1 * (π.1⁻¹ * (σ * π₀.1))) • r := by
            rw [← mul_assoc, mul_inv_cancel, one_mul]
        _ = π.1 • ((π.1⁻¹ * (σ * π₀.1)) • r) := mul_smul _ _ _
        _ = π.1 • r := by rw [hfix]
  choose subReps hsub_card hsub_mem hsub_cov using fun (r : {x // x ∈ reps}) => hper r.1 r.2
  refine ⟨reps.attach.biUnion subReps, ?_, ?_, ?_⟩
  · calc (reps.attach.biUnion subReps).card
        ≤ ∑ r ∈ reps.attach, (subReps r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ reps.attach, ((sys.clBound (c₀ + t) + 1) ^ d) :=
          Finset.sum_le_sum fun r _ => hsub_card r
      _ = reps.card * (sys.clBound (c₀ + t) + 1) ^ d := by simp
      _ ≤ modAddConstBound sys.clBound c₀ t m d := Nat.mul_le_mul_right _ hreps_card
  · intro y hy
    obtain ⟨r, -, hyr⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
    obtain ⟨π, rfl⟩ := hsub_mem r hyr
    exact hℱinv π (hreps_sub r.2)
  · intro y hy
    obtain ⟨r, hr, π, rfl⟩ := hreps_cov y hy
    obtain ⟨z, hz, σ', hEq⟩ := hsub_cov ⟨r, hr⟩ (π • r) (MulAction.mem_orbit r π)
    exact ⟨z, Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, hz⟩, σ', hEq⟩

end AddConstants

/-! ### Lemmas 3 and 1 for `ModClosureSystem`: splits have bounded closed support and orbits -/

section Splits

variable {G Imag X : Type*} [Group G] [MulAction G Imag] [DecidableEq Imag]
  [MulAction G X] [DclNominalSet G Imag X]

/-- Modular independence of `A` and `B` over `C`: `cl (C ∪ A) ∩ cl (C ∪ B) ⊆ C`. -/
def ModIndep (sys : ModClosureSystem G Imag) (C A B : Finset Imag) : Prop :=
  sys.cl (C ∪ A) ∩ sys.cl (C ∪ B) ⊆ C

theorem ModIndep.symm {sys : ModClosureSystem G Imag} {C A B : Finset Imag}
    (h : sys.ModIndep C A B) : sys.ModIndep C B A := by
  simpa [ModIndep, Finset.inter_comm] using h

theorem modIndep_smul_iff (sys : ModClosureSystem G Imag) (C : Finset Imag) (π : dclFixing G C)
    (A B : Finset Imag) :
    sys.ModIndep C (A.image (π.1 • ·)) (B.image (π.1 • ·)) ↔ sys.ModIndep C A B := by
  have hC_img : C.image (π.1 • ·) = C := by
    ext u
    simp only [Finset.mem_image]
    exact ⟨fun ⟨c, hc, hEq⟩ => (hEq.symm.trans (dclFixing_apply_of_mem π hc)) ▸ hc,
      fun hu => ⟨u, hu, dclFixing_apply_of_mem π hu⟩⟩
  have hclA : sys.cl (C ∪ A.image (π.1 • ·)) = (sys.cl (C ∪ A)).image (π.1 • ·) := by
    rw [← sys.cl_smul, Finset.image_union, hC_img]
  have hclB : sys.cl (C ∪ B.image (π.1 • ·)) = (sys.cl (C ∪ B)).image (π.1 • ·) := by
    rw [← sys.cl_smul, Finset.image_union, hC_img]
  unfold ModIndep
  rw [hclA, hclB, ← Finset.image_inter _ _ (MulAction.injective π.1)]
  constructor
  · intro h u hu
    have hmem := h (Finset.mem_image_of_mem (π.1 • ·) hu)
    exact (dclFixing_mem_iff π u).mp hmem
  · intro h v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact (dclFixing_mem_iff π u).mpr (h hu)

/-- Relative fresh orbit `F♯_{C, D}` inside a `dclFixing G C`-invariant domain `D`. -/
def modFreshOrbitOn (sys : ModClosureSystem G Imag) (C : Finset Imag) (D : Set X)
    (F : DclFSSet G Imag X) : Set X :=
  {z : X | z ∈ D ∧ ∃ (π : dclFixing G C) (y : X), y ∈ F.carrier ∩ D ∧
    sys.ModIndep C (sys.clSupp y) (sys.clSupp F) ∧ π • y = z}

theorem modFreshOrbitOn_subset (sys : ModClosureSystem G Imag) (C : Finset Imag) (D : Set X)
    (F : DclFSSet G Imag X) : sys.modFreshOrbitOn C D F ⊆ D :=
  fun _ hz => hz.1

theorem modFreshOrbitOn_invariant (sys : ModClosureSystem G Imag) (C : Finset Imag) {D : Set X}
    (hD : ∀ π : dclFixing G C, π.1 • D = D) (F : DclFSSet G Imag X)
    (π : dclFixing G C) : π.1 • sys.modFreshOrbitOn C D F = sys.modFreshOrbitOn C D F := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨hzD, σ, y, hyFD, hind, hσ⟩
    have hzD' : z ∈ D := by
      have : π.1 • (π.1⁻¹ • z) ∈ π.1 • D := Set.smul_mem_smul_set hzD
      rwa [smul_inv_smul, hD π] at this
    refine ⟨hzD', π * σ, y, hyFD, hind, ?_⟩
    change (π.1 * σ.1) • y = z
    rw [mul_smul]
    have hσ' : σ.1 • y = π.1⁻¹ • z := hσ
    rw [hσ', smul_inv_smul]
  · rintro ⟨hzD, σ, y, hyFD, hind, rfl⟩
    have hzD' : π.1⁻¹ • (σ.1 • y) ∈ D := by
      have : π⁻¹.1 • (σ.1 • y) ∈ π⁻¹.1 • D := Set.smul_mem_smul_set hzD
      rwa [hD π⁻¹] at this
    refine ⟨hzD', π⁻¹ * σ, y, hyFD, hind, ?_⟩
    change (π.1⁻¹ * σ.1) • y = π.1⁻¹ • (σ.1 • y)
    rw [mul_smul]

theorem modFreshOrbitOn_smul (sys : ModClosureSystem G Imag) (C : Finset Imag) {D : Set X}
    (hD : ∀ π : dclFixing G C, π.1 • D = D) (σ : dclFixing G C) (F : DclFSSet G Imag X) :
    sys.modFreshOrbitOn C D (σ • F) = sys.modFreshOrbitOn C D F := by
  ext z
  constructor
  · rintro ⟨hzD, π, y, ⟨hyF, hyD⟩, hind, rfl⟩
    rw [DclFSSet.fixing_smul_carrier, Set.mem_smul_set_iff_inv_smul_mem] at hyF
    have hyD' : σ.1⁻¹ • y ∈ D := by
      have : σ⁻¹.1 • y ∈ σ⁻¹.1 • D := Set.smul_mem_smul_set hyD
      rwa [hD σ⁻¹] at this
    refine ⟨hzD, π * σ, σ⁻¹ • y, ⟨hyF, hyD'⟩, ?_, ?_⟩
    · have h1 : sys.clSupp (σ⁻¹ • y) = (sys.clSupp y).image (σ⁻¹.1 • ·) := sys.clSupp_smul σ⁻¹.1 y
      have h2 : sys.clSupp F = (sys.clSupp (σ • F)).image (σ⁻¹.1 • ·) := by
        have hEq : σ⁻¹.1 • (σ • F) = F := by
          change σ⁻¹.1 • (σ.1 • F) = F
          exact inv_smul_smul σ.1 F
        have := sys.clSupp_smul σ⁻¹.1 (σ • F)
        rwa [hEq] at this
      rw [h1, h2]
      exact (sys.modIndep_smul_iff C σ⁻¹ _ _).mpr hind
    · change (π.1 * σ.1) • (σ.1⁻¹ • y) = π.1 • y
      rw [mul_smul, smul_inv_smul]
  · rintro ⟨hzD, π, y, ⟨hyF, hyD⟩, hind, rfl⟩
    have hyF' : σ.1 • y ∈ (σ • F).carrier := by
      rw [DclFSSet.fixing_smul_carrier]
      exact Set.smul_mem_smul_set hyF
    have hyD' : σ.1 • y ∈ D := by
      have : σ.1 • y ∈ σ.1 • D := Set.smul_mem_smul_set hyD
      rwa [hD σ] at this
    refine ⟨hzD, π * σ⁻¹, σ • y, ⟨hyF', hyD'⟩, ?_, ?_⟩
    · change sys.ModIndep C (sys.clSupp (σ.1 • y)) (sys.clSupp (σ.1 • F))
      rw [sys.clSupp_smul σ.1 y, sys.clSupp_smul σ.1 F]
      exact (sys.modIndep_smul_iff C σ _ _).mpr hind
    · change (π.1 * σ.1⁻¹) • (σ.1 • y) = π.1 • y
      rw [mul_smul, inv_smul_smul]

theorem modFreshOrbitOn_idem (sys : ModClosureSystem G Imag) (C : Finset Imag) (D : Set X)
    (F : DclFSSet G Imag X) :
    sys.modFreshOrbitOn C (sys.modFreshOrbitOn C D F) F = sys.modFreshOrbitOn C D F := by
  apply Set.Subset.antisymm (sys.modFreshOrbitOn_subset _ _ _)
  rintro z ⟨hzD, π, y, ⟨hyF, hyD⟩, hind, rfl⟩
  have hySharp : y ∈ sys.modFreshOrbitOn C D F := ⟨hyD, 1, y, ⟨hyF, hyD⟩, hind, one_smul _ _⟩
  exact ⟨⟨hzD, π, y, ⟨hyF, hyD⟩, hind, rfl⟩, π, y, ⟨hyF, hySharp⟩, hind, rfl⟩

/-- **Claim 1** for `ModClosureSystem`: if `𝒲` covers `D` (`D = ⋃_{F ∈ 𝒲} (F.carrier ∩ D)`), then
`D = ⋃_{F ∈ 𝒲} modFreshOrbitOn C D F`. -/
private theorem cover_by_modFreshOrbitOn (sys : ModClosureSystem G Imag) {C : Finset Imag}
    (hC : sys.IsClosed C) {D : Set X} (hD : ∀ π : dclFixing G C, π.1 • D = D)
    {𝒲 : Finset (DclFSSet G Imag X)} (hcov : ∀ x ∈ D, ∃ F ∈ 𝒲, x ∈ F.carrier) :
    (⋃ F ∈ 𝒲, sys.modFreshOrbitOn C D F) = D := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun F _ => sys.modFreshOrbitOn_subset C D F
  · intro x hxD
    let A := sys.cl (C ∪ sys.clSupp x)
    let B := sys.cl (C ∪ 𝒲.biUnion sys.clSupp)
    obtain ⟨g, hgC, hgdisj⟩ := sys.exists_fresh hC (sys.isClosed_cl _) (sys.isClosed_cl _)
    let π : dclFixing G C := ⟨g, mem_dclFixing_iff.mpr hgC⟩
    have hyD : π • x ∈ D := by
      have : π.1 • x ∈ π.1 • D := Set.smul_mem_smul_set hxD
      rwa [hD π] at this
    obtain ⟨F, hF𝒲, hyF⟩ := hcov (π • x) hyD
    refine Set.mem_iUnion₂.mpr ⟨F, hF𝒲, hxD, π⁻¹, π • x, ⟨hyF, hyD⟩, ?_, inv_smul_smul π x⟩
    intro u hu
    obtain ⟨huA', huB'⟩ := Finset.mem_inter.mp hu
    by_contra huC
    have hC_img : C.image (g • ·) = C := by
      ext v; simp only [Finset.mem_image]
      exact ⟨fun ⟨c, hc, hEq⟩ => (hEq.symm.trans (hgC c hc)) ▸ hc, fun hv => ⟨v, hv, hgC v hv⟩⟩
    have hA_img : sys.cl (C ∪ sys.clSupp (π • x)) = A.image (g • ·) := by
      change sys.cl (C ∪ sys.clSupp (g • x)) = (sys.cl (C ∪ sys.clSupp x)).image (g • ·)
      rw [sys.clSupp_smul, ← sys.cl_smul, Finset.image_union, hC_img]
    rw [hA_img] at huA'
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp huA'
    have ha_notC : a ∉ C := fun haC => huC ((hgC a haC).symm ▸ haC)
    have h_in_left : g • a ∈ (A \ C).image (g • ·) :=
      Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨haA, ha_notC⟩)
    have hFB : sys.cl (C ∪ sys.clSupp F) ⊆ B :=
      sys.cl_mono (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem sys.clSupp hF𝒲))
    have h_in_right : g • a ∈ B \ C := Finset.mem_sdiff.mpr ⟨hFB huB', huC⟩
    exact Finset.disjoint_left.mp hgdisj h_in_left h_in_right

/-- **Claim 2** for `ModClosureSystem`: if `z ∈ modFreshOrbitOn C D F` and
`ModIndep C (clSupp z) (clSupp F)`, then `z ∈ F.carrier ∩ D`. -/
private theorem mem_of_modFreshOrbitOn_of_modIndep (sys : ModClosureSystem G Imag)
    {C : Finset Imag} {D : Set X} {F : DclFSSet G Imag X} {z : X}
    (hz : z ∈ sys.modFreshOrbitOn C D F)
    (hind_z : sys.ModIndep C (sys.clSupp z) (sys.clSupp F)) :
    z ∈ F.carrier ∩ D := by
  obtain ⟨hzD, π, x, ⟨hxF, _⟩, hind_x, rfl⟩ := hz
  let B := sys.cl (C ∪ sys.clSupp F)
  let A := sys.cl (C ∪ sys.clSupp x)
  have hC_img : C.image (π.1 • ·) = C := by
    ext v; simp only [Finset.mem_image]
    exact ⟨fun ⟨c, hc, hEq⟩ => (hEq.symm.trans (dclFixing_apply_of_mem π hc)) ▸ hc,
      fun hv => ⟨v, hv, dclFixing_apply_of_mem π hv⟩⟩
  have hAz : A.image (π.1 • ·) = sys.cl (C ∪ sys.clSupp (π • x)) := by
    change (sys.cl (C ∪ sys.clSupp x)).image (π.1 • ·) = sys.cl (C ∪ sys.clSupp (π.1 • x))
    rw [sys.clSupp_smul, ← sys.cl_smul, Finset.image_union, hC_img]
  obtain ⟨θ, hθB, hθA⟩ := sys.exists_fixing_eq_of_agree (sys.isClosed_cl _) (sys.isClosed_cl _)
    1 π.1 fun u hu => by
    rw [one_smul]
    constructor
    · constructor
      · intro huB
        have huC : u ∈ C := hind_x (Finset.mem_inter.mpr ⟨hu, huB⟩)
        rw [dclFixing_apply_of_mem π huC]
        exact huB
      · intro hπuB
        have hπu_Az : π.1 • u ∈ sys.cl (C ∪ sys.clSupp (π • x)) := by
          rw [← hAz]; exact Finset.mem_image_of_mem _ hu
        have hπuC : π.1 • u ∈ C := hind_z (Finset.mem_inter.mpr ⟨hπu_Az, hπuB⟩)
        have huC : u ∈ C := (dclFixing_mem_iff π u).mp hπuC
        exact sys.subset_cl _ (Finset.mem_union_left _ huC)
    · intro huB
      have huC : u ∈ C := hind_x (Finset.mem_inter.mpr ⟨hu, huB⟩)
      exact (dclFixing_apply_of_mem π huC).symm
  refine ⟨?_, hzD⟩
  have hθF : θ • F.carrier = F.carrier := by
    apply DclFSSet.supports_iff_carrier.mp (sys.clSupp_supports F)
    intro u hu
    exact hθB u (sys.subset_cl _ (Finset.mem_union_right _ (Finset.mem_coe.mp hu)))
  have hθx : θ • x = π.1 • x := by
    have h1 : (π.1⁻¹ * θ) • x = x := by
      apply sys.clSupp_supports x
      intro u hu
      have huA : u ∈ A := sys.subset_cl _ (Finset.mem_union_right _ (Finset.mem_coe.mp hu))
      have hEq : θ • ((1 : G) • u) = π.1 • u := hθA u huA
      rw [one_smul] at hEq
      calc (π.1⁻¹ * θ) • u = π.1⁻¹ • (θ • u) := mul_smul _ _ _
        _ = π.1⁻¹ • (π.1 • u) := by rw [hEq]
        _ = u := inv_smul_smul π.1 u
    calc θ • x = (π.1 * (π.1⁻¹ * θ)) • x := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = π.1 • ((π.1⁻¹ * θ) • x) := mul_smul _ _ _
      _ = π.1 • x := by rw [h1]
  change π.1 • x ∈ F.carrier
  rw [← hθx, ← hθF]
  exact Set.smul_mem_smul_set hxF

/-- **Claim 3** for `ModClosureSystem`: if `D₁ ⊆ modFreshOrbitOn C D F` is
`dclFixing G C`-invariant, `(H.carrier ∩ D₁).Nonempty`, and
`Disjoint (F.carrier ∩ D₁) (H.carrier ∩ D₁)`, then `¬ ModIndep C (clSupp F) (clSupp H)`. -/
private theorem not_modIndep_of_subset_modFreshOrbitOn (sys : ModClosureSystem G Imag)
    {C : Finset Imag} {D D₁ : Set X} {F H : DclFSSet G Imag X}
    (hD₁_sub : D₁ ⊆ sys.modFreshOrbitOn C D F)
    (hD₁_inv : ∀ π : dclFixing G C, π.1 • D₁ = D₁)
    (hne : (H.carrier ∩ D₁).Nonempty)
    (hdisj : Disjoint (F.carrier ∩ D₁) (H.carrier ∩ D₁)) :
    ¬ sys.ModIndep C (sys.clSupp F) (sys.clSupp H) := by
  intro hindFH
  obtain ⟨x, hxH, hxD₁⟩ := hne
  let C₁ : Finset Imag := sys.cl (C ∪ sys.clSupp H)
  let A₁ : Finset Imag := sys.cl (C₁ ∪ sys.clSupp x)
  let B₁ : Finset Imag := sys.cl (C₁ ∪ sys.clSupp F)
  obtain ⟨g, hgC₁, hgdisj⟩ := sys.exists_fresh (C := C₁) (A := A₁) (B := B₁)
    (sys.isClosed_cl (C ∪ sys.clSupp H))
    (sys.isClosed_cl (C₁ ∪ sys.clSupp x))
    (sys.isClosed_cl (C₁ ∪ sys.clSupp F))
  have hgC : ∀ c ∈ C, g • c = c := fun c hc =>
    hgC₁ c (sys.subset_cl (C ∪ sys.clSupp H) (Finset.mem_union_left _ hc))
  let π : dclFixing G C := ⟨g, mem_dclFixing_iff.mpr hgC⟩
  have hgx_H : g • x ∈ H.carrier := by
    have hfixH : g • H.carrier = H.carrier :=
      DclFSSet.supports_iff_carrier.mp (sys.clSupp_supports H) g fun {u} hu =>
        hgC₁ u (sys.subset_cl (C ∪ sys.clSupp H) (Finset.mem_union_right _ (Finset.mem_coe.mp hu)))
    rw [← hfixH]
    exact Set.smul_mem_smul_set hxH
  have hgx_D₁ : g • x ∈ D₁ := by
    have : π.1 • x ∈ π.1 • D₁ := Set.smul_mem_smul_set hxD₁
    rwa [hD₁_inv π] at this
  have hgx_sharp : g • x ∈ sys.modFreshOrbitOn C D F := hD₁_sub hgx_D₁
  have hind_gx : sys.ModIndep C (sys.clSupp (g • x)) (sys.clSupp F) := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
    have hCC₁ : C ⊆ C₁ := Finset.subset_union_left.trans (sys.subset_cl (C ∪ sys.clSupp H))
    have hC₁_img : C₁.image (g • ·) = C₁ := by
      ext v; simp only [Finset.mem_image]
      exact ⟨fun ⟨c, hc, hEq⟩ => (hEq.symm.trans (hgC₁ c hc)) ▸ hc, fun hv => ⟨v, hv, hgC₁ v hv⟩⟩
    have hu_A₁g : u ∈ A₁.image (g • ·) := by
      have hsub : sys.cl (C ∪ sys.clSupp (g • x)) ⊆ sys.cl (C₁ ∪ sys.clSupp (g • x)) :=
        sys.cl_mono (Finset.union_subset_union_left hCC₁)
      have hEq : sys.cl (C₁ ∪ sys.clSupp (g • x)) = A₁.image (g • ·) := by
        rw [sys.clSupp_smul, ← sys.cl_smul, Finset.image_union, hC₁_img]
      rw [← hEq]
      exact hsub hu1
    have hu_B₁ : u ∈ B₁ :=
      (sys.cl_mono (Finset.union_subset_union_left hCC₁)) hu2
    have hu_C₁ : u ∈ C₁ := by
      by_contra hu_notC₁
      obtain ⟨a, haA₁, rfl⟩ := Finset.mem_image.mp hu_A₁g
      have ha_notC₁ : a ∉ C₁ := fun ha => hu_notC₁ ((hgC₁ a ha).symm ▸ ha)
      exact Finset.disjoint_left.mp hgdisj
        (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨haA₁, ha_notC₁⟩))
        (Finset.mem_sdiff.mpr ⟨hu_B₁, hu_notC₁⟩)
    exact hindFH (Finset.mem_inter.mpr ⟨hu2, hu_C₁⟩)
  have hgx_F : g • x ∈ F.carrier :=
    (sys.mem_of_modFreshOrbitOn_of_modIndep hgx_sharp hind_gx).1
  exact Set.disjoint_left.mp hdisj ⟨hgx_F, hgx_D₁⟩ ⟨hgx_H, hgx_D₁⟩

/-- Maximum of `(sys.clSupp F \ C).card` over `F ∈ 𝒲`. -/
noncomputable def maxSuppDiff (sys : ModClosureSystem G Imag) (C : Finset Imag)
    (𝒲 : Finset (DclFSSet G Imag X)) : ℕ :=
  𝒲.sup fun F => (sys.clSupp F \ C).card

omit [DclNominalSet G Imag X] in
theorem card_sdiff_le_maxSuppDiff (sys : ModClosureSystem G Imag) {C : Finset Imag}
    {𝒲 : Finset (DclFSSet G Imag X)} {F : DclFSSet G Imag X} (hF : F ∈ 𝒲) :
    (sys.clSupp F \ C).card ≤ sys.maxSuppDiff C 𝒲 :=
  Finset.le_sup (f := fun H => (sys.clSupp H \ C).card) hF

/-- Non-tower recursive bound on the raw generating support size over `C = cl G₀` (`|G₀| ≤ c₀`) for
a split of sum of relative support excesses `≤ k`, at most `l` orbits, and global closed support
size `≤ d` (`c₀` grows additively `c₀ ↦ c₀ + d`, never iterating `clBound`). -/
def modGenSuppBound (clBound : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, c₀, l, d =>
    l * (d + modGenSuppBound clBound k (c₀ + d)
      (modAddConstBound clBound c₀ d l d) d)

/-- Closed support cardinality bound `clBound (modGenSuppBound clBound (2 * d) 0 l d)` for splits of
`ℱ`. -/
def modSplitSuppBound (clBound : ℕ → ℕ) (l d : ℕ) : ℕ :=
  clBound (modGenSuppBound clBound (2 * d) 0 l d)

/-- Total orbit bound for splits of `ℱ` in a `ModClosureSystem`. -/
def modSplitOrbitBound (clBound univBound : ℕ → ℕ) (l d : ℕ) : ℕ :=
  let N := modSplitSuppBound clBound l d
  2 ^ (l * (univBound N + 1) ^ d)

/-- Inductive relative-split generator bound for `ModClosureSystem`: for any generated closed base
`C = sys.cl G₀` (`G₀.card ≤ c₀`), any `dclFixing G C`-invariant domain `D` partitioned into
`U ∪ V = D` with witness covers `𝒰, 𝒱 ⊆ ℱ` (`U = ⋃_{F ∈ 𝒰} (F.carrier ∩ D)`,
`V = ⋃_{F ∈ 𝒱} (F.carrier ∩ D)`), and `maxSuppDiff C 𝒰 + maxSuppDiff C 𝒱 ≤ k`, there is a generating
set `T : Finset Imag` of size at most `modGenSuppBound sys.clBound k c₀ l d` supporting both `U` and
`V` under `dclFixing G C`. -/
theorem exists_genSupport_of_relSplit (sys : ModClosureSystem G Imag) :
    ∀ (k c₀ : ℕ) {G₀ : Finset Imag} (_ : G₀.card ≤ c₀)
      {D : Set X} (_ : ∀ π : dclFixing G (sys.cl G₀), π.1 • D = D)
      {ℱ : Set (DclFSSet G Imag X)} {l d : ℕ}
      (_ : ∀ π : dclFixing G (sys.cl G₀), ∀ {F}, F ∈ ℱ → π • F ∈ ℱ)
      (_ : HasAtMostOrbits (dclFixing G (sys.cl G₀)) ℱ l)
      (_ : ∀ F ∈ ℱ, (sys.clSupp F).card ≤ d)
      {U V : Set X} {𝒰 𝒱 : Finset (DclFSSet G Imag X)}
      (_ : U ∪ V = D) (_ : Disjoint U V)
      (_ : (↑𝒰 : Set _) ⊆ ℱ) (_ : (⋃ F ∈ 𝒰, F.carrier ∩ D) = U)
      (_ : (↑𝒱 : Set _) ⊆ ℱ) (_ : (⋃ F ∈ 𝒱, F.carrier ∩ D) = V)
      (_ : sys.maxSuppDiff (sys.cl G₀) 𝒰 + sys.maxSuppDiff (sys.cl G₀) 𝒱 ≤ k),
      ∃ T : Finset Imag, T.card ≤ modGenSuppBound sys.clBound k c₀ l d ∧
        MulAction.Supports (dclFixing G (sys.cl G₀)) (T : Set Imag) U ∧
        MulAction.Supports (dclFixing G (sys.cl G₀)) (T : Set Imag) V := by
  classical
  intro k
  induction k with
  | zero =>
    intro c₀ G₀ _ D hD ℱ l d _ _ _ U V 𝒰 𝒱 hUV hdisj _ hU _ _ hdim
    let C := sys.cl G₀
    have h𝒰0 : ∀ F ∈ 𝒰, sys.clSupp F ⊆ C := by
      intro F hF u hu
      by_contra huC
      have hpos : 0 < (sys.clSupp F \ C).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, huC⟩⟩
      have hle : (sys.clSupp F \ C).card ≤ sys.maxSuppDiff C 𝒰 + sys.maxSuppDiff C 𝒱 :=
        (sys.card_sdiff_le_maxSuppDiff (C := C) hF).trans (Nat.le_add_right _ _)
      have hdimC : sys.maxSuppDiff C 𝒰 + sys.maxSuppDiff C 𝒱 ≤ 0 := hdim
      omega
    have hsupU : MulAction.Supports (dclFixing G C) ((∅ : Finset Imag) : Set Imag) U := by
      intro π _
      rw [← hU]
      ext x
      simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_iUnion, exists_prop]
      refine ⟨fun ⟨F, hF, hxF, hxD⟩ => ⟨F, hF, ?_, ?_⟩, fun ⟨F, hF, hxF, hxD⟩ => ⟨F, hF, ?_, ?_⟩⟩
      · have hfixF : π.1 • F.carrier = F.carrier :=
          DclFSSet.supports_iff_carrier.mp (sys.clSupp_supports F) π.1 fun {u} hu =>
            dclFixing_apply_of_mem π (h𝒰0 F hF (Finset.mem_coe.mp hu))
        have : π.1 • (π.1⁻¹ • x) ∈ π.1 • F.carrier := Set.smul_mem_smul_set hxF
        rwa [smul_inv_smul, hfixF] at this
      · have : π.1 • (π.1⁻¹ • x) ∈ π.1 • D := Set.smul_mem_smul_set hxD
        rwa [smul_inv_smul, hD π] at this
      · have hfixF : π⁻¹.1 • F.carrier = F.carrier :=
          DclFSSet.supports_iff_carrier.mp (sys.clSupp_supports F) π⁻¹.1 fun {u} hu =>
            dclFixing_apply_of_mem π⁻¹ (h𝒰0 F hF (Finset.mem_coe.mp hu))
        have : π⁻¹.1 • x ∈ π⁻¹.1 • F.carrier := Set.smul_mem_smul_set hxF
        rwa [hfixF] at this
      · have : π⁻¹.1 • x ∈ π⁻¹.1 • D := Set.smul_mem_smul_set hxD
        rwa [hD π⁻¹] at this
    refine ⟨∅, by simp [modGenSuppBound], hsupU, ?_⟩
    intro π hπ
    have hπU : π.1 • U = U := hsupU π hπ
    have hπD : π.1 • D = D := hD π
    have hmemV : ∀ x, x ∈ V ↔ x ∈ D ∧ x ∉ U := fun x =>
      ⟨fun hxV => ⟨hUV ▸ Or.inr hxV, fun hxU => Set.disjoint_left.mp hdisj hxU hxV⟩,
       fun ⟨hxD, hxU⟩ => (hUV ▸ hxD).resolve_left hxU⟩
    ext x
    change x ∈ π.1 • V ↔ x ∈ V
    rw [Set.mem_smul_set_iff_inv_smul_mem, hmemV, hmemV,
      ← Set.mem_smul_set_iff_inv_smul_mem, hπD, ← Set.mem_smul_set_iff_inv_smul_mem, hπU]
  | succ k ih =>
    intro c₀ G₀ hc₀ D hD ℱ l d hℱinv hℱorb hℱdim U V 𝒰 𝒱 hUV hdisj h𝒰sub hU h𝒱sub hV hdim
    let C := sys.cl G₀
    have hC : sys.IsClosed C := sys.isClosed_cl G₀
    -- Special case: `D₁ ⊆ modFreshOrbitOn C D F₀` for some `F₀ ∈ 𝒰₁`.
    have hspecial_left : ∀ {D₁ : Set X} {U₁ V₁ : Set X} {𝒰₁ 𝒱₁ : Finset (DclFSSet G Imag X)}
        {F₀ : DclFSSet G Imag X},
        (∀ π : dclFixing G C, π.1 • D₁ = D₁) →
        U₁ ∪ V₁ = D₁ → Disjoint U₁ V₁ →
        (↑𝒰₁ : Set _) ⊆ ℱ → (⋃ F ∈ 𝒰₁, F.carrier ∩ D₁) = U₁ →
        (↑𝒱₁ : Set _) ⊆ ℱ → (⋃ F ∈ 𝒱₁, F.carrier ∩ D₁) = V₁ →
        sys.maxSuppDiff C 𝒰₁ + sys.maxSuppDiff C 𝒱₁ ≤ k + 1 →
        F₀ ∈ 𝒰₁ → D₁ ⊆ sys.modFreshOrbitOn C D F₀ →
        ∃ T : Finset Imag,
          T.card ≤ d + modGenSuppBound sys.clBound k (c₀ + d)
            (modAddConstBound sys.clBound c₀ d l d) d ∧
          MulAction.Supports (dclFixing G C) (T : Set Imag) U₁ ∧
          MulAction.Supports (dclFixing G C) (T : Set Imag) V₁ := by
      intro D₁ U₁ V₁ 𝒰₁ 𝒱₁ F₀ hD₁ hUV₁ hdisj₁ h𝒰₁sub hU₁ h𝒱₁sub hV₁ hdim₁ hF₀𝒰₁ hD₁sub
      let T₀ : Finset Imag := sys.clSupp F₀ \ C
      have hT₀_card : T₀.card ≤ d :=
        (Finset.card_le_card Finset.sdiff_subset).trans (hℱdim F₀ (h𝒰₁sub hF₀𝒰₁))
      let 𝒱₁' : Finset (DclFSSet G Imag X) :=
        𝒱₁.filter fun H => (H.carrier ∩ D₁).Nonempty
      by_cases h𝒱_empty : 𝒱₁' = ∅
      · have hV₁_eq : V₁ = ∅ := by
          rw [← hV₁]
          ext x; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
          rintro ⟨H, hH, hx⟩
          have hmem : H ∈ 𝒱₁' := Finset.mem_filter.mpr ⟨hH, ⟨x, hx⟩⟩
          rw [h𝒱_empty] at hmem; exact Finset.notMem_empty H hmem
        have hU₁_eq : U₁ = D₁ := by rw [hV₁_eq, Set.union_empty] at hUV₁; exact hUV₁
        refine ⟨∅, by simp, ?_, ?_⟩
        · intro π _; rw [hU₁_eq]; exact hD₁ π
        · intro π _; rw [hV₁_eq]; exact Set.smul_set_empty
      · -- Move to `G₀' = G₀ ∪ T₀` (`|G₀'| ≤ c₀ + d`) with `C' = sys.cl G₀' = sys.cl (C ∪ T₀)`.
        let G₀' : Finset Imag := G₀ ∪ T₀
        have hc₀' : G₀'.card ≤ c₀ + d :=
          (Finset.card_union_le G₀ T₀).trans (Nat.add_le_add hc₀ hT₀_card)
        let C' : Finset Imag := sys.cl G₀'
        have hC'_eq_union : C' = sys.cl (C ∪ T₀) := (sys.cl_cl_union G₀ T₀).symm
        have hC' : sys.IsClosed C' := sys.isClosed_cl G₀'
        have hCC' : C ⊆ C' := sys.cl_mono Finset.subset_union_left
        have hF₀_sub_C' : sys.clSupp F₀ ⊆ C' := by
          intro u hu
          by_cases huC : u ∈ C
          · exact hCC' huC
          · rw [hC'_eq_union]
            exact sys.subset_cl _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, huC⟩))
        have hcl_F₀_eq : sys.cl (C ∪ sys.clSupp F₀) = C' := by
          apply Finset.Subset.antisymm
          · exact sys.cl_eq_of_subset_of_isClosed (Finset.union_subset hCC' hF₀_sub_C') hC'
          · rw [hC'_eq_union]
            exact sys.cl_mono (Finset.union_subset_union_right Finset.sdiff_subset)
        have hℱinv' : ∀ π : dclFixing G C', ∀ {F}, F ∈ ℱ → π • F ∈ ℱ := fun π _ hF =>
          hℱinv ⟨π.1, mem_dclFixing_iff.mpr fun u hu => dclFixing_apply_of_mem π (hCC' hu)⟩ hF
        have hℱorb' : HasAtMostOrbits (dclFixing G C') ℱ
            (modAddConstBound sys.clBound c₀ d l d) :=
          sys.hasAtMostOrbits_add_constants hc₀ hT₀_card hℱinv hℱorb hℱdim
        have hD₁' : ∀ π : dclFixing G C', π.1 • D₁ = D₁ := fun π =>
          hD₁ ⟨π.1, mem_dclFixing_iff.mpr fun u hu => dclFixing_apply_of_mem π (hCC' hu)⟩
        have hV₁' : (⋃ H ∈ 𝒱₁', H.carrier ∩ D₁) = V₁ := by
          rw [← hV₁]
          ext x; simp only [𝒱₁', Set.mem_iUnion, Finset.mem_filter]
          exact ⟨fun ⟨H, ⟨hH, _⟩, hx⟩ => ⟨H, hH, hx⟩,
            fun ⟨H, hH, hx⟩ => ⟨H, ⟨hH, ⟨x, hx⟩⟩, hx⟩⟩
        have hdrop_each : ∀ H ∈ 𝒱₁',
            (sys.clSupp H \ C').card + 1 ≤ (sys.clSupp H \ C).card := by
          intro H hH
          obtain ⟨hH𝒱₁, hneH⟩ := Finset.mem_filter.mp hH
          have hF₀_in_U₁ : F₀.carrier ∩ D₁ ⊆ U₁ := by
            rw [← hU₁]; exact Set.subset_iUnion₂_of_subset F₀ hF₀𝒰₁ Set.Subset.rfl
          have hH_in_V₁ : H.carrier ∩ D₁ ⊆ V₁ := by
            rw [← hV₁]; exact Set.subset_iUnion₂_of_subset H hH𝒱₁ Set.Subset.rfl
          have hdisj_FH : Disjoint (F₀.carrier ∩ D₁) (H.carrier ∩ D₁) :=
            Disjoint.mono hF₀_in_U₁ hH_in_V₁ hdisj₁
          have hnot_ind := sys.not_modIndep_of_subset_modFreshOrbitOn hD₁sub hD₁ hneH hdisj_FH
          have hnot_sub : ¬ (C' ∩ sys.cl (C ∪ sys.clSupp H) ⊆ C) := by
            rw [← hcl_F₀_eq]; exact hnot_ind
          obtain ⟨h, hhH, hhC', hh_notC⟩ :=
            sys.modular_drop hC hC' (sys.isClosed_clSupp H) hCC' hnot_sub
          have hmem_sdiff : h ∈ sys.clSupp H \ C := Finset.mem_sdiff.mpr ⟨hhH, hh_notC⟩
          have hsub_erase : sys.clSupp H \ C' ⊆ (sys.clSupp H \ C).erase h := by
            intro u hu
            obtain ⟨huH, hu_notC'⟩ := Finset.mem_sdiff.mp hu
            exact Finset.mem_erase.mpr ⟨fun hEq => hu_notC' (hEq ▸ hhC'),
              Finset.mem_sdiff.mpr ⟨huH, fun huC => hu_notC' (hCC' huC)⟩⟩
          have hpos : 1 ≤ (sys.clSupp H \ C).card := Finset.card_pos.mpr ⟨h, hmem_sdiff⟩
          have hle := Finset.card_le_card hsub_erase
          rw [Finset.card_erase_of_mem hmem_sdiff] at hle
          omega
        obtain ⟨H_wit, hH_wit⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒱_empty
        have hpos_max𝒱 : 1 ≤ sys.maxSuppDiff C 𝒱₁ := by
          have h1 := hdrop_each H_wit hH_wit
          have h2 := sys.card_sdiff_le_maxSuppDiff (C := C) (Finset.mem_filter.mp hH_wit).1
          omega
        have hmax𝒱' : sys.maxSuppDiff C' 𝒱₁' + 1 ≤ sys.maxSuppDiff C 𝒱₁ := by
          have hsup_le : sys.maxSuppDiff C' 𝒱₁' ≤ sys.maxSuppDiff C 𝒱₁ - 1 := by
            refine Finset.sup_le fun H hH => ?_
            have h1 := hdrop_each H hH
            have h2 := sys.card_sdiff_le_maxSuppDiff (C := C) (Finset.mem_filter.mp hH).1
            omega
          omega
        have hmax𝒰' : sys.maxSuppDiff C' 𝒰₁ ≤ sys.maxSuppDiff C 𝒰₁ := by
          refine Finset.sup_le fun H hH => ?_
          exact (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hCC')).trans
            (sys.card_sdiff_le_maxSuppDiff hH)
        have hdim' : sys.maxSuppDiff C' 𝒰₁ + sys.maxSuppDiff C' 𝒱₁' ≤ k := by omega
        have h𝒱₁'sub : (↑𝒱₁' : Set _) ⊆ ℱ :=
          fun H hH => h𝒱₁sub (Finset.mem_filter.mp (Finset.mem_coe.mp hH)).1
        obtain ⟨T', hT'_card, hSU', hSV'⟩ :=
          ih (c₀ + d) hc₀' hD₁' hℱinv' hℱorb' hℱdim
            hUV₁ hdisj₁ h𝒰₁sub hU₁ h𝒱₁'sub hV₁' hdim'
        let T := T₀ ∪ T'
        have hlift : ∀ {W : Set X}, MulAction.Supports (dclFixing G C') (T' : Set Imag) W →
            MulAction.Supports (dclFixing G C) (T : Set Imag) W := by
          intro W hW π hπ
          have hπC' : π.1 ∈ dclFixing G C' := by
            rw [mem_dclFixing_iff, hC'_eq_union]
            intro v hv
            refine sys.smul_eq_of_mem_cl (fun u hu => ?_) hv
            rcases Finset.mem_union.mp hu with huC | huT₀
            · exact dclFixing_apply_of_mem π huC
            · exact hπ (Finset.mem_coe.mpr (Finset.mem_union_left _ huT₀))
          exact hW ⟨π.1, hπC'⟩ fun {u} hu =>
            hπ (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hu)))
        exact ⟨T, (Finset.card_union_le T₀ T').trans (Nat.add_le_add hT₀_card hT'_card),
          hlift hSU', hlift hSV'⟩
    -- Symmetric wrapper for `F₀ ∈ 𝒰₁ ∪ 𝒱₁`.
    have hspecial : ∀ {D₁ U₁ V₁ : Set X} {𝒰₁ 𝒱₁ : Finset (DclFSSet G Imag X)}
        {F₀ : DclFSSet G Imag X},
        (∀ π : dclFixing G C, π.1 • D₁ = D₁) →
        U₁ ∪ V₁ = D₁ → Disjoint U₁ V₁ →
        (↑𝒰₁ : Set _) ⊆ ℱ → (⋃ F ∈ 𝒰₁, F.carrier ∩ D₁) = U₁ →
        (↑𝒱₁ : Set _) ⊆ ℱ → (⋃ F ∈ 𝒱₁, F.carrier ∩ D₁) = V₁ →
        sys.maxSuppDiff C 𝒰₁ + sys.maxSuppDiff C 𝒱₁ ≤ k + 1 →
        F₀ ∈ 𝒰₁ ∪ 𝒱₁ → D₁ ⊆ sys.modFreshOrbitOn C D F₀ →
        ∃ T : Finset Imag,
          T.card ≤ d + modGenSuppBound sys.clBound k (c₀ + d)
            (modAddConstBound sys.clBound c₀ d l d) d ∧
          MulAction.Supports (dclFixing G C) (T : Set Imag) U₁ ∧
          MulAction.Supports (dclFixing G C) (T : Set Imag) V₁ := by
      intro D₁ U₁ V₁ 𝒰₁ 𝒱₁ F₀ hD₁ hUV₁ hdisj₁ h𝒰₁sub hU₁ h𝒱₁sub hV₁ hdim₁ hF₀ hD₁sub
      rcases Finset.mem_union.mp hF₀ with hL | hR
      · exact hspecial_left hD₁ hUV₁ hdisj₁ h𝒰₁sub hU₁ h𝒱₁sub hV₁ hdim₁ hL hD₁sub
      · obtain ⟨T, hTc, hSV₁, hSU₁⟩ := hspecial_left hD₁ (Set.union_comm _ _ ▸ hUV₁) hdisj₁.symm
          h𝒱₁sub hV₁ h𝒰₁sub hU₁ (Nat.add_comm _ _ ▸ hdim₁) hR hD₁sub
        exact ⟨T, hTc, hSU₁, hSV₁⟩
    -- General case: cover `D` by at most `l` orbit representatives' `modFreshOrbitOn C D (repF r)`.
    have hℱorb_keep : HasAtMostOrbits (dclFixing G C) ℱ l := hℱorb
    obtain ⟨reps, hreps_card, hreps_sub, hreps_cov⟩ := hℱorb_keep
    let hit : Finset (DclFSSet G Imag X) :=
      reps.filter fun r => ∃ F ∈ 𝒰 ∪ 𝒱, F ∈ MulAction.orbit (dclFixing G C) r
    have hchoose : ∀ r ∈ hit, ∃ F ∈ 𝒰 ∪ 𝒱, F ∈ MulAction.orbit (dclFixing G C) r :=
      fun r hr => (Finset.mem_filter.mp hr).2
    choose repF hrepF_mem hrepF_orb using hchoose
    have hper : ∀ (r : DclFSSet G Imag X) (hr : r ∈ hit),
        ∃ T : Finset Imag,
          T.card ≤ d + modGenSuppBound sys.clBound k (c₀ + d)
            (modAddConstBound sys.clBound c₀ d l d) d ∧
          MulAction.Supports (dclFixing G C) (T : Set Imag)
            (U ∩ sys.modFreshOrbitOn C D (repF r hr)) := by
      intro r hr
      let F₀ := repF r hr
      let D₁ := sys.modFreshOrbitOn C D F₀
      have hD₁ : ∀ π : dclFixing G C, π.1 • D₁ = D₁ := sys.modFreshOrbitOn_invariant C hD F₀
      have hD₁_sub_D : D₁ ⊆ D := sys.modFreshOrbitOn_subset C D F₀
      have hU₁ : (⋃ F ∈ 𝒰, F.carrier ∩ D₁) = U ∩ D₁ := by
        ext x; simp only [Set.mem_inter_iff, ← hU, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨F, hF, hxF, hxD₁⟩ => ⟨⟨F, hF, hxF, hD₁_sub_D hxD₁⟩, hxD₁⟩,
          fun ⟨⟨F, hF, hxF, _⟩, hxD₁⟩ => ⟨F, hF, hxF, hxD₁⟩⟩
      have hV₁ : (⋃ F ∈ 𝒱, F.carrier ∩ D₁) = V ∩ D₁ := by
        ext x; simp only [Set.mem_inter_iff, ← hV, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨F, hF, hxF, hxD₁⟩ => ⟨⟨F, hF, hxF, hD₁_sub_D hxD₁⟩, hxD₁⟩,
          fun ⟨⟨F, hF, hxF, _⟩, hxD₁⟩ => ⟨F, hF, hxF, hxD₁⟩⟩
      have hUV₁ : (U ∩ D₁) ∪ (V ∩ D₁) = D₁ := by
        rw [← Set.union_inter_distrib_right, hUV, Set.inter_eq_right.mpr hD₁_sub_D]
      have hdisj₁ : Disjoint (U ∩ D₁) (V ∩ D₁) :=
        Disjoint.mono Set.inter_subset_left Set.inter_subset_left hdisj
      obtain ⟨T, hTc, hSU₁, _⟩ := hspecial hD₁ hUV₁ hdisj₁
        h𝒰sub hU₁ h𝒱sub hV₁ hdim (hrepF_mem r hr) Set.Subset.rfl
      exact ⟨T, hTc, hSU₁⟩
    choose TF hTFcard hTFsup using hper
    let T_all : Finset Imag := hit.attach.biUnion fun r => TF r.1 r.2
    have hcoverD : (⋃ r ∈ hit.attach, sys.modFreshOrbitOn C D (repF r.1 r.2)) = D := by
      have hclaim1 : (⋃ F ∈ 𝒰 ∪ 𝒱, sys.modFreshOrbitOn C D F) = D := by
        apply sys.cover_by_modFreshOrbitOn hC hD
        intro x hxD
        have hxUV : x ∈ U ∪ V := hUV ▸ hxD
        rcases hxUV with hxU | hxV
        · rw [← hU] at hxU
          obtain ⟨F, hF, hxF, _⟩ := Set.mem_iUnion₂.mp hxU
          exact ⟨F, Finset.mem_union_left _ hF, hxF⟩
        · rw [← hV] at hxV
          obtain ⟨F, hF, hxF, _⟩ := Set.mem_iUnion₂.mp hxV
          exact ⟨F, Finset.mem_union_right _ hF, hxF⟩
      apply Set.Subset.antisymm
      · exact Set.iUnion₂_subset fun r _ => sys.modFreshOrbitOn_subset C D _
      · intro x hxD
        rw [← hclaim1] at hxD
        obtain ⟨F, hF, hxF⟩ := Set.mem_iUnion₂.mp hxD
        have hFℱ : F ∈ ℱ := by
          rcases Finset.mem_union.mp hF with h | h
          · exact h𝒰sub h
          · exact h𝒱sub h
        obtain ⟨r, hr, π, rfl⟩ := hreps_cov F hFℱ
        have hr_hit : r ∈ hit := Finset.mem_filter.mpr ⟨hr, π • r, hF, π, rfl⟩
        obtain ⟨σ, hσ⟩ := hrepF_orb r hr_hit
        have hEq : sys.modFreshOrbitOn C D (π • r) = sys.modFreshOrbitOn C D (repF r hr_hit) := by
          rw [sys.modFreshOrbitOn_smul C hD π r, ← hσ, sys.modFreshOrbitOn_smul C hD σ r]
        rw [hEq] at hxF
        exact Set.mem_iUnion₂.mpr ⟨⟨r, hr_hit⟩, Finset.mem_attach _ _, hxF⟩
    have hU_union : (⋃ r ∈ hit.attach, U ∩ sys.modFreshOrbitOn C D (repF r.1 r.2)) = U := by
      have hUD : U ⊆ D := by rw [← hUV]; exact Set.subset_union_left
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      exact ⟨fun ⟨_, _, hxU, _⟩ => hxU, fun hxU => by
        have hxD : x ∈ ⋃ r ∈ hit.attach, sys.modFreshOrbitOn C D (repF r.1 r.2) :=
          hcoverD.symm ▸ hUD hxU
        obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp hxD
        exact ⟨r, hr, hxU, hxr⟩⟩
    have hsupU : MulAction.Supports (dclFixing G C) (T_all : Set Imag) U := by
      intro π hπ
      rw [← hU_union]
      ext x
      simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_iUnion, exists_prop]
      have hfix_piece : ∀ r : {x // x ∈ hit},
          π.1 • (U ∩ sys.modFreshOrbitOn C D (repF r.1 r.2)) =
            U ∩ sys.modFreshOrbitOn C D (repF r.1 r.2) := fun r =>
        hTFsup r.1 r.2 π fun {u} hu =>
          hπ (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
            ⟨r, Finset.mem_attach _ _, Finset.mem_coe.mp hu⟩))
      refine ⟨fun ⟨r, hr, hxr⟩ => ⟨r, hr, ?_⟩, fun ⟨r, hr, hxr⟩ => ⟨r, hr, ?_⟩⟩
      · have : π.1 • (π.1⁻¹ • x) ∈ π.1 • (U ∩ sys.modFreshOrbitOn C D (repF r.1 r.2)) :=
          Set.smul_mem_smul_set hxr
        rwa [smul_inv_smul, hfix_piece r] at this
      · rw [← Set.mem_smul_set_iff_inv_smul_mem]
        change x ∈ π.1 • (U ∩ sys.modFreshOrbitOn C D (repF r.1 r.2))
        rw [hfix_piece r]
        exact hxr
    have hcard_T : T_all.card ≤ modGenSuppBound sys.clBound (k + 1) c₀ l d := by
      let B_step := d + modGenSuppBound sys.clBound k (c₀ + d)
        (modAddConstBound sys.clBound c₀ d l d) d
      calc T_all.card ≤ ∑ r ∈ hit.attach, (TF r.1 r.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ hit.attach, B_step := Finset.sum_le_sum fun r _ => hTFcard r.1 r.2
        _ = hit.card * B_step := by simp
        _ ≤ reps.card * B_step := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ ≤ l * B_step := Nat.mul_le_mul_right _ hreps_card
    refine ⟨T_all, hcard_T, hsupU, ?_⟩
    intro π hπ
    have hπU : π.1 • U = U := hsupU π hπ
    have hπD : π.1 • D = D := hD π
    have hmemV : ∀ x, x ∈ V ↔ x ∈ D ∧ x ∉ U := fun x =>
      ⟨fun hxV => ⟨hUV ▸ Or.inr hxV, fun hxU => Set.disjoint_left.mp hdisj hxU hxV⟩,
       fun ⟨hxD, hxU⟩ => (hUV ▸ hxD).resolve_left hxU⟩
    ext x
    change x ∈ π.1 • V ↔ x ∈ V
    rw [Set.mem_smul_set_iff_inv_smul_mem, hmemV, hmemV,
      ← Set.mem_smul_set_iff_inv_smul_mem, hπD, ← Set.mem_smul_set_iff_inv_smul_mem, hπU]

/-- **Closed support bound for splits in `ModClosureSystem`:** every split `(U, V)` of
`DclFSSet.carrier '' ℱ` admits a `cl`-closed support `S` of size at most
`modSplitSuppBound sys.clBound l d` supporting both `U` and `V` under `G`. -/
theorem splits_clSupp_card_le (sys : ModClosureSystem G Imag)
    {ℱ : Set (DclFSSet G Imag X)} {l d : ℕ}
    (hℱinv : ∀ g : G, ∀ {F}, F ∈ ℱ → g • F ∈ ℱ)
    (hℱorb : HasAtMostOrbits G ℱ l)
    (hℱdim : ∀ F ∈ ℱ, (sys.clSupp F).card ≤ d)
    {p : Set X × Set X} (hp : IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2) :
    ∃ S : Finset Imag, sys.IsClosed S ∧ S.card ≤ modSplitSuppBound sys.clBound l d ∧
      MulAction.Supports G (S : Set Imag) p.1 ∧
      MulAction.Supports G (S : Set Imag) p.2 := by
  classical
  let C₀ := sys.cl ∅
  have hfix_C₀ : ∀ (g : G) (u : Imag), u ∈ C₀ → g • u = u := fun g _ hu =>
    sys.smul_eq_of_mem_cl (fun _ h => absurd h (Finset.notMem_empty _)) hu
  obtain ⟨repsG, hrepsG_card, hrepsG_sub, hrepsG_cov⟩ := hℱorb
  have hℱorb_C₀ : HasAtMostOrbits (dclFixing G C₀) ℱ l := by
    refine ⟨repsG, hrepsG_card, hrepsG_sub, fun F hF => ?_⟩
    obtain ⟨r, hr, g, rfl⟩ := hrepsG_cov F hF
    exact ⟨r, hr, ⟨g, mem_dclFixing_iff.mpr (hfix_C₀ g)⟩, rfl⟩
  have hℱinv_C₀ : ∀ π : dclFixing G C₀, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ := fun π _ hF => hℱinv π.1 hF
  obtain ⟨hUV, hdisj, ⟨𝒰₀, h𝒰₀sub, h𝒰₀eq⟩, ⟨𝒱₀, h𝒱₀sub, h𝒱₀eq⟩⟩ := hp
  have hlift_fin : ∀ (𝒲₀ : Finset (Set X)),
      (↑𝒲₀ : Set (Set X)) ⊆ DclFSSet.carrier '' ℱ →
      ∃ 𝒲 : Finset (DclFSSet G Imag X),
        (↑𝒲 : Set _) ⊆ ℱ ∧ (⋃ F ∈ 𝒲, F.carrier ∩ Set.univ) = ⋃ K ∈ 𝒲₀, K := by
    intro 𝒲₀ hsub
    have hch : ∀ K : {x // x ∈ 𝒲₀}, ∃ F ∈ ℱ, F.carrier = K.1 := fun K => by
      obtain ⟨F, hF, hEq⟩ := hsub K.2
      exact ⟨F, hF, hEq⟩
    choose f hf_mem hf_eq using hch
    refine ⟨𝒲₀.attach.image f, ?_, ?_⟩
    · intro F hF
      obtain ⟨K, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
      exact hf_mem K
    · ext x
      simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and,
        Set.inter_univ, exists_prop]
      exact ⟨fun ⟨_, ⟨K, rfl⟩, hx⟩ => ⟨K.1, K.2, hf_eq K ▸ hx⟩,
        fun ⟨K, hK, hx⟩ => ⟨f ⟨K, hK⟩, ⟨⟨K, hK⟩, rfl⟩, (hf_eq ⟨K, hK⟩).symm ▸ hx⟩⟩
  obtain ⟨𝒰, h𝒰sub, hU⟩ := hlift_fin 𝒰₀ h𝒰₀sub
  obtain ⟨𝒱, h𝒱sub, hV⟩ := hlift_fin 𝒱₀ h𝒱₀sub
  rw [h𝒰₀eq] at hU
  rw [h𝒱₀eq] at hV
  have hmax𝒰 : sys.maxSuppDiff (sys.cl ∅) 𝒰 ≤ d := Finset.sup_le fun F hF =>
    (Finset.card_le_card Finset.sdiff_subset).trans (hℱdim F (h𝒰sub hF))
  have hmax𝒱 : sys.maxSuppDiff (sys.cl ∅) 𝒱 ≤ d := Finset.sup_le fun F hF =>
    (Finset.card_le_card Finset.sdiff_subset).trans (hℱdim F (h𝒱sub hF))
  obtain ⟨T, hTcard, hSU₀, hSV₀⟩ := sys.exists_genSupport_of_relSplit (2 * d) 0
    (G₀ := ∅) (by simp) (fun _ => Set.smul_set_univ) hℱinv_C₀ hℱorb_C₀ hℱdim
    hUV hdisj h𝒰sub hU h𝒱sub hV (by omega)
  let S := sys.cl T
  have hScard : S.card ≤ modSplitSuppBound sys.clBound l d :=
    (sys.card_cl_le T).trans (sys.clBound_mono hTcard)
  have htoG : ∀ {W : Set X}, MulAction.Supports (dclFixing G C₀) (T : Set Imag) W →
      MulAction.Supports G (S : Set Imag) W := by
    intro W hW
    rw [sys.supports_cl_iff]
    exact fun g hg => hW ⟨g, mem_dclFixing_iff.mpr (hfix_C₀ g)⟩ hg
  exact ⟨S, sys.isClosed_cl T, hScard, htoG hSU₀, htoG hSV₀⟩

/-- **Explicit orbit bound for splits in `ModClosureSystem`:** if `ℱ` is `G`-invariant with at most
`l` orbits under `G` and `(sys.clSupp F).card ≤ d` for every `F ∈ ℱ`, then the set of splits of
`DclFSSet.carrier '' ℱ` has at most `modSplitOrbitBound sys.clBound sys.univBound l d` orbits under
`G`. -/
theorem hasAtMostOrbits_splits (sys : ModClosureSystem G Imag)
    {ℱ : Set (DclFSSet G Imag X)} {l d : ℕ}
    (hℱinv : ∀ g : G, ∀ {F}, F ∈ ℱ → g • F ∈ ℱ)
    (hℱorb : HasAtMostOrbits G ℱ l)
    (hℱdim : ∀ F ∈ ℱ, (sys.clSupp F).card ≤ d) :
    HasAtMostOrbits G {p : Set X × Set X | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2}
      (modSplitOrbitBound sys.clBound sys.univBound l d) := by
  classical
  let N := modSplitSuppBound sys.clBound l d
  obtain ⟨S₀, hS₀cl, hS₀card, hS₀univ⟩ := sys.exists_universal N
  have hℱorb_copy := hℱorb
  -- Bound `dclFixing G S₀`-orbits of `ℱ` by `l * (sys.univBound N + 1) ^ d` directly on `clSupp r`.
  have hS₀_orb : HasAtMostOrbits (dclFixing G S₀) ℱ (l * (sys.univBound N + 1) ^ d) := by
    obtain ⟨reps, hreps_card, hreps_sub, hreps_cov⟩ := hℱorb_copy
    have hper : ∀ r ∈ reps, HasAtMostOrbits (dclFixing G S₀)
        (MulAction.orbit G r) ((sys.univBound N + 1) ^ d) := by
      intro r hr
      let Ar := sys.clSupp r
      have hAr_cl : sys.IsClosed Ar := sys.isClosed_clSupp r
      have hAr_card : Ar.card ≤ d := hℱdim r (hreps_sub hr)
      let prof : G → (Ar → Option S₀) := fun g u =>
        if h : g • u.1 ∈ S₀ then some ⟨g • u.1, h⟩ else none
      let imProfs : Finset (Ar → Option S₀) :=
        Finset.univ.filter fun p => ∃ g : G, prof g = p
      have hch : ∀ p ∈ imProfs, ∃ g : G, prof g = p := fun p hp => (Finset.mem_filter.mp hp).2
      choose g_of hg_of using hch
      refine ⟨imProfs.attach.image fun p => (g_of p.1 p.2) • r, ?_, ?_, ?_⟩
      · calc (imProfs.attach.image fun p => (g_of p.1 p.2) • r).card
            ≤ imProfs.attach.card := Finset.card_image_le
          _ = imProfs.card := Finset.card_attach
          _ ≤ (Finset.univ : Finset (Ar → Option S₀)).card := Finset.card_le_univ _
          _ = (S₀.card + 1) ^ Ar.card := by
              rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option,
                Fintype.card_coe, Fintype.card_coe]
          _ ≤ (sys.univBound N + 1) ^ d :=
              Nat.pow_le_pow_left (Nat.add_le_add_right hS₀card 1) Ar.card |>.trans
                (Nat.pow_le_pow_right (Nat.succ_pos _) hAr_card)
      · intro y hy
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact ⟨g_of p.1 p.2, rfl⟩
      · rintro _ ⟨g, rfl⟩
        have hp_mem : prof g ∈ imProfs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, rfl⟩
        let g₀ := g_of (prof g) hp_mem
        have hprof_eq : prof g₀ = prof g := hg_of (prof g) hp_mem
        have hagree : ∀ u ∈ Ar, (g₀ • u ∈ S₀ ↔ g • u ∈ S₀) ∧
            (g₀ • u ∈ S₀ → g₀ • u = g • u) := by
          intro u hu
          have hu_eq := congrFun hprof_eq ⟨u, hu⟩
          by_cases h0 : g₀ • u ∈ S₀ <;> by_cases h1 : g • u ∈ S₀ <;>
            simp only [prof, h0, h1, ↓reduceDIte] at hu_eq
          · exact ⟨⟨fun _ => h1, fun _ => h0⟩,
              fun _ => congrArg Subtype.val (Option.some.inj hu_eq)⟩
          · nomatch hu_eq
          · nomatch hu_eq
          · exact ⟨⟨fun h => absurd h h0, fun h => absurd h h1⟩, fun h => absurd h h0⟩
        obtain ⟨σ, hσS₀, hσAr⟩ := sys.exists_fixing_eq_of_agree hS₀cl hAr_cl g₀ g hagree
        let σ' : dclFixing G S₀ := ⟨σ, mem_dclFixing_iff.mpr hσS₀⟩
        refine ⟨g₀ • r, Finset.mem_image.mpr ⟨⟨prof g, hp_mem⟩, Finset.mem_attach _ _, rfl⟩,
          σ', ?_⟩
        change σ • (g₀ • r) = g • r
        rw [← mul_smul]
        have hfix : (g⁻¹ * (σ * g₀)) • r = r := by
          apply sys.clSupp_supports r
          intro u hu
          calc (g⁻¹ * (σ * g₀)) • u = g⁻¹ • (σ • (g₀ • u)) := by rw [mul_smul, mul_smul]
            _ = g⁻¹ • (g • u) := by rw [hσAr u (Finset.mem_coe.mp hu)]
            _ = u := inv_smul_smul g u
        calc (σ * g₀) • r = (g * (g⁻¹ * (σ * g₀))) • r := by
              rw [← mul_assoc, mul_inv_cancel, one_mul]
          _ = g • ((g⁻¹ * (σ * g₀)) • r) := mul_smul _ _ _
          _ = g • r := by rw [hfix]
    choose subReps hsub_card hsub_mem hsub_cov using fun (r : {x // x ∈ reps}) => hper r.1 r.2
    refine ⟨reps.attach.biUnion subReps, ?_, ?_, ?_⟩
    · calc (reps.attach.biUnion subReps).card
          ≤ ∑ r ∈ reps.attach, (subReps r).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ reps.attach, ((sys.univBound N + 1) ^ d) :=
            Finset.sum_le_sum fun r _ => hsub_card r
        _ = reps.card * (sys.univBound N + 1) ^ d := by simp
        _ ≤ l * (sys.univBound N + 1) ^ d := Nat.mul_le_mul_right _ hreps_card
    · intro y hy
      obtain ⟨r, -, hyr⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
      obtain ⟨g, rfl⟩ := hsub_mem r hyr
      exact hℱinv g (hreps_sub r.2)
    · intro y hy
      obtain ⟨r, hr, g, rfl⟩ := hreps_cov y hy
      obtain ⟨z, hz, σ', hEq⟩ := hsub_cov ⟨r, hr⟩ (g • r) (MulAction.mem_orbit r g)
      exact ⟨z, Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, hz⟩, σ', hEq⟩
  obtain ⟨oreps, horeps_card, _, horeps_cov⟩ := hS₀_orb
  let Gset : Set (Set X × Set X) :=
    {p : Set X × Set X | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2}
  have hG_inv : ∀ g : G, ∀ {p}, p ∈ Gset → g • p ∈ Gset :=
    fun g _ hp => DclSystem.isSplit_smul_dcl hℱinv g hp
  let sig : Set X × Set X → Finset (DclFSSet G Imag X) :=
    fun p => oreps.filter fun F => F.carrier ⊆ p.1
  let validSigs : Finset (Finset (DclFSSet G Imag X)) :=
    oreps.powerset.filter fun B =>
      ∃ p ∈ Gset, MulAction.Supports G (S₀ : Set Imag) p.1 ∧ sig p = B
  have hchoose : ∀ B ∈ validSigs,
      ∃ p ∈ Gset, MulAction.Supports G (S₀ : Set Imag) p.1 ∧ sig p = B :=
    fun B hB => (Finset.mem_filter.mp hB).2
  choose repP hrepP_mem hrepP_sup hrepP_sig using hchoose
  have hsig_inj : ∀ {p₁ p₂ : Set X × Set X}, p₁ ∈ Gset → p₂ ∈ Gset →
      MulAction.Supports G (S₀ : Set Imag) p₁.1 →
      MulAction.Supports G (S₀ : Set Imag) p₂.1 →
      sig p₁ = sig p₂ → p₁ = p₂ := by
    have hreconstruct : ∀ {p : Set X × Set X}, p ∈ Gset →
        MulAction.Supports G (S₀ : Set Imag) p.1 →
        p.1 = ⋃ F ∈ sig p, ⋃ π : dclFixing G S₀, π.1 • F.carrier := by
      intro p hp hsup
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨-, -, ⟨𝒰, h𝒰sub, h𝒰eq⟩, -⟩ := hp
        rw [← h𝒰eq] at hx
        obtain ⟨K, hK𝒰, hxK⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨F, hFℱ, rfl⟩ := h𝒰sub hK𝒰
        obtain ⟨r, hr, π, rfl⟩ := horeps_cov F hFℱ
        have hFsub : (π • r).carrier ⊆ p.1 := by
          rw [← h𝒰eq]
          exact Set.subset_iUnion₂_of_subset (π • r).carrier hK𝒰 Set.Subset.rfl
        have hrsub : r.carrier ⊆ p.1 := by
          intro y hy
          have hmem : π.1 • y ∈ p.1 := hFsub (Set.smul_mem_smul_set hy)
          have hfix : π.1 • p.1 = p.1 :=
            hsup π.1 fun {a} ha => dclFixing_apply_of_mem π (Finset.mem_coe.mp ha)
          rw [← hfix] at hmem
          exact Set.smul_mem_smul_set_iff.mp hmem
        exact Set.mem_iUnion₂.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hrsub⟩,
          Set.mem_iUnion.mpr ⟨π, hxK⟩⟩
      · refine Set.iUnion₂_subset fun r hr => Set.iUnion_subset fun π => ?_
        have hrsub : r.carrier ⊆ p.1 := (Finset.mem_filter.mp hr).2
        have hfix : π.1 • p.1 = p.1 :=
          hsup π.1 fun {a} ha => dclFixing_apply_of_mem π (Finset.mem_coe.mp ha)
        rw [← hfix]
        exact Set.smul_set_mono hrsub
    intro p₁ p₂ hp₁ hp₂ hsup₁ hsup₂ hsig
    have h1 : p₁.1 = p₂.1 := by rw [hreconstruct hp₁ hsup₁, hreconstruct hp₂ hsup₂, hsig]
    have h2 : p₁.2 = p₂.2 := by
      have heq_compl : ∀ {U V : Set X}, U ∪ V = Set.univ → Disjoint U V → V = Uᶜ := by
        intro U V hUV hdisj
        ext x; simp only [Set.mem_compl_iff]
        exact ⟨fun hxV hxU => Set.disjoint_left.mp hdisj hxU hxV,
          fun hxU => (hUV ▸ Set.mem_univ x).resolve_left hxU⟩
      rw [heq_compl hp₁.1 hp₁.2.1, heq_compl hp₂.1 hp₂.2.1, h1]
    exact Prod.ext h1 h2
  refine ⟨validSigs.attach.image fun B => repP B.1 B.2, ?_, ?_, ?_⟩
  · calc (validSigs.attach.image fun B => repP B.1 B.2).card
        ≤ validSigs.attach.card := Finset.card_image_le
      _ = validSigs.card := Finset.card_attach
      _ ≤ oreps.powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ oreps.card := Finset.card_powerset _
      _ ≤ 2 ^ (l * (sys.univBound N + 1) ^ d) := Nat.pow_le_pow_right (by decide) horeps_card
  · intro p hp
    obtain ⟨⟨B, hB⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact hrepP_mem B hB
  · intro p hp
    obtain ⟨S, hScl, hScard, hSU, -⟩ := sys.splits_clSupp_card_le hℱinv hℱorb hℱdim hp
    obtain ⟨g, hgS₀⟩ := hS₀univ S hScl hScard
    have hgp_mem : g • p ∈ Gset := hG_inv g hp
    have hgp_sup : MulAction.Supports G (S₀ : Set Imag) (g • p).1 :=
      (DclSystem.supports_image_smul hSU g).mono (Finset.coe_subset.mpr hgS₀)
    have hBmem : sig (g • p) ∈ validSigs := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), g • p, hgp_mem, hgp_sup, rfl⟩
    refine ⟨repP (sig (g • p)) hBmem,
      Finset.mem_image.mpr ⟨⟨sig (g • p), hBmem⟩, Finset.mem_attach _ _, rfl⟩, g⁻¹, ?_⟩
    have hEq : repP (sig (g • p)) hBmem = g • p :=
      hsig_inj (hrepP_mem _ hBmem) hgp_mem (hrepP_sup _ hBmem) hgp_sup (hrepP_sig _ hBmem)
    change g⁻¹ • repP (sig (g • p)) hBmem = p
    rw [hEq, inv_smul_smul]

/-- **Orbit-finiteness of splits in `ModClosureSystem`:** if `ℱ` is `G`-invariant with at most
`l` orbits under `G` and `(sys.clSupp F).card ≤ d` for every `F ∈ ℱ`, then the set of splits of
`DclFSSet.carrier '' ℱ` is `OrbitFinite G A`. -/
theorem orbitFinite_splits (sys : ModClosureSystem G Imag) (A : Type*) [MulAction G A]
    {ℱ : Set (DclFSSet G Imag X)} {l d : ℕ}
    (hℱinv : ∀ g : G, ∀ {F}, F ∈ ℱ → g • F ∈ ℱ)
    (hℱorb : HasAtMostOrbits G ℱ l)
    (hℱdim : ∀ F ∈ ℱ, (sys.clSupp F).card ≤ d) :
    OrbitFinite G A {p : Set X × Set X | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2} := by
  have hEqv : ∀ g : G,
      g • {p : Set X × Set X | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2} =
        {p : Set X × Set X | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2} := by
    intro g; ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun h => by simpa [smul_inv_smul] using DclSystem.isSplit_smul_dcl hℱinv g h,
      fun h => DclSystem.isSplit_smul_dcl hℱinv g⁻¹ h⟩
  exact (orbitFinite_iff_exists_hasAtMostOrbits hEqv).mpr
    ⟨modSplitOrbitBound sys.clBound sys.univBound l d,
      sys.hasAtMostOrbits_splits hℱinv hℱorb hℱdim⟩

/-- **Explicit non-tower elementary upper bound on `modGenSuppBound (2 ^ ·)`.** When
`clBound = (2 ^ ·)` (as in vector spaces over `𝔽₂`) and `l ≤ 2 ^ a`, `modGenSuppBound (2 ^ ·)` is
bounded by a single exponential of polynomial exponent — never a variable-height tower. -/
theorem modGenSuppBound_pow2_le_pow :
    ∀ (k c₀ l d a : ℕ), l ≤ 2 ^ a →
      modGenSuppBound (2 ^ ·) k c₀ l d + 1 ≤
        2 ^ (k * (a + d + k * d * (c₀ + k * d + 1))) := by
  have hpow_self : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  intro k
  induction k with
  | zero => intro _ _ _ _ _; simp [modGenSuppBound]
  | succ k ih =>
    intro c₀ l d a hl
    let l' := modAddConstBound (2 ^ ·) c₀ d l d
    let a' := a + d * (c₀ + d + 1)
    have hl' : l' ≤ 2 ^ a' := by
      have hbase : 2 ^ (c₀ + d) + 1 ≤ 2 ^ (c₀ + d + 1) := by
        have hpos : 1 ≤ 2 ^ (c₀ + d) := Nat.one_le_pow _ _ (by decide)
        rw [Nat.pow_succ]; omega
      calc l' = l * (2 ^ (c₀ + d) + 1) ^ d := rfl
        _ ≤ 2 ^ a * (2 ^ (c₀ + d + 1)) ^ d :=
            Nat.mul_le_mul hl (Nat.pow_le_pow_left hbase d)
        _ = 2 ^ a * 2 ^ (d * (c₀ + d + 1)) := by
            rw [← Nat.pow_mul, Nat.mul_comm (c₀ + d + 1) d]
        _ = 2 ^ a' := (Nat.pow_add 2 a _).symm
    let M := c₀ + (k + 1) * d + 1
    let S := a + d + (k + 1) * d * M
    have hih := ih (c₀ + d) l' d a' hl'
    have hexp_le : k * (a' + d + k * d * (c₀ + d + k * d + 1)) ≤ k * S := by
      refine Nat.mul_le_mul_left k ?_
      have hM_eq : c₀ + d + k * d + 1 = M := by
        dsimp [M]; rw [Nat.succ_mul, Nat.add_comm (k * d) d, ← Nat.add_assoc]
      have h1 : d * (c₀ + d + 1) ≤ d * M :=
        Nat.mul_le_mul_left d (by dsimp [M]; rw [Nat.succ_mul]; omega)
      have hsum_kd : d * M + k * d * M = (k + 1) * d * M := by
        rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
      dsimp [a', S]
      rw [hM_eq]
      omega
    let g := modGenSuppBound (2 ^ ·) k (c₀ + d) l' d
    have hg : g + 1 ≤ 2 ^ (k * S) := hih.trans (Nat.pow_le_pow_right (by decide) hexp_le)
    have hd : d + 1 ≤ 2 ^ d := hpow_self d
    have hX_pos : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have hY_pos : 1 ≤ 2 ^ (k * S) := Nat.one_le_pow _ _ (by decide)
    have hXY : 2 ^ d + 2 ^ (k * S) ≤ 2 ^ d * 2 ^ (k * S) + 1 := by
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hX_pos
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hY_pos
      rw [hx, hy]
      have : (1 + x) * (1 + y) = 1 + x + y + x * y := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.one_mul]
        omega
      omega
    have hprod : d + g + 1 ≤ 2 ^ d * 2 ^ (k * S) := by omega
    by_cases hl0 : l = 0
    · simp only [modGenSuppBound, hl0, zero_mul, zero_add]
      exact Nat.one_le_pow _ _ (by decide)
    · have hl_pos : 1 ≤ l := Nat.pos_of_ne_zero hl0
      have hl_step : l * (d + g) + 1 ≤ l * (d + g + 1) := by
        rw [Nat.mul_add l (d + g) 1, Nat.mul_one]; omega
      calc modGenSuppBound (2 ^ ·) (k + 1) c₀ l d + 1
          = l * (d + g) + 1 := rfl
        _ ≤ l * (d + g + 1) := hl_step
        _ ≤ 2 ^ a * (2 ^ d * 2 ^ (k * S)) := Nat.mul_le_mul hl hprod
        _ = 2 ^ (a + d + k * S) := by rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_assoc]
        _ ≤ 2 ^ ((k + 1) * S) := by
            refine Nat.pow_le_pow_right (by decide) ?_
            rw [Nat.succ_mul, Nat.add_comm (k * S) S]
            have haS : a + d ≤ S := by dsimp [S]; omega
            omega

/-- **Fixed-height elementary upper bound on `modSplitOrbitBound (2 ^ ·) (2 ^ ·) l d`:** when
`l ≤ 2 ^ a`, `modSplitOrbitBound (2 ^ ·) (2 ^ ·) l d ≤ 2 ^ (2 ^ (a + d * (2 ^ (2 ^ E) + 1)))` where
`E := 2 * d * (a + d + 2 * d * d * (2 * d * d + 1))` (fixed tower height, independent of `l` and
`d`). -/
theorem modSplitOrbitBound_pow2_le_elementary {l d a : ℕ} (hl : l ≤ 2 ^ a) :
    let E := 2 * d * (a + d + 2 * d * d * (2 * d * d + 1))
    modSplitOrbitBound (2 ^ ·) (2 ^ ·) l d ≤
      2 ^ (2 ^ (a + d * (2 ^ (2 ^ E) + 1))) := by
  intro E
  have hgen : modGenSuppBound (2 ^ ·) (2 * d) 0 l d ≤ 2 ^ E := by
    have h := modGenSuppBound_pow2_le_pow (2 * d) 0 l d a hl
    simp only [Nat.zero_add] at h
    exact (Nat.le_succ _).trans h
  let N := modSplitSuppBound (2 ^ ·) l d
  have hN : N ≤ 2 ^ (2 ^ E) := Nat.pow_le_pow_right (by decide) hgen
  have hbase : 2 ^ N + 1 ≤ 2 ^ (2 ^ (2 ^ E) + 1) := by
    have h1 : 2 ^ N ≤ 2 ^ (2 ^ (2 ^ E)) := Nat.pow_le_pow_right (by decide) hN
    have hpos : 1 ≤ 2 ^ (2 ^ (2 ^ E)) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.pow_succ]; omega
  refine Nat.pow_le_pow_right (by decide) ?_
  calc l * (2 ^ N + 1) ^ d
      ≤ 2 ^ a * (2 ^ (2 ^ (2 ^ E) + 1)) ^ d :=
        Nat.mul_le_mul hl (Nat.pow_le_pow_left hbase d)
    _ = 2 ^ a * 2 ^ (d * (2 ^ (2 ^ E) + 1)) := by
        rw [← Nat.pow_mul, Nat.mul_comm _ d]
    _ = 2 ^ (a + d * (2 ^ (2 ^ E) + 1)) := (Nat.pow_add 2 a _).symm

end Splits

end ModClosureSystem

end Cslib.Nominal
