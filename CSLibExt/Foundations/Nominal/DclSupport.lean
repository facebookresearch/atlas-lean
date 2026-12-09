/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.EqualityAtoms

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# Deductively closed imaginary support systems and Lemma 2

Over structures such as nested equality atoms `(ℕ², =₁, =)` (Section 2 of Klin, Lasota, and
Toruńczyk, FoSSaCS 2021), least supports fail in the real sort, blocking a direct application of
Section 6's split combinatorics. Passing to an imaginary sort `Imag` equipped with an equivariant,
idempotent, stabilizer-preserving deductive closure `dcl : Imag → Finset Imag` restores least
`dcl`-closed supports and relative orbit bounds.

## Main definitions

* `Cslib.Nominal.DclSystem G Imag`: a group `G` acting on an imaginary sort `Imag` with closure
  `dcl`, `dcl`-closed support intersection, fresh movement over `dcl`-closed constants, profile
  amalgamation, and universal `dcl`-closed containers bounded by `univBound`.
* `Cslib.Nominal.DclNominalSet G Imag X`: a `G`-set `X` whose elements admit finite supports in
  `Imag`.
* `Cslib.Nominal.DclFSSet G Imag X`: finitely supported subsets of `X` over `(G, Imag)`.
* `Cslib.Nominal.DclSystem.dclSupp`, `Cslib.Nominal.DclSystem.dclSuppOver`: unique least
  `dcl`-closed supports and relative supports over `dcl`-closed constant sets.
* `Cslib.Nominal.DclSystem.ofPerm`: the canonical `DclSystem (Equiv.Perm Atom) Atom` over pure
  equality atoms with `dcl a = {a}` and `univBound = id`.

## Main results

* `DclSystem.dclSupp_subset_of_isClosed`: minimality of `dclSupp` among `dcl`-closed supports.
* `DclSystem.hasAtMostOrbits_add_constants`: **Lemma 2** over any `DclSystem` — adding a constant
  set `T` with `C ∪ T` `dcl`-closed multiplies the orbit count `l` of a family of relative
  dimension at most `d` by at most `(|T| + 1) ^ d`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 5, 6, and 9, Lemma 2.
-/

@[expose] public section

namespace Cslib.Nominal

open scoped Pointwise

/-! ### Deductively closed imaginary support systems -/

/-- A deductively closed imaginary support system for a group `G` acting on `Imag`: an equivariant,
idempotent, stabilizer-preserving closure operator `dcl : Imag → Finset Imag` satisfying support
intersection on `dcl`-closed finite sets, fresh movement over `dcl`-closed constants, profile
amalgamation, and bounded universal `dcl`-closed containers. -/
structure DclSystem (G Imag : Type*) [Group G] [MulAction G Imag] [DecidableEq Imag] where
  /-- Finite deductive closure of an imaginary element. -/
  dcl : Imag → Finset Imag
  /-- Every element lies in its own closure. -/
  mem_dcl_self : ∀ u : Imag, u ∈ dcl u
  /-- Transitivity of closure. -/
  dcl_subset_of_mem : ∀ {u v : Imag}, v ∈ dcl u → dcl v ⊆ dcl u
  /-- Equivariance of closure under `G`. -/
  dcl_smul : ∀ (g : G) (u : Imag), dcl (g • u) = (dcl u).image (g • ·)
  /-- Fixing an element fixes its deductive closure pointwise. -/
  smul_eq_of_mem_dcl : ∀ {g : G} {u v : Imag}, g • u = u → v ∈ dcl u → g • v = v
  /-- Pointwise stabilizers of `dcl`-closed finite sets satisfy support intersection. -/
  support_inter : ∀ {U S : Finset Imag}, (∀ u ∈ U, dcl u ⊆ U) → (∀ u ∈ S, dcl u ⊆ S) →
    ∀ g : G, (∀ u ∈ U, u ∈ S → g • u = u) →
      g ∈ Subgroup.closure ({σ : G | ∀ u ∈ U, σ • u = u} ∪ {σ : G | ∀ u ∈ S, σ • u = u})
  /-- Moving `A \ C` disjointly from `B \ C` while fixing `C` pointwise, for `dcl`-closed sets. -/
  exists_fresh : ∀ {C A B : Finset Imag}, (∀ u ∈ C, dcl u ⊆ C) → (∀ u ∈ A, dcl u ⊆ A) →
    (∀ u ∈ B, dcl u ⊆ B) →
      ∃ g : G, (∀ c ∈ C, g • c = c) ∧ Disjoint ((A \ C).image (g • ·)) (B \ C)
  /-- Two group elements with matching `B`-incidence on a `dcl`-closed set `A` differ on `A` by an
  element of `G` fixing `B` pointwise. -/
  exists_fixing_eq_of_agree : ∀ {B A : Finset Imag}, (∀ u ∈ B, dcl u ⊆ B) →
    (∀ u ∈ A, dcl u ⊆ A) → ∀ g₁ g₂ : G,
      (∀ u ∈ A, (g₁ • u ∈ B ↔ g₂ • u ∈ B) ∧ (g₁ • u ∈ B → g₁ • u = g₂ • u)) →
        ∃ σ : G, (∀ b ∈ B, σ • b = b) ∧ ∀ u ∈ A, σ • (g₁ • u) = g₂ • u
  /-- Size bound for universal `dcl`-closed containers. -/
  univBound : ℕ → ℕ
  /-- Every `dcl`-closed set of size at most `N` maps into a single `dcl`-closed container of size
  at most `univBound N`. -/
  exists_universal : ∀ N : ℕ, ∃ S₀ : Finset Imag, (∀ u ∈ S₀, dcl u ⊆ S₀) ∧
    S₀.card ≤ univBound N ∧ ∀ S : Finset Imag, (∀ u ∈ S, dcl u ⊆ S) → S.card ≤ N →
      ∃ g : G, S.image (g • ·) ⊆ S₀

/-- Pointwise stabilizer subgroup of `C : Finset Imag` in `G`. -/
abbrev dclFixing (G : Type*) [Group G] {Imag : Type*} [MulAction G Imag]
    (C : Finset Imag) : Subgroup G :=
  fixingSubgroup G (C : Set Imag)

theorem mem_dclFixing_iff {G Imag : Type*} [Group G] [MulAction G Imag]
    {C : Finset Imag} {g : G} :
    g ∈ dclFixing G C ↔ ∀ c ∈ C, g • c = c := by
  rw [dclFixing, mem_fixingSubgroup_iff]
  simp only [Finset.mem_coe]

theorem dclFixing_apply_of_mem {G Imag : Type*} [Group G] [MulAction G Imag]
    {C : Finset Imag} (π : dclFixing G C) {c : Imag} (hc : c ∈ C) :
    π.1 • c = c :=
  mem_dclFixing_iff.mp π.2 c hc

theorem dclFixing_mem_iff {G Imag : Type*} [Group G] [MulAction G Imag]
    {C : Finset Imag} (π : dclFixing G C) (u : Imag) :
    π.1 • u ∈ C ↔ u ∈ C := by
  refine ⟨fun h => ?_, fun h => (dclFixing_apply_of_mem π h).symm ▸ h⟩
  have h' := dclFixing_apply_of_mem π⁻¹ h
  change π.1⁻¹ • (π.1 • u) = π.1 • u at h'
  rw [inv_smul_smul] at h'
  exact h' ▸ h

/-- A `G`-set `X` is finitely supported over `Imag` when every element admits a finite support in
`Imag`. -/
class DclNominalSet (G Imag X : Type*) [Group G] [MulAction G Imag] [MulAction G X] : Prop where
  /-- Every element of `X` is supported by a finite subset of `Imag`. -/
  finiteSupport : ∀ x : X, ∃ S : Finset Imag, MulAction.Supports G (S : Set Imag) x

/-! ### Finitely supported powerset over `(G, Imag)` -/

/-- A subset of `X` finitely supported in `Imag` under `G`. -/
@[ext]
structure DclFSSet (G Imag X : Type*) [Group G] [MulAction G Imag] [DecidableEq Imag]
    [MulAction G X] where
  /-- The underlying set of elements. -/
  carrier : Set X
  /-- Existence of a finite support in `Imag` under `G`. -/
  finiteSupport : ∃ S : Finset Imag, MulAction.Supports G (S : Set Imag) carrier

namespace DclFSSet

section Basic

variable {G Imag X : Type*} [Group G] [MulAction G Imag] [DecidableEq Imag] [MulAction G X]

private theorem supports_image_smul_carrier {S : Finset Imag} {A : Set X}
    (h : MulAction.Supports G (S : Set Imag) A) (g : G) :
    MulAction.Supports G ((S.image (g • ·) : Finset Imag) : Set Imag) (g • A) := by
  intro σ hσ
  have hfix : (g⁻¹ * σ * g) • A = A := by
    apply h
    intro u hu
    have hgu : σ • (g • u) = g • u :=
      hσ (Finset.mem_coe.mpr (Finset.mem_image_of_mem (g • ·) (Finset.mem_coe.mp hu)))
    calc (g⁻¹ * σ * g) • u = g⁻¹ • (σ • (g • u)) := by rw [mul_smul, mul_smul]
      _ = g⁻¹ • (g • u) := by rw [hgu]
      _ = u := inv_smul_smul g u
  calc σ • (g • A) = (σ * g) • A := (mul_smul σ g A).symm
    _ = (g * (g⁻¹ * σ * g)) • A := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = g • ((g⁻¹ * σ * g) • A) := mul_smul _ _ _
    _ = g • A := by rw [hfix]

instance : MulAction G (DclFSSet G Imag X) where
  smul g F :=
    { carrier := g • F.carrier
      finiteSupport := by
        obtain ⟨S, hS⟩ := F.finiteSupport
        exact ⟨S.image (g • ·), supports_image_smul_carrier hS g⟩ }
  one_smul F := DclFSSet.ext (one_smul G F.carrier)
  mul_smul g₁ g₂ F := DclFSSet.ext (mul_smul g₁ g₂ F.carrier)

@[simp]
theorem smul_carrier (g : G) (F : DclFSSet G Imag X) :
    (g • F).carrier = g • F.carrier := rfl

@[simp]
theorem fixing_smul_carrier {C : Finset Imag} (π : dclFixing G C) (F : DclFSSet G Imag X) :
    (π • F).carrier = π.1 • F.carrier := rfl

instance : DclNominalSet G Imag (DclFSSet G Imag X) where
  finiteSupport F := F.finiteSupport.imp fun _ hS g hg => DclFSSet.ext (hS g hg)

theorem supports_iff_carrier {S : Finset Imag} {F : DclFSSet G Imag X} :
    MulAction.Supports G (S : Set Imag) F ↔ MulAction.Supports G (S : Set Imag) F.carrier :=
  ⟨fun h g hg => congrArg DclFSSet.carrier (h g hg), fun h g hg => DclFSSet.ext (h g hg)⟩

/-- Intersecting `F` with a `dclFixing G C`-invariant set `D` preserves finite support. -/
def interInvariant (C : Finset Imag) (D : Set X)
    (hD : ∀ π : dclFixing G C, π.1 • D = D) (F : DclFSSet G Imag X) : DclFSSet G Imag X where
  carrier := F.carrier ∩ D
  finiteSupport := by
    obtain ⟨S, hS⟩ := F.finiteSupport
    refine ⟨S ∪ C, fun g hg => ?_⟩
    have hgC : g ∈ dclFixing G C :=
      mem_dclFixing_iff.mpr fun c hc => hg (Finset.mem_coe.mpr (Finset.mem_union_right _ hc))
    have hF : g • F.carrier = F.carrier :=
      hS g fun {u} hu => hg (Finset.mem_coe.mpr (Finset.mem_union_left _ hu))
    rw [Set.smul_set_inter, hF, hD ⟨g, hgC⟩]

@[simp]
theorem interInvariant_carrier (C : Finset Imag) (D : Set X)
    (hD : ∀ π : dclFixing G C, π.1 • D = D) (F : DclFSSet G Imag X) :
    (F.interInvariant C D hD).carrier = F.carrier ∩ D := rfl

theorem interInvariant_smul (C : Finset Imag) (D : Set X)
    (hD : ∀ π : dclFixing G C, π.1 • D = D) (π : dclFixing G C) (F : DclFSSet G Imag X) :
    (π • F).interInvariant C D hD = π • F.interInvariant C D hD := by
  ext x
  change x ∈ (π.1 • F.carrier) ∩ D ↔ x ∈ π.1 • (F.carrier ∩ D)
  rw [Set.smul_set_inter, hD π]

end Basic

end DclFSSet

namespace DclSystem

section ClosureAndSupport

variable {G Imag X : Type*} [Group G] [MulAction G Imag] [DecidableEq Imag]

/-- A finite set `S` is `dcl`-closed when `sys.dcl u ⊆ S` for every `u ∈ S`. -/
def IsClosed (sys : DclSystem G Imag) (S : Finset Imag) : Prop :=
  ∀ u ∈ S, sys.dcl u ⊆ S

/-- Deductive closure `⋃_{u ∈ S} sys.dcl u` of a finite set `S`. -/
def closure (sys : DclSystem G Imag) (S : Finset Imag) : Finset Imag :=
  S.biUnion sys.dcl

theorem subset_closure (sys : DclSystem G Imag) (S : Finset Imag) : S ⊆ sys.closure S :=
  fun u hu => Finset.mem_biUnion.mpr ⟨u, hu, sys.mem_dcl_self u⟩

theorem isClosed_closure (sys : DclSystem G Imag) (S : Finset Imag) :
    sys.IsClosed (sys.closure S) := by
  intro v hv w hw
  obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨u, hu, sys.dcl_subset_of_mem hvu hw⟩

theorem isClosed_empty (sys : DclSystem G Imag) : sys.IsClosed ∅ :=
  fun _ h => absurd h (Finset.notMem_empty _)

theorem IsClosed.union {sys : DclSystem G Imag} {U V : Finset Imag}
    (hU : sys.IsClosed U) (hV : sys.IsClosed V) : sys.IsClosed (U ∪ V) := by
  intro u hu
  rcases Finset.mem_union.mp hu with h | h
  · exact (hU u h).trans Finset.subset_union_left
  · exact (hV u h).trans Finset.subset_union_right

theorem IsClosed.inter {sys : DclSystem G Imag} {U V : Finset Imag}
    (hU : sys.IsClosed U) (hV : sys.IsClosed V) : sys.IsClosed (U ∩ V) := by
  intro u hu
  obtain ⟨huU, huV⟩ := Finset.mem_inter.mp hu
  exact Finset.subset_inter (hU u huU) (hV u huV)

theorem IsClosed.biUnion {sys : DclSystem G Imag} {ι : Type*} (s : Finset ι)
    {f : ι → Finset Imag} (hf : ∀ i ∈ s, sys.IsClosed (f i)) :
    sys.IsClosed (s.biUnion f) := by
  intro u hu
  obtain ⟨i, hi, hu'⟩ := Finset.mem_biUnion.mp hu
  exact (hf i hi u hu').trans (Finset.subset_biUnion_of_mem f hi)

theorem IsClosed.image_smul {sys : DclSystem G Imag} {S : Finset Imag}
    (hS : sys.IsClosed S) (g : G) : sys.IsClosed (S.image (g • ·)) := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  rw [sys.dcl_smul]
  exact Finset.image_subset_image (hS u hu)

section Action

variable [MulAction G X]

theorem supports_closure_iff (sys : DclSystem G Imag) {S : Finset Imag} {x : X} :
    MulAction.Supports G (sys.closure S : Set Imag) x ↔
      MulAction.Supports G (S : Set Imag) x := by
  refine ⟨fun h g hg => h g fun {v} hv => ?_,
    fun h => h.mono (Finset.coe_subset.mpr (sys.subset_closure S))⟩
  obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
  exact sys.smul_eq_of_mem_dcl (hg (Finset.mem_coe.mpr hu)) hvu

theorem IsClosed.supports_inter {sys : DclSystem G Imag} {U S : Finset Imag}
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

theorem supports_image_smul {S : Finset Imag} {x : X}
    (h : MulAction.Supports G (S : Set Imag) x) (g : G) :
    MulAction.Supports G ((S.image (g • ·) : Finset Imag) : Set Imag) (g • x) := by
  intro σ hσ
  have hfix : (g⁻¹ * σ * g) • x = x := by
    apply h
    intro u hu
    have hgu : σ • (g • u) = g • u :=
      hσ (Finset.mem_coe.mpr (Finset.mem_image_of_mem (g • ·) (Finset.mem_coe.mp hu)))
    calc (g⁻¹ * σ * g) • u = g⁻¹ • (σ • (g • u)) := by rw [mul_smul, mul_smul]
      _ = g⁻¹ • (g • u) := by rw [hgu]
      _ = u := inv_smul_smul g u
  calc σ • (g • x) = (σ * g) • x := (mul_smul σ g x).symm
    _ = (g * (g⁻¹ * σ * g)) • x := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = g • ((g⁻¹ * σ * g) • x) := mul_smul _ _ _
    _ = g • x := by rw [hfix]

variable [DclNominalSet G Imag X]

theorem exists_closed_support (sys : DclSystem G Imag) (x : X) :
    ∃ n, ∃ S : Finset Imag,
      sys.IsClosed S ∧ S.card = n ∧ MulAction.Supports G (S : Set Imag) x := by
  obtain ⟨S, hS⟩ := DclNominalSet.finiteSupport (G := G) (Imag := Imag) x
  exact ⟨(sys.closure S).card, sys.closure S, sys.isClosed_closure S, rfl,
    (sys.supports_closure_iff).mpr hS⟩

/-- A `dcl`-closed support of `x` of minimum cardinality: a `dcl`-closed finite subset of `Imag`
supporting `x`, chosen with `Nat.find`; `dclSupp_subset_of_isClosed` shows it is contained in
every `dcl`-closed finite support of `x`. -/
noncomputable def dclSupp (sys : DclSystem G Imag) (x : X) : Finset Imag := by
  classical
  exact (Nat.find_spec (sys.exists_closed_support x)).choose

theorem dclSupp_spec (sys : DclSystem G Imag) (x : X) :
    sys.IsClosed (sys.dclSupp x) ∧ (sys.dclSupp x).card =
      (by classical exact Nat.find (sys.exists_closed_support x)) ∧
      MulAction.Supports G (sys.dclSupp x : Set Imag) x := by
  classical
  exact (Nat.find_spec (sys.exists_closed_support x)).choose_spec

theorem isClosed_dclSupp (sys : DclSystem G Imag) (x : X) : sys.IsClosed (sys.dclSupp x) :=
  (sys.dclSupp_spec x).1

theorem dclSupp_supports (sys : DclSystem G Imag) (x : X) :
    MulAction.Supports G (sys.dclSupp x : Set Imag) x :=
  (sys.dclSupp_spec x).2.2

/-- **Minimality of `dclSupp`.** Every `dcl`-closed finite support of `x` contains `sys.dclSupp x`.
-/
theorem dclSupp_subset_of_isClosed (sys : DclSystem G Imag) {x : X} {T : Finset Imag}
    (hT : sys.IsClosed T) (hsup : MulAction.Supports G (T : Set Imag) x) :
    sys.dclSupp x ⊆ T := by
  classical
  have hspec := sys.dclSupp_spec x
  have hcl : sys.IsClosed (sys.dclSupp x) := hspec.1
  have hcard : (sys.dclSupp x).card = Nat.find (sys.exists_closed_support x) := hspec.2.1
  have hS : MulAction.Supports G (sys.dclSupp x : Set Imag) x := hspec.2.2
  have hinter_cl := hcl.inter hT
  have hinter_sup := hcl.supports_inter hT hS hsup
  have hle : Nat.find (sys.exists_closed_support x) ≤ (sys.dclSupp x ∩ T).card :=
    Nat.find_min' (sys.exists_closed_support x) ⟨_, hinter_cl, rfl, hinter_sup⟩
  have heq : sys.dclSupp x ∩ T = sys.dclSupp x :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hcard ▸ hle)
  intro u hu
  exact (Finset.mem_inter.mp (heq ▸ hu)).2

/-- For any finite support `T` of `x`, `sys.dclSupp x` is contained in `sys.closure T`. -/
theorem dclSupp_subset_closure (sys : DclSystem G Imag) {x : X} {T : Finset Imag}
    (hsup : MulAction.Supports G (T : Set Imag) x) : sys.dclSupp x ⊆ sys.closure T :=
  sys.dclSupp_subset_of_isClosed (sys.isClosed_closure T) ((sys.supports_closure_iff).mpr hsup)

@[simp]
theorem dclSupp_smul (sys : DclSystem G Imag) (g : G) (x : X) :
    sys.dclSupp (g • x) = (sys.dclSupp x).image (g • ·) := by
  apply Finset.Subset.antisymm
  · exact sys.dclSupp_subset_of_isClosed ((sys.isClosed_dclSupp x).image_smul g)
      (supports_image_smul (sys.dclSupp_supports x) g)
  · have h := sys.dclSupp_subset_of_isClosed ((sys.isClosed_dclSupp (g • x)).image_smul g⁻¹)
      (supports_image_smul (sys.dclSupp_supports (g • x)) g⁻¹)
    rw [inv_smul_smul] at h
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (h hu)
    simpa [smul_inv_smul] using hw

theorem smul_eq_of_eqOn_dclSupp (sys : DclSystem G Imag) {g₁ g₂ : G} {x : X}
    (h : ∀ u ∈ sys.dclSupp x, g₁ • u = g₂ • u) : g₁ • x = g₂ • x := by
  have hfix : (g₂⁻¹ * g₁) • x = x := by
    apply sys.dclSupp_supports x
    intro u hu
    rw [mul_smul, h u (Finset.mem_coe.mp hu), inv_smul_smul]
  calc g₁ • x = g₂ • ((g₂⁻¹ * g₁) • x) := by rw [← mul_smul, mul_inv_cancel_left]
    _ = g₂ • x := by rw [hfix]

/-! ### Relative least supports over `dcl`-closed constants -/

/-- The relative imaginary support of `x` over `C`: `sys.dclSupp x \ C`. It supports `x` under
`dclFixing G C` (`dclSuppOver_supports`). -/
noncomputable def dclSuppOver (sys : DclSystem G Imag) (C : Finset Imag) (x : X) : Finset Imag :=
  sys.dclSupp x \ C

@[simp]
theorem dclSuppOver_empty (sys : DclSystem G Imag) (x : X) :
    sys.dclSuppOver ∅ x = sys.dclSupp x :=
  Finset.sdiff_empty

theorem dclSuppOver_disjoint (sys : DclSystem G Imag) (C : Finset Imag) (x : X) :
    Disjoint (sys.dclSuppOver C x) C :=
  Finset.sdiff_disjoint

theorem dclSuppOver_union (sys : DclSystem G Imag) (C T : Finset Imag) (x : X) :
    sys.dclSuppOver (C ∪ T) x = sys.dclSuppOver C x \ T := by
  ext u
  simp only [dclSuppOver, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]

theorem isClosed_union_dclSuppOver (sys : DclSystem G Imag) {C : Finset Imag}
    (hC : sys.IsClosed C) (x : X) : sys.IsClosed (C ∪ sys.dclSuppOver C x) := by
  rw [dclSuppOver, Finset.union_sdiff_self_eq_union]
  exact hC.union (sys.isClosed_dclSupp x)

theorem dclSuppOver_supports (sys : DclSystem G Imag) (C : Finset Imag) (x : X) :
    MulAction.Supports (dclFixing G C) (sys.dclSuppOver C x : Set Imag) x := by
  intro π hπ
  apply sys.dclSupp_supports x π.1
  intro u hu
  by_cases huC : u ∈ C
  · exact dclFixing_apply_of_mem π huC
  · exact hπ (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hu, huC⟩))

theorem dclSuppOver_smul (sys : DclSystem G Imag) (C : Finset Imag) (π : dclFixing G C) (x : X) :
    sys.dclSuppOver C (π • x) = (sys.dclSuppOver C x).image (π.1 • ·) := by
  change sys.dclSupp (π.1 • x) \ C = (sys.dclSupp x \ C).image (π.1 • ·)
  rw [sys.dclSupp_smul]
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hvC⟩
    exact ⟨u, ⟨hu, fun huC => hvC ((dclFixing_mem_iff π u).mpr huC)⟩, rfl⟩
  · rintro ⟨u, ⟨hu, huC⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, fun hvC => huC ((dclFixing_mem_iff π u).mp hvC)⟩

theorem smul_eq_of_agree_on_dclSuppOver (sys : DclSystem G Imag) {C : Finset Imag}
    {π σ : dclFixing G C} {x : X}
    (h : ∀ u ∈ sys.dclSuppOver C x, π.1 • u = σ.1 • u) : π • x = σ • x := by
  apply sys.smul_eq_of_eqOn_dclSupp
  intro u hu
  by_cases huC : u ∈ C
  · rw [dclFixing_apply_of_mem π huC, dclFixing_apply_of_mem σ huC]
  · exact h u (Finset.mem_sdiff.mpr ⟨hu, huC⟩)

theorem dclSuppOver_eq_empty_iff (sys : DclSystem G Imag) {C : Finset Imag} (hC : sys.IsClosed C)
    (x : X) : sys.dclSuppOver C x = ∅ ↔ ∀ π : dclFixing G C, π • x = x := by
  refine ⟨fun h π => ?_, fun h => ?_⟩
  · apply sys.dclSuppOver_supports C x π
    rw [h]
    intro _ ha
    exact absurd ha (Finset.notMem_empty _)
  · have hsupC : MulAction.Supports G (C : Set Imag) x := fun g hg =>
      h ⟨g, mem_dclFixing_iff.mpr fun c hc => hg (Finset.mem_coe.mpr hc)⟩
    exact Finset.sdiff_eq_empty_iff_subset.mpr (sys.dclSupp_subset_of_isClosed hC hsupC)

omit [DclNominalSet G Imag X] in
theorem dclSuppOver_interInvariant_subset (sys : DclSystem G Imag) {C : Finset Imag}
    (hC : sys.IsClosed C) (D : Set X) (hD : ∀ π : dclFixing G C, π.1 • D = D)
    (F : DclFSSet G Imag X) :
    sys.dclSuppOver C (F.interInvariant C D hD) ⊆ sys.dclSuppOver C F := by
  have hsub : sys.dclSupp (F.interInvariant C D hD) ⊆ C ∪ sys.dclSuppOver C F := by
    apply sys.dclSupp_subset_of_isClosed (sys.isClosed_union_dclSuppOver hC F)
    intro g hg
    ext x
    have hgC : g ∈ dclFixing G C :=
      mem_dclFixing_iff.mpr fun c hc => hg (Finset.mem_coe.mpr (Finset.mem_union_left _ hc))
    have hF : g • F.carrier = F.carrier := by
      have hfix := sys.dclSuppOver_supports C F ⟨g, hgC⟩ fun {u} hu =>
        hg (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hu)))
      exact congrArg DclFSSet.carrier hfix
    change x ∈ g • (F.carrier ∩ D) ↔ x ∈ F.carrier ∩ D
    rw [Set.smul_set_inter, hF, hD ⟨g, hgC⟩]
  intro u hu
  obtain ⟨huI, huC⟩ := Finset.mem_sdiff.mp hu
  exact (Finset.mem_union.mp (hsub huI)).resolve_left huC

/-! ### Lemma 2: Adding constants to a `DclSystem` -/

/-- **Lemma 2 over `DclSystem`** (generalizing Klin, Lasota, and Toruńczyk, FoSSaCS 2021, Lemma 2):
for a `DclNominalSet` `X` over `(G, Imag)` with `[DecidableEq Imag]` and `dcl`-closed sets `C` and
`C ∪ T`, any `dclFixing G C`-invariant set `K ⊆ X` with at most `l` orbits under `dclFixing G C`
and `(sys.dclSuppOver C x).card ≤ d` for all `x ∈ K` has at most `l * (T.card + 1) ^ d` orbits
under `dclFixing G (C ∪ T)`. -/
theorem hasAtMostOrbits_add_constants (sys : DclSystem G Imag) {C : Finset Imag}
    (T : Finset Imag) (hC : sys.IsClosed C) (hCT : sys.IsClosed (C ∪ T))
    {K : Set X} {l d : ℕ}
    (hKinv : ∀ π : dclFixing G C, ∀ {x}, x ∈ K → π • x ∈ K)
    (hKorb : HasAtMostOrbits (dclFixing G C) K l)
    (hKdim : ∀ x ∈ K, (sys.dclSuppOver C x).card ≤ d) :
    HasAtMostOrbits (dclFixing G (C ∪ T)) K (l * (T.card + 1) ^ d) := by
  classical
  obtain ⟨reps, hreps_card, hreps_sub, hreps_cov⟩ := hKorb
  let T' : Finset Imag := T \ C
  have hT'card : T'.card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
  let Prof (r : X) := ↥(sys.dclSuppOver C r) → Option ↥T'
  let profOf (r : X) (π : dclFixing G C) : Prof r := fun u =>
    if h : π.1 • u.1 ∈ T' then some ⟨π.1 • u.1, h⟩ else none
  let validProfs (r : X) : Finset (Prof r) :=
    Finset.univ.filter fun p => ∃ π : dclFixing G C, profOf r π = p
  have hchoose : ∀ (r : X) (p : Prof r), p ∈ validProfs r →
      ∃ π : dclFixing G C, profOf r π = p := fun r p hp => (Finset.mem_filter.mp hp).2
  choose pickPerm hpickPerm using hchoose
  let newReps : Finset X :=
    reps.biUnion fun r => (validProfs r).attach.image fun p => pickPerm r p.1 p.2 • r
  refine ⟨newReps, ?_, ?_, ?_⟩
  · calc newReps.card
        ≤ ∑ r ∈ reps, ((validProfs r).attach.image fun p => pickPerm r p.1 p.2 • r).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ r ∈ reps, (T.card + 1) ^ d := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrcard : (sys.dclSuppOver C r).card ≤ d := hKdim r (hreps_sub hr)
          have hProfCard : Fintype.card (Prof r) = (T'.card + 1) ^ (sys.dclSuppOver C r).card := by
            dsimp only [Prof]
            rw [Fintype.card_fun, Fintype.card_option, Fintype.card_coe, Fintype.card_coe]
          calc ((validProfs r).attach.image fun p => pickPerm r p.1 p.2 • r).card
              ≤ (validProfs r).attach.card := Finset.card_image_le
            _ = (validProfs r).card := Finset.card_attach
            _ ≤ (Finset.univ : Finset (Prof r)).card := Finset.card_filter_le _ _
            _ = Fintype.card (Prof r) := Finset.card_univ
            _ = (T'.card + 1) ^ (sys.dclSuppOver C r).card := hProfCard
            _ ≤ (T.card + 1) ^ (sys.dclSuppOver C r).card :=
                Nat.pow_le_pow_left (Nat.succ_le_succ hT'card) _
            _ ≤ (T.card + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) hrcard
      _ = reps.card * (T.card + 1) ^ d := by simp
      _ ≤ l * (T.card + 1) ^ d := Nat.mul_le_mul_right _ hreps_card
  · intro x hx
    obtain ⟨r, hr, hx'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.mp hx'
    exact hKinv (pickPerm r p hp) (hreps_sub hr)
  · intro x hxK
    obtain ⟨r, hr, π, rfl⟩ := hreps_cov x hxK
    let p : Prof r := profOf r π
    have hp : p ∈ validProfs r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, π, rfl⟩
    let π₀ : dclFixing G C := pickPerm r p hp
    have hprof : profOf r π₀ = profOf r π := hpickPerm r p hp
    have hmem : π₀ • r ∈ newReps := Finset.mem_biUnion.mpr
      ⟨r, hr, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩
    refine ⟨π₀ • r, hmem, ?_⟩
    have hA : sys.IsClosed (C ∪ sys.dclSuppOver C r) := sys.isClosed_union_dclSuppOver hC r
    obtain ⟨σ, hσB, hσA⟩ := sys.exists_fixing_eq_of_agree hCT hA π₀.1 π.1 fun u hu => by
      rcases Finset.mem_union.mp hu with huC | huR
      · rw [dclFixing_apply_of_mem π₀ huC, dclFixing_apply_of_mem π huC]
        exact ⟨Iff.rfl, fun _ => rfl⟩
      · have hnotC₀ : π₀.1 • u ∉ C := fun h =>
          (Finset.mem_sdiff.mp huR).2 ((dclFixing_mem_iff π₀ u).mp h)
        have hnotC₁ : π.1 • u ∉ C := fun h =>
          (Finset.mem_sdiff.mp huR).2 ((dclFixing_mem_iff π u).mp h)
        have heval := congrFun hprof ⟨u, huR⟩
        dsimp only [profOf] at heval
        have hmemT₀ : π₀.1 • u ∈ C ∪ T ↔ π₀.1 • u ∈ T' := by
          simp only [T', Finset.mem_union, Finset.mem_sdiff, hnotC₀, false_or, not_false_eq_true,
            and_true]
        have hmemT₁ : π.1 • u ∈ C ∪ T ↔ π.1 • u ∈ T' := by
          simp only [T', Finset.mem_union, Finset.mem_sdiff, hnotC₁, false_or, not_false_eq_true,
            and_true]
        by_cases h₀ : π₀.1 • u ∈ T'
        · simp only [h₀, ↓reduceDIte] at heval
          by_cases h₁ : π.1 • u ∈ T'
          · simp only [h₁, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at heval
            exact ⟨by rw [hmemT₀, hmemT₁]; exact ⟨fun _ => h₁, fun _ => h₀⟩, fun _ => heval⟩
          · simp only [h₁, ↓reduceDIte, reduceCtorEq] at heval
        · simp only [h₀, ↓reduceDIte] at heval
          by_cases h₁ : π.1 • u ∈ T'
          · simp only [h₁, ↓reduceDIte, reduceCtorEq] at heval
          · exact ⟨by rw [hmemT₀, hmemT₁]; exact ⟨fun h => absurd h h₀, fun h => absurd h h₁⟩,
              fun h => absurd (hmemT₀.mp h) h₀⟩
    refine ⟨⟨σ, mem_dclFixing_iff.mpr hσB⟩, ?_⟩
    change σ • (π₀.1 • r) = π.1 • r
    rw [← mul_smul]
    apply sys.smul_eq_of_eqOn_dclSupp
    intro u hu
    rw [mul_smul]
    exact hσA u (by
      by_cases huC : u ∈ C
      · exact Finset.mem_union_left _ huC
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, huC⟩))

end Action

end ClosureAndSupport

/-! ### Canonical `DclSystem` over pure equality atoms -/

section EqualityAtoms

theorem mem_closure_fixing_perm {Atom : Type*} [Infinite Atom]
    (U S : Finset Atom) (π : Equiv.Perm Atom) (hπ : ∀ a ∈ U, a ∈ S → π • a = a) :
    π ∈ Subgroup.closure
      ({σ : Equiv.Perm Atom | ∀ a ∈ U, σ • a = a} ∪ {σ | ∀ a ∈ S, σ • a = a}) := by
  classical
  set H := Subgroup.closure
    ({σ : Equiv.Perm Atom | ∀ a ∈ U, σ • a = a} ∪ {σ | ∀ a ∈ S, σ • a = a})
  suffices key : ∀ n (π : Equiv.Perm Atom), ((U \ S).filter fun a => π a ≠ a).card = n →
      (∀ a ∈ U, a ∈ S → π a = a) → π ∈ H from key _ π rfl hπ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro π hn hfix
    by_cases hM : ((U \ S).filter fun a => π a ≠ a) = ∅
    · refine Subgroup.subset_closure (Or.inl fun a ha => ?_)
      by_cases haS : a ∈ S
      · exact hfix a ha haS
      · by_contra hne
        have hmem : a ∈ (U \ S).filter fun a => π a ≠ a :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, haS⟩, hne⟩
        rw [hM] at hmem
        exact Finset.notMem_empty _ hmem
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hM
    obtain ⟨haUS, hπa⟩ := Finset.mem_filter.mp ha
    obtain ⟨haU, haS⟩ := Finset.mem_sdiff.mp haUS
    have hcb : ∀ c, π c = c → c ≠ π a := fun c hcπ h => hπa (π.injective (h ▸ hcπ))
    have hρ : ∃ ρ ∈ H, ρ (π a) = a ∧ ∀ c ∈ U, π c = c → ρ c = c := by
      by_cases hbS : π a ∈ S
      · have hbU : π a ∉ U := fun hbU => hcb (π a) (hfix _ hbU hbS) rfl
        obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert (π a) (U ∪ S))
        simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
        obtain ⟨_, hzU, hzS⟩ := hz
        refine ⟨Equiv.swap a z * Equiv.swap z (π a), H.mul_mem ?_ ?_, ?_, ?_⟩
        · refine Subgroup.subset_closure (Or.inr fun c hc => ?_)
          exact Equiv.swap_apply_of_ne_of_ne (fun h => haS (h ▸ hc)) fun h => hzS (h ▸ hc)
        · refine Subgroup.subset_closure (Or.inl fun c hc => ?_)
          exact Equiv.swap_apply_of_ne_of_ne (fun h => hzU (h ▸ hc)) fun h => hbU (h ▸ hc)
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · intro c hc hcπ
          have hca : c ≠ a := fun h => hπa (h ▸ hcπ)
          have hcz : c ≠ z := fun h => hzU (h ▸ hc)
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hcz (hcb c hcπ),
            Equiv.swap_apply_of_ne_of_ne hca hcz]
      · refine ⟨Equiv.swap a (π a), Subgroup.subset_closure (Or.inr fun c hc => ?_),
          Equiv.swap_apply_right _ _, fun c _ hcπ => ?_⟩
        · exact Equiv.swap_apply_of_ne_of_ne (fun h => haS (h ▸ hc)) fun h => hbS (h ▸ hc)
        · exact Equiv.swap_apply_of_ne_of_ne (fun h => hπa (h ▸ hcπ)) (hcb c hcπ)
    obtain ⟨ρ, hρH, hρa, hρfix⟩ := hρ
    have hsub : ((U \ S).filter fun c => (ρ * π) c ≠ c) ⊆
        ((U \ S).filter fun c => π c ≠ c).erase a := by
      intro c hc
      obtain ⟨hcUS, hc'⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_erase.mpr ⟨fun h => hc' (h ▸ hρa),
        Finset.mem_filter.mpr ⟨hcUS, fun hcπ => hc' ?_⟩⟩
      rw [Equiv.Perm.mul_apply, hcπ, hρfix c (Finset.mem_sdiff.mp hcUS).1 hcπ]
    have hlt : ((U \ S).filter fun c => (ρ * π) c ≠ c).card < n :=
      (Finset.card_le_card hsub).trans_lt (hn ▸ Finset.card_erase_lt_of_mem ha)
    have hmem := ih _ hlt (ρ * π) rfl fun c hcU hcS => by
      rw [Equiv.Perm.mul_apply, hfix c hcU hcS, hρfix c hcU (hfix c hcU hcS)]
    rw [← inv_mul_cancel_left ρ π]
    exact H.mul_mem (H.inv_mem hρH) hmem

/-- **Equality atoms as a `DclSystem`.** Every infinite decidable type `Atom` forms a `DclSystem`
under `Equiv.Perm Atom` with trivial closure `dcl a = {a}` and `univBound = id`. -/
def ofPerm (Atom : Type*) [Infinite Atom] [DecidableEq Atom] :
    DclSystem (Equiv.Perm Atom) Atom where
  dcl a := {a}
  mem_dcl_self _ := Finset.mem_singleton_self _
  dcl_subset_of_mem h := by rw [Finset.mem_singleton.mp h]
  dcl_smul g u := by simp [Equiv.Perm.smul_def]
  smul_eq_of_mem_dcl hg hv := by rw [Finset.mem_singleton.mp hv]; exact hg
  support_inter {_ _} _ _ g hg := mem_closure_fixing_perm _ _ g hg
  exists_fresh {C _ _} _ _ _ := by
    obtain ⟨τ, hτC, hτdisj⟩ := exists_finPerm_fixing_disjoint C _ _ Finset.sdiff_disjoint
    exact ⟨τ.1, hτC, hτdisj⟩
  exists_fixing_eq_of_agree {B A} _ _ g₁ g₂ hagree := by
    let D : Finset Atom := (A.image (g₁ • ·)) \ B
    let f : Atom → Atom := fun x =>
      if hx : ∃ u ∈ A, g₁ • u = x then g₂ • hx.choose else x
    have hf_spec : ∀ u ∈ A, g₁ • u ∉ B → f (g₁ • u) = g₂ • u := by
      intro u hu _
      have hex : ∃ u' ∈ A, g₁ • u' = g₁ • u := ⟨u, hu, rfl⟩
      simp only [f, hex, ↓reduceDIte]
      exact congrArg (g₂ • ·) (g₁.injective hex.choose_spec.2)
    have hf_inj : Set.InjOn f (D : Set Atom) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      obtain ⟨hx₁I, hx₁B⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx₁)
      obtain ⟨hx₂I, hx₂B⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx₂)
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hx₁I
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hx₂I
      rw [hf_spec u₁ hu₁ hx₁B, hf_spec u₂ hu₂ hx₂B] at hEq
      exact congrArg (g₁ • ·) (g₂.injective hEq)
    have hf_notB : ∀ x ∈ D, f x ∉ B := by
      intro x hx
      obtain ⟨hxI, hxB⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxI
      rw [hf_spec u hu hxB]
      exact fun hmem => hxB ((hagree u hu).1.mpr hmem)
    obtain ⟨σ, hσB, hσD⟩ := exists_finPerm_fixing_of_injOn Finset.sdiff_disjoint hf_inj hf_notB
    refine ⟨σ.1, hσB, fun u hu => ?_⟩
    change σ • (g₁ • u) = g₂ • u
    by_cases hmem : g₁ • u ∈ B
    · rw [hσB _ hmem, (hagree u hu).2 hmem]
    · have hmemD : g₁ • u ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hu, hmem⟩
      rw [hσD _ hmemD, hf_spec u hu hmem]
  univBound := id
  exists_universal N := by
    obtain ⟨S₀, -, hS₀card⟩ := (Set.infinite_univ (α := Atom)).exists_subset_card_eq N
    refine ⟨S₀, fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu, hS₀card.le, fun S _ hScard => ?_⟩
    obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq (hScard.trans_eq hS₀card.symm)
    obtain ⟨e⟩ := (⟨Fintype.equivOfCardEq (by simp [hS₁card])⟩ : Nonempty (↥S ≃ ↥S₁))
    let f : Atom → Atom := fun a => if ha : a ∈ S then (e ⟨a, ha⟩).1 else a
    have hf_inj : Set.InjOn f (S : Set Atom) := by
      intro a₁ ha₁ a₂ ha₂ hEq
      have ha₁' : a₁ ∈ S := ha₁
      have ha₂' : a₂ ∈ S := ha₂
      simp only [f, ha₁', ha₂', ↓reduceDIte] at hEq
      exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
    obtain ⟨π, -, hπS⟩ := exists_finPerm_fixing_of_injOn (C := ∅) (A := S)
      (Finset.disjoint_empty_right S) hf_inj (fun _ _ => Finset.notMem_empty _)
    refine ⟨π.1, fun b hb => ?_⟩
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hb
    change π • a ∈ S₀
    rw [hπS a haS]
    simp only [f, haS, ↓reduceDIte]
    exact hS₁sub (e ⟨a, haS⟩).2

end EqualityAtoms

end DclSystem

end Cslib.Nominal
