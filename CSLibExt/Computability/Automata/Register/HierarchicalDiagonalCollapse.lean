/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.HierarchicalEqualityDeterminization
public import CSLibExt.Foundations.Nominal.Splits
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Diagonal equality-atom collapse and geometric tree subsupports for hierarchical equality atoms

This module formalizes two structural simplifications complementing the full wreath-product
imaginary-support development of `HierarchicalEqualityDeterminization`:

1. **Short diagonal-subgroup proof of qualitative multi-register determinization
   (`nra_and_coNra_imp_dra_hierEq_diagonal`):** for any uniform finite-depth equivalence hierarchy
   `hierEqStructure Atom d` over a single infinite sort `Atom`, the symmetric group
   `Equiv.Perm Atom` embeds diagonally into `RelAut (hierEqStructure Atom d)` by acting identically
   on all `d + 1` coordinates (`hierDiagHom`). Under this smaller group, every `r`-register
   configuration stores at most `(d + 1) * r` scalar atoms in `Atom`, so the equality-atom split
   theorem (`Cslib.Nominal.hasAtMostOrbits_splits` from `Splits.lean`) bounds the `Perm Atom`-orbits
   of Myhill–Nerode splits directly; pushing forward along `hierDiagHom` merges orbits to yield
   `OrbitFinite (RelAut (hierEqStructure Atom d))` without needing `dclSystem_hierEq` (though
   without full-group support bounds or distinct-cardinality sorts `Atom₁ × Atom₂`).
2. **Geometric derivation of `HasSubsupports` from prefix-tree `DclSystem`s
   (`DclSystem.hasSubsupports_of_chainLeaf`):** whenever real atoms `A` embed equivariantly into
   `Imag` via `ℓ : A → Imag` such that each leaf closure `sys.dcl (ℓ a)` is linearly ordered by
   `u ∈ sys.dcl v`, `HasSubsupports G A` (`|S'| ≤ |U|`) follows in a few lines directly from closed
   support intersection (`sys.support_inter`) by selecting one `S`-leaf above the top element of
   `sys.dcl (ℓ a) ∩ M` for each `a ∈ U` meeting
   `M = sys.closure (U.image ℓ) ∩ sys.closure (S.image ℓ)`.

## Main results

* `hierDiagHom`: diagonal group homomorphism `Equiv.Perm Atom →* RelAut (hierEqStructure Atom d)`.
* `nra_and_coNra_imp_dra_hierEq_diagonal`: short proof of `NRA ∩ co-NRA ⊆ DRA` over
  `hierEqStructure Atom d` via `hierDiagHom` and equality-atom splits.
* `Cslib.Nominal.DclSystem.hasSubsupports_of_chainLeaf`: geometric derivation of `HasSubsupports`
  from any `DclSystem` with chain-structured leaf closures, instantiated on `dclSystem_hierEq` in
  `hasSubsupports_hierEqStructure_of_dcl`.
-/

@[expose] public section

namespace Cslib.Nominal

open scoped Pointwise

/-- **Geometric exact subsupports from a chain-leaf `DclSystem`.** Suppose `sys : DclSystem G Imag`
is equipped with an equivariant leaf map `ℓ : A → Imag` that reflects point stabilization
(`g • ℓ a = ℓ a → g • a = a`) and whose leaf closures `sys.dcl (ℓ a)` are chains under
`u ∈ sys.dcl v` (`∀ y₁ ∈ sys.dcl (ℓ a), ∀ y₂ ∈ sys.dcl (ℓ a), y₁ ∈ sys.dcl y₂ ∨ y₂ ∈ sys.dcl y₁`).
Then `G` acting on `A` satisfies `Cslib.Automata.Register.HasSubsupports G A` (`|S'| ≤ |U|`). -/
theorem DclSystem.hasSubsupports_of_chainLeaf {G Imag A : Type*} [Group G] [MulAction G Imag]
    [DecidableEq Imag] [MulAction G A] (sys : DclSystem G Imag) (ℓ : A → Imag)
    (hℓ_smul : ∀ (g : G) (a : A), ℓ (g • a) = g • ℓ a)
    (hℓ_inj_fix : ∀ (g : G) (a : A), g • ℓ a = ℓ a → g • a = a)
    (hchain : ∀ (a : A) {y₁ y₂ : Imag},
      y₁ ∈ sys.dcl (ℓ a) → y₂ ∈ sys.dcl (ℓ a) → y₁ ∈ sys.dcl y₂ ∨ y₂ ∈ sys.dcl y₁) :
    Cslib.Automata.Register.HasSubsupports G A := by
  classical
  have hexists_top : ∀ (a : A) (C : Finset Imag), C.Nonempty → C ⊆ sys.dcl (ℓ a) →
      ∃ m ∈ C, ∀ y ∈ C, y ∈ sys.dcl m := by
    intro a C
    induction C using Finset.induction_on with
    | empty => intro hne; exact absurd rfl hne.ne_empty
    | @insert x F _ ih =>
      intro _ hsub
      by_cases hF : F.Nonempty
      · obtain ⟨m, hmF, hmtop⟩ := ih hF (Finset.Subset.trans (Finset.subset_insert x F) hsub)
        have hx : x ∈ sys.dcl (ℓ a) := hsub (Finset.mem_insert_self x F)
        have hm : m ∈ sys.dcl (ℓ a) := hsub (Finset.mem_insert_of_mem hmF)
        rcases hchain a hx hm with hxm | hmx
        · refine ⟨m, Finset.mem_insert_of_mem hmF, fun y hy => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hyF
          · exact hxm
          · exact hmtop y hyF
        · refine ⟨x, Finset.mem_insert_self x F, fun y hy => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hyF
          · exact sys.mem_dcl_self _
          · exact sys.dcl_subset_of_mem hmx (hmtop y hyF)
      · refine ⟨x, Finset.mem_insert_self x F, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyF
        · exact sys.mem_dcl_self _
        · exact absurd ⟨y, hyF⟩ hF
  intro U S
  let U_im : Finset Imag := sys.closure (U.image ℓ)
  let S_im : Finset Imag := sys.closure (S.image ℓ)
  let M : Finset Imag := U_im ∩ S_im
  let U_hit : Finset A := U.filter fun a => (sys.dcl (ℓ a) ∩ M).Nonempty
  have hpick : ∀ a ∈ U_hit, ∃ s ∈ S, sys.dcl (ℓ a) ∩ M ⊆ sys.dcl (ℓ s) := by
    intro a ha
    have hne : (sys.dcl (ℓ a) ∩ M).Nonempty := (Finset.mem_filter.mp ha).2
    obtain ⟨m, hm, hmtop⟩ := hexists_top a (sys.dcl (ℓ a) ∩ M) hne Finset.inter_subset_left
    have hmS : m ∈ S_im := (Finset.mem_inter.mp (Finset.mem_inter.mp hm).2).2
    obtain ⟨w, hw, hm_dcl⟩ := Finset.mem_biUnion.mp hmS
    obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨s, hsS, fun y hy => sys.dcl_subset_of_mem hm_dcl (hmtop y hy)⟩
  choose pickS hpickS_mem hpickS_cov using hpick
  let S' : Finset A := U_hit.attach.image fun a => pickS a.1 a.2
  refine ⟨S', ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
    exact hpickS_mem a.1 a.2
  · calc S'.card ≤ U_hit.attach.card := Finset.card_image_le
      _ = U_hit.card := Finset.card_attach
      _ ≤ U.card := Finset.card_filter_le _ _
  · intro π hπ
    have hfixM : ∀ u ∈ U_im, u ∈ S_im → π • u = u := by
      intro u huU huS
      obtain ⟨w, hw, hu_dcl⟩ := Finset.mem_biUnion.mp huU
      obtain ⟨a, haU, rfl⟩ := Finset.mem_image.mp hw
      have huM : u ∈ sys.dcl (ℓ a) ∩ M :=
        Finset.mem_inter.mpr ⟨hu_dcl, Finset.mem_inter.mpr ⟨huU, huS⟩⟩
      have ha_hit : a ∈ U_hit := Finset.mem_filter.mpr ⟨haU, ⟨u, huM⟩⟩
      let s := pickS a ha_hit
      have hsS' : s ∈ S' :=
        Finset.mem_image.mpr ⟨⟨a, ha_hit⟩, Finset.mem_attach _ _, rfl⟩
      have hπs : π • ℓ s = ℓ s := by rw [← hℓ_smul, hπ s hsS']
      exact sys.smul_eq_of_mem_dcl hπs (hpickS_cov a ha_hit huM)
    have hcl := sys.support_inter (sys.isClosed_closure _) (sys.isClosed_closure _) π hfixM
    let H := Subgroup.closure ({σ : G | ∀ a ∈ U, σ • a = a} ∪ {σ | ∀ a ∈ S, σ • a = a})
    refine (Subgroup.closure_le H).mpr ?_ hcl
    have hlift : ∀ (V : Finset A) (σ : G),
        (∀ u ∈ sys.closure (V.image ℓ), σ • u = u) → ∀ a ∈ V, σ • a = a := by
      intro V σ hσ a ha
      refine hℓ_inj_fix σ a (hσ (ℓ a) (Finset.mem_biUnion.mpr
        ⟨ℓ a, Finset.mem_image_of_mem ℓ ha, sys.mem_dcl_self (ℓ a)⟩))
    rintro σ (hσU | hσS)
    · exact Subgroup.subset_closure (Or.inl (hlift U σ hσU))
    · exact Subgroup.subset_closure (Or.inr (hlift S σ hσS))

end Cslib.Nominal

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Chain property of `dclSystem_hierEq` leaves -/

private theorem hierLeaf_dcl_chain {Atom : Type*} [Infinite Atom] [DecidableEq Atom] :
    ∀ {d : ℕ} (p : HierAtom Atom d) {y₁ y₂ : HierImag Atom d},
      y₁ ∈ (dclSystem_hierEq Atom d).dcl (hierLeaf p) →
      y₂ ∈ (dclSystem_hierEq Atom d).dcl (hierLeaf p) →
      y₁ ∈ (dclSystem_hierEq Atom d).dcl y₂ ∨ y₂ ∈ (dclSystem_hierEq Atom d).dcl y₁
  | 0, _, _, _, h₁, h₂ => by
    dsimp only [dclSystem_hierEq, hierLeaf] at h₁ h₂ ⊢
    rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂]
    exact Or.inl (Finset.mem_singleton_self _)
  | d + 1, (a, x), y₁, y₂, h₁, h₂ => by
    change y₁ ∈ insert (HierImag.inl a)
      (((dclSystem_hierEq Atom d).dcl (hierLeaf x)).image (HierImag.inr a)) at h₁
    change y₂ ∈ insert (HierImag.inl a)
      (((dclSystem_hierEq Atom d).dcl (hierLeaf x)).image (HierImag.inr a)) at h₂
    rcases Finset.mem_insert.mp h₁ with rfl | h₁'
    · left
      cases y₂ with
      | inl c =>
        rcases Finset.mem_insert.mp h₂ with hEq | h₂'
        · rw [hEq]; exact Finset.mem_singleton_self _
        · obtain ⟨_, -, hbad⟩ := Finset.mem_image.mp h₂'; cases hbad
      | inr c u =>
        rcases Finset.mem_insert.mp h₂ with hbad | h₂'
        · cases hbad
        · obtain ⟨_, -, hEq⟩ := Finset.mem_image.mp h₂'
          rw [← (HierImag.inr.inj hEq).1]
          exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · right
        obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp h₁'
        exact Finset.mem_insert_self _ _
      · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h₁'
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp h₂'
        rcases hierLeaf_dcl_chain x hu₁ hu₂ with h12 | h21
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h12))
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h21))

/-- Geometric proof of `HasSubsupports` for `hierEqStructure Atom d` via
`DclSystem.hasSubsupports_of_chainLeaf`. -/
theorem hasSubsupports_hierEqStructure_of_dcl (Atom : Type*) [Infinite Atom]
    (d : ℕ) : HasSubsupports (RelAut (hierEqStructure Atom d)) (HierAtom Atom d) := by
  classical
  exact (dclSystem_hierEq Atom d).hasSubsupports_of_chainLeaf hierLeaf hierLeaf_smul
    (fun g a h => hierLeaf_injective ((hierLeaf_smul g a).trans h))
    (fun a _ _ h₁ h₂ => hierLeaf_dcl_chain a h₁ h₂)

/-! ### Diagonal `Equiv.Perm Atom` embedding and short qualitative determinization proof -/

/-- Diagonal group homomorphism `Equiv.Perm Atom →* RelAut (hierEqStructure Atom d)` applying the
same permutation `σ` to every coordinate of `HierAtom Atom d`. -/
def hierDiagHom (Atom : Type*) : ∀ d : ℕ, Equiv.Perm Atom →* RelAut (hierEqStructure Atom d)
  | 0 => (hierAutZeroEquiv Atom).symm.toMonoidHom
  | d + 1 =>
    MonoidHom.mk' (fun σ => ofHierWreath σ fun _ => hierDiagHom Atom d σ) fun σ₁ σ₂ => by
      rw [← ofHierWreath_mul]
      congr 1; funext _
      exact (hierDiagHom Atom d).map_mul σ₁ σ₂

/-- Scalar coordinates occurring in a hierarchical atom `p : HierAtom Atom d`. -/
def hierCoords {Atom : Type*} [DecidableEq Atom] : ∀ {d : ℕ}, HierAtom Atom d → Finset Atom
  | 0, a => {a}
  | _ + 1, (a, x) => insert a (hierCoords x)

theorem card_hierCoords_le {Atom : Type*} [DecidableEq Atom] :
    ∀ {d : ℕ} (p : HierAtom Atom d), (hierCoords p).card ≤ d + 1
  | 0, _ => by simp [hierCoords]
  | _ + 1, (a, x) =>
    (Finset.card_insert_le a _).trans (Nat.add_le_add_right (card_hierCoords_le x) 1)

theorem hierDiagHom_eq_self_of_fix_coords {Atom : Type*} [DecidableEq Atom] :
    ∀ {d : ℕ} {σ : Equiv.Perm Atom} {p : HierAtom Atom d},
      (∀ a ∈ hierCoords p, σ a = a) → hierDiagHom Atom d σ • p = p
  | 0, _, a, h => h a (Finset.mem_singleton_self a)
  | _ + 1, _, (a, _), h =>
    Prod.ext (h a (Finset.mem_insert_self a _))
      (hierDiagHom_eq_self_of_fix_coords fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem hierCoords_diag_smul {Atom : Type*} [DecidableEq Atom] :
    ∀ {d : ℕ} (σ : Equiv.Perm Atom) (p : HierAtom Atom d),
      hierCoords (hierDiagHom Atom d σ • p) = (hierCoords p).image σ
  | 0, σ, a => by simp [hierCoords, hierDiagHom, hierAutZeroEquiv]
  | d + 1, σ, (a, x) => by
    change insert (σ a) (hierCoords (hierDiagHom Atom d σ • x)) =
      (insert a (hierCoords x)).image σ
    rw [Finset.image_insert, hierCoords_diag_smul]

private theorem finite_hierCoords_subset {Atom : Type*} [DecidableEq Atom] (E : Finset Atom) :
    ∀ d : ℕ, { p : HierAtom Atom d | (hierCoords p : Set Atom) ⊆ E }.Finite
  | 0 => E.finite_toSet.subset fun a ha => ha (Finset.mem_singleton_self a)
  | d + 1 => (E.finite_toSet.prod (finite_hierCoords_subset E d)).subset fun ⟨a, _⟩ hax =>
      ⟨hax (Finset.mem_insert_self a _), fun _ hc => hax (Finset.mem_insert_of_mem hc)⟩

/-- Pushing `HasAtMostOrbits` forward along any group homomorphism `φ : H →* G` preserves the orbit
bound when `H` acts via `φ`. -/
theorem hasAtMostOrbits_of_monoidHom {H G X : Type*} [Group H] [Group G] [MulAction G X]
    (φ : H →* G) {K : Set X} {m : ℕ} :
    letI : MulAction H X := MulAction.compHom X φ
    HasAtMostOrbits H K m → HasAtMostOrbits G K m := by
  let _ : MulAction H X := MulAction.compHom X φ
  rintro ⟨reps, hcard, hsub, hcov⟩
  refine ⟨reps, hcard, hsub, fun x hx => ?_⟩
  obtain ⟨r, hr, h, rfl⟩ := hcov x hx
  exact ⟨r, hr, φ h, rfl⟩

/-- **Short diagonal-subgroup proof of `NRA ∩ co-NRA = DRA` over `hierEqStructure Atom d`.**
Restricting `RelAut (hierEqStructure Atom d)` to the diagonal subgroup `Equiv.Perm Atom` via
`hierDiagHom` reduces residual split orbit-finiteness directly to the equality-atom split theorem
`Cslib.Nominal.hasAtMostOrbits_splits`, after which `hasAtMostOrbits_of_monoidHom` and
`draRecognizable_iff_orbitFinite_nerodeClass_hierEq` synthesize the deterministic register
automaton. -/
theorem nra_and_coNra_imp_dra_hierEq_diagonal
    {Atom S : Type*} [Infinite Atom] [Finite S] {d : ℕ}
    {L : Language (S × HierAtom Atom d)}
    (hL : IsNRARecognizable (hierEqStructure Atom d) L)
    (hLc : IsNRARecognizable (hierEqStructure Atom d) Lᶜ) :
    IsDRARecognizable (hierEqStructure Atom d) L ∧
      IsDRARecognizable (hierEqStructure Atom d) Lᶜ := by
  classical
  obtain ⟨r₁, _, Q₁, _, A, hAL⟩ := hL
  obtain ⟨r₂, _, Q₂, _, B, hBL⟩ := hLc
  let M := hierEqStructure Atom d
  let G := RelAut M
  let φ : Equiv.Perm Atom →* G := hierDiagHom Atom d
  let X := DataWord S (HierAtom Atom d)
  let _ : MulAction (Equiv.Perm Atom) X := MulAction.compHom X φ
  have hX_sup : ∀ w : X, MulAction.Supports (Equiv.Perm Atom)
      (((wordAtoms w.toList).biUnion hierCoords : Finset Atom) : Set Atom) w := by
    intro w σ hσ
    change φ σ • w = w
    refine DataWord.ext (actWord_eq_self_of_fix_wordAtoms fun p hp => ?_)
    exact hierDiagHom_eq_self_of_fix_coords fun a ha =>
      hσ (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, hp, ha⟩))
  let _ : PermNominalSet Atom X := ⟨fun w => ⟨_, hX_sup w⟩⟩
  let cfgFS {Q : Type} {r : ℕ} (Aut : RegisterAutomaton M S Q r)
      (c : Config Q (HierAtom Atom d) r) : FSSet Atom X :=
    { carrier := DataWord.ofLang (Aut.configLang c)
      finiteSupport := ⟨c.atoms.biUnion hierCoords, fun σ hσ => by
        change φ σ • DataWord.ofLang (Aut.configLang c) = DataWord.ofLang (Aut.configLang c)
        refine configLang_supported_relAut Aut c (φ σ) fun {p} hp => ?_
        exact hierDiagHom_eq_self_of_fix_coords fun a ha =>
          hσ (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, Finset.mem_coe.mp hp, ha⟩))⟩ }
  have hcfgFS_smul : ∀ {Q : Type} {r : ℕ} (Aut : RegisterAutomaton M S Q r)
      (σ : Equiv.Perm Atom) (c : Config Q (HierAtom Atom d) r),
      cfgFS Aut (φ σ • c) = σ • cfgFS Aut c := by
    intro Q r Aut σ c
    ext w
    change w ∈ DataWord.ofLang (Aut.configLang (φ σ • c)) ↔
      w ∈ φ σ • DataWord.ofLang (Aut.configLang c)
    rw [Aut.configLang_smul (φ σ) c, DataWord.smul_ofLang]
  have hcfg_orbH : ∀ (Q : Type) [Finite Q] (r : ℕ),
      letI : MulAction (Equiv.Perm Atom) (Config Q (HierAtom Atom d) r) := MulAction.compHom _ φ
      ∃ m : ℕ, HasAtMostOrbits (Equiv.Perm Atom)
        (Set.univ : Set (Config Q (HierAtom Atom d) r)) m := by
    intro Q _ r
    let _ : MulAction (Equiv.Perm Atom) (Config Q (HierAtom Atom d) r) := MulAction.compHom _ φ
    let N := (d + 1) * r
    obtain ⟨E, -, -, hEuniv⟩ := (DclSystem.ofPerm Atom).exists_universal N
    have hSubFin := finite_hierCoords_subset E d
    let Eset : Finset (HierAtom Atom d) := hSubFin.toFinset
    let _ : Fintype Q := Fintype.ofFinite Q
    let palette : Finset (Config Q (HierAtom Atom d) r) :=
      (Finset.univ ×ˢ (Fintype.piFinset fun _ : Fin r => insert none (Eset.image some))).image
        fun qf => ⟨qf.1, qf.2⟩
    refine ⟨palette.card, palette, le_rfl, fun _ _ => Set.mem_univ _, fun c _ => ?_⟩
    let S₀ : Finset Atom := c.atoms.biUnion hierCoords
    have hScard : S₀.card ≤ N := by
      have h1 : (∑ _p ∈ c.atoms, (d + 1)) = c.atoms.card * (d + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
      calc S₀.card ≤ ∑ p ∈ c.atoms, (hierCoords p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ c.atoms, (d + 1) := Finset.sum_le_sum fun p _ => card_hierCoords_le p
        _ = c.atoms.card * (d + 1) := h1
        _ ≤ r * (d + 1) := Nat.mul_le_mul_right _ c.card_atoms_le
        _ = N := Nat.mul_comm _ _
    obtain ⟨σ, hσsub⟩ := hEuniv S₀ (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu) hScard
    have hc'_mem : φ σ • c ∈ palette := by
      refine Finset.mem_image.mpr ⟨((φ σ • c).state, (φ σ • c).regs),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i => ?_⟩, rfl⟩
      change (c.regs i).map (φ σ • ·) ∈ insert none (Eset.image some)
      cases hci : c.regs i with
      | none => exact Finset.mem_insert_self _ _
      | some p =>
        refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hSubFin.mem_toFinset.mpr ?_))
        intro a ha
        rw [hierCoords_diag_smul] at ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        have hp_at : p ∈ c.atoms :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hci]⟩
        have hbS : b ∈ S₀ := Finset.mem_biUnion.mpr ⟨p, hp_at, hb⟩
        exact hσsub (Finset.mem_image_of_mem _ hbS)
    exact ⟨φ σ • c, hc'_mem, σ⁻¹, by
      change φ σ⁻¹ • (φ σ • c) = c
      rw [map_inv, inv_smul_smul]⟩
  obtain ⟨m₁, hOrbA0⟩ := hcfg_orbH Q₁ r₁
  obtain ⟨m₂, hOrbB0⟩ := hcfg_orbH Q₂ r₂
  let ℱA : Set (FSSet Atom X) := Set.range (cfgFS A)
  let ℱB : Set (FSSet Atom X) := Set.range (cfgFS B)
  let ℱ : Set (FSSet Atom X) := ℱA ∪ ℱB
  have hℱinv : ∀ σ : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → σ • F ∈ ℱ := by
    rintro σ _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact Or.inl ⟨φ σ • c, hcfgFS_smul A σ c⟩
    · exact Or.inr ⟨φ σ • c, hcfgFS_smul B σ c⟩
  have hOrbA : HasAtMostOrbits (Equiv.Perm Atom) ℱA m₁ := by
    let _ : MulAction (Equiv.Perm Atom) (Config Q₁ (HierAtom Atom d) r₁) := MulAction.compHom _ φ
    have := hOrbA0.image (fun σ c => hcfgFS_smul A σ c)
    simpa [ℱA, Set.image_univ] using this
  have hOrbB : HasAtMostOrbits (Equiv.Perm Atom) ℱB m₂ := by
    let _ : MulAction (Equiv.Perm Atom) (Config Q₂ (HierAtom Atom d) r₂) := MulAction.compHom _ φ
    have := hOrbB0.image (fun σ c => hcfgFS_smul B σ c)
    simpa [ℱB, Set.image_univ] using this
  have hℱorb : HasAtMostOrbits (Equiv.Perm Atom) ℱ (m₁ + m₂) := hOrbA.union hOrbB
  let sDim := (d + 1) * max r₁ r₂
  have hℱdim : ∀ F ∈ ℱ, (permSupp (Atom := Atom) F).card ≤ sDim := by
    have hdim_cfg : ∀ {Q : Type} {r : ℕ} (Aut : RegisterAutomaton M S Q r)
        (c : Config Q (HierAtom Atom d) r),
        r ≤ max r₁ r₂ → (permSupp (Atom := Atom) (cfgFS Aut c)).card ≤ sDim := by
      intro Q r Aut c hr
      let S₀ : Finset Atom := c.atoms.biUnion hierCoords
      have hsup : MulAction.Supports (Equiv.Perm Atom) (S₀ : Set Atom) (cfgFS Aut c) :=
        fun σ hσ => FSSet.ext (by
          change φ σ • DataWord.ofLang (Aut.configLang c) = DataWord.ofLang (Aut.configLang c)
          refine configLang_supported_relAut Aut c (φ σ) fun {p} hp => ?_
          exact hierDiagHom_eq_self_of_fix_coords fun a ha =>
            hσ (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, Finset.mem_coe.mp hp, ha⟩)))
      have hsub : permSupp (Atom := Atom) (cfgFS Aut c) ⊆ S₀ := permSupp_subset hsup
      have h1 : (∑ _p ∈ c.atoms, (d + 1)) = c.atoms.card * (d + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
      calc (permSupp (Atom := Atom) (cfgFS Aut c)).card
          ≤ S₀.card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ c.atoms, (hierCoords p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ c.atoms, (d + 1) := Finset.sum_le_sum fun p _ => card_hierCoords_le p
        _ = c.atoms.card * (d + 1) := h1
        _ ≤ r * (d + 1) := Nat.mul_le_mul_right _ c.card_atoms_le
        _ ≤ max r₁ r₂ * (d + 1) := Nat.mul_le_mul_right _ hr
        _ = sDim := Nat.mul_comm _ _
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact hdim_cfg A c (Nat.le_max_left _ _)
    · exact hdim_cfg B c (Nat.le_max_right _ _)
  have hSplitsG : HasAtMostOrbits G
      {p : Set X × Set X | IsSplit (FSSet.carrier '' ℱ) p.1 p.2}
      (splitOrbitBound (m₁ + m₂) sDim) :=
    hasAtMostOrbits_of_monoidHom φ (Cslib.Nominal.hasAtMostOrbits_splits hℱinv hℱorb hℱdim)
  have hL_eqv : IsEquivariantLang G L := hAL ▸ A.language_equivariant
  have hLc_eqv : IsEquivariantLang G Lᶜ := hBL ▸ B.language_equivariant
  have hwordSplit : ∀ v : List (S × HierAtom Atom d),
      IsSplit (FSSet.carrier '' ℱ)
        (DataWord.ofLang (L.leftQuotient v)) (DataWord.ofLang (Lᶜ.leftQuotient v)) := by
    intro v
    have hdisj : Disjoint (DataWord.ofLang (L.leftQuotient v))
        (DataWord.ofLang (Lᶜ.leftQuotient v)) :=
      Set.disjoint_left.mpr fun _ hw₁ hw₂ => hw₂ hw₁
    have hcov : DataWord.ofLang (L.leftQuotient v) ∪ DataWord.ofLang (Lᶜ.leftQuotient v) =
        Set.univ := by
      ext w
      simp only [Set.mem_union, DataWord.mem_ofLang, Language.mem_leftQuotient,
        Set.mem_univ, iff_true]
      exact em _
    have hAfin := A.reachable_finite v
    have hBfin := B.reachable_finite v
    refine ⟨hcov, hdisj, ?_, ?_⟩
    · refine ⟨hAfin.toFinset.image fun c => DataWord.ofLang (A.configLang c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨cfgFS A c, Or.inl ⟨c, rfl⟩, rfl⟩
      · ext w
        rw [← hAL, DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (A.leftQuotient_language v)
        change (w.toList ∈ A.language.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ A.reachable v,
            (A.configLang c : Set (List (S × HierAtom Atom d)))) at hq
        rw [hq]
        exact ⟨fun hw => by
            obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
            exact Set.mem_iUnion₂.mpr ⟨c, hAfin.mem_toFinset.mp hc, hwK⟩,
          fun hw => by
            obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
            exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (A.configLang c),
              Finset.mem_image_of_mem _ (hAfin.mem_toFinset.mpr hc), hwc⟩⟩
    · refine ⟨hBfin.toFinset.image fun c => DataWord.ofLang (B.configLang c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨cfgFS B c, Or.inr ⟨c, rfl⟩, rfl⟩
      · ext w
        rw [← hBL, DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (B.leftQuotient_language v)
        change (w.toList ∈ B.language.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ B.reachable v,
            (B.configLang c : Set (List (S × HierAtom Atom d)))) at hq
        rw [hq]
        exact ⟨fun hw => by
            obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
            exact Set.mem_iUnion₂.mpr ⟨c, hBfin.mem_toFinset.mp hc, hwK⟩,
          fun hw => by
            obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
            exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (B.configLang c),
              Finset.mem_image_of_mem _ (hBfin.mem_toFinset.mpr hc), hwc⟩⟩
  let toSplit : DataNerodeClass L hL_eqv → Set X × Set X := fun q =>
    Quotient.lift (s := nerodeSetoid L)
      (fun v => (DataWord.ofLang (L.leftQuotient v), DataWord.ofLang (Lᶜ.leftQuotient v)))
      (fun u v huv => by
        have h1 : L.leftQuotient u = L.leftQuotient v := huv
        have h2 : Lᶜ.leftQuotient u = Lᶜ.leftQuotient v := by
          ext z; exact not_congr ((nerodeRel_iff.mp huv) z)
        rw [h1, h2]) q.toNerode
  have htoSplit_eqv : ∀ (g : G) (q : DataNerodeClass L hL_eqv),
      toSplit (g • q) = g • toSplit q := by
    intro g ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v =>
      have hleft : ∀ (K : Language (S × HierAtom Atom d)),
          IsEquivariantLang G K →
          DataWord.ofLang (K.leftQuotient (actWord g v)) =
            g • DataWord.ofLang (K.leftQuotient v) := by
        intro K hK
        ext w
        rw [Set.mem_smul_set_iff_inv_smul_mem, DataWord.mem_ofLang, DataWord.mem_ofLang,
          Language.mem_leftQuotient, Language.mem_leftQuotient]
        have h := isEquivariantLang_iff.mp hK g⁻¹ (actWord g v ++ w.toList)
        simpa [actWord_append, actWord_inv_cancel] using h.symm
      exact Prod.ext (hleft L hL_eqv) (hleft Lᶜ hLc_eqv)
  have htoSplit_inj : Set.InjOn toSplit (Set.univ : Set (DataNerodeClass L hL_eqv)) := by
    rintro ⟨q₁⟩ _ ⟨q₂⟩ _ hEq
    induction q₁ using Quotient.inductionOn with
    | _ v₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ v₂ =>
        exact DataNerodeClass.ext (Quotient.sound
          (DataWord.ofLang_injective (congrArg Prod.fst hEq)))
  have htoSplit_mem : ∀ q : DataNerodeClass L hL_eqv,
      toSplit q ∈ {p : Set X × Set X | IsSplit (FSSet.carrier '' ℱ) p.1 p.2} := by
    rintro ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v => exact hwordSplit v
  have hNerodeOrb := hSplitsG.of_injOn htoSplit_eqv (fun q _ => htoSplit_mem q)
    htoSplit_inj (fun _ _ _ => Set.mem_univ _)
  have hOF : OrbitFinite G (HierAtom Atom d) (Set.univ : Set (DataNerodeClass L hL_eqv)) :=
    (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mpr ⟨_, hNerodeOrb⟩
  have hDRA : IsDRARecognizable M L :=
    (draRecognizable_iff_orbitFinite_nerodeClass_hierEq hL_eqv).mpr hOF
  exact ⟨hDRA, hDRA.compl⟩

/-! ### Failure of bounded real subsupports in infinite-dimensional vector spaces -/

/-- Relational signature `{0, +}` of an `𝔽₂`-vector space (unary zero predicate and ternary
addition relation `x + y = z`). -/
inductive VecF2Sig : ℕ → Type
  | zero : VecF2Sig 1
  | add : VecF2Sig 3

/-- The infinite-dimensional `𝔽₂`-vector space `(ℕ →₀ ZMod 2, +, 0)` as a `RelStructure`. -/
def vecF2Structure : RelStructure VecF2Sig (ℕ →₀ ZMod 2) where
  interp
    | .zero, v => v 0 = 0
    | .add, v => v 0 + v 1 = v 2

private theorem relAut_vecF2_zero (g : RelAut vecF2Structure) :
    g • (0 : ℕ →₀ ZMod 2) = 0 :=
  (g.map_rel_iff .zero fun _ => 0).mpr rfl

private theorem relAut_vecF2_add (g : RelAut vecF2Structure) (u v : ℕ →₀ ZMod 2) :
    g • (u + v) = g • u + g • v := by
  let tup : Fin 3 → (ℕ →₀ ZMod 2) := ![u, v, u + v]
  have h : vecF2Structure.interp .add tup := rfl
  exact ((g.map_rel_iff .add tup).mpr h).symm

private theorem relAut_vecF2_sum (g : RelAut vecF2Structure) (I : Finset ℕ)
    (f : ℕ → (ℕ →₀ ZMod 2)) :
    g • (∑ i ∈ I, f i) = ∑ i ∈ I, g • f i := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using relAut_vecF2_zero g
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, relAut_vecF2_add, ih]

/-- **Infinite-dimensional vector spaces over `𝔽₂` lack bounded real subsupports.** For
`V = ℕ →₀ ZMod 2` with relational structure `(V, +, 0)`, no bound `β : ℕ → ℕ` satisfies
`HasBoundedSubsupports (RelAut vecF2Structure) V`: at `n = β(1) + 1`, `x = ∑ i < n, eᵢ` is
supported both by `{x}` (`|{x}| = 1`) and by `S = {e₀, …, e_{n-1}}`, yet any `S' ⊂ S` omits some
`eⱼ`, and the transvection `v ↦ v + (if v j = 0 then 0 else eₙ)` fixes `S'` pointwise while moving
`x` to `x + eₙ ≠ x`. -/
theorem not_hasBoundedSubsupports_vecF2Structure :
    ¬ HasBoundedSubsupports (RelAut vecF2Structure) (ℕ →₀ ZMod 2) := by
  classical
  let V := ℕ →₀ ZMod 2
  let G := RelAut vecF2Structure
  have hchar2 : ∀ c : ZMod 2, c + c = 0 := by decide
  rintro ⟨β, hβ⟩
  let n := β 1 + 1
  let e : ℕ → V := fun i => Finsupp.single i 1
  have he_inj : Function.Injective e := fun i j hij => by
    by_contra hne
    have h1 : e i i = (1 : ZMod 2) := Finsupp.single_eq_same
    have h0 : e j i = (0 : ZMod 2) := Finsupp.single_eq_of_ne hne
    rw [hij, h0] at h1
    exact zero_ne_one h1
  let S : Finset V := (Finset.range n).image e
  let x : V := ∑ i ∈ Finset.range n, e i
  let U : Finset V := {x}
  obtain ⟨S', hS'sub, hS'card, hS'fix⟩ := hβ U S
  have hUcard : U.card = 1 := Finset.card_singleton x
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ he_inj, Finset.card_range]
  have hlt : S'.card < S.card := by rw [hUcard] at hS'card; omega
  obtain ⟨v₀, hv₀S, hv₀not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hv₀S
  have hnej : j ≠ n := Nat.ne_of_lt (Finset.mem_range.mp hj_mem)
  let zsm : ZMod 2 → V → V := fun c w => if c = 0 then 0 else w
  have hzsm_add : ∀ (c₁ c₂ : ZMod 2) (w : V), zsm (c₁ + c₂) w = zsm c₁ w + zsm c₂ w := by
    intro c₁ c₂ w
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c₁ with rfl | rfl <;>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c₂ with rfl | rfl
    · simp [zsm]
    · simp [zsm]
    · simp [zsm]
    · change zsm ((1 : ZMod 2) + 1) w = w + w
      rw [hchar2 1]
      ext k
      change (0 : V) k = (w + w) k
      rw [Finsupp.zero_apply, Finsupp.add_apply, hchar2 (w k)]
  let tfun : V → V := fun v => v + zsm (v j) (e n)
  have htfun_add : ∀ v w : V, tfun (v + w) = tfun v + tfun w := by
    intro v w
    dsimp [tfun]
    rw [Finsupp.add_apply, hzsm_add]
    abel
  have hzero_at : ∀ k : ℕ, (0 : V) k = 0 := fun _ => rfl
  have htfun_zero : tfun 0 = 0 := by simp [tfun, zsm, hzero_at]
  have htfun_inv : ∀ v : V, tfun (tfun v) = v := by
    intro v
    dsimp [tfun]
    have hen_j : (e n) j = 0 := Finsupp.single_eq_of_ne hnej
    have hz_j : (zsm (v j) (e n)) j = 0 := by
      by_cases h : v j = 0 <;> simp [zsm, h, hen_j, hzero_at]
    have hvj : (v + zsm (v j) (e n)) j = v j := by rw [Finsupp.add_apply, hz_j, add_zero]
    rw [hvj, add_assoc, ← hzsm_add, hchar2 (v j)]
    simp [zsm]
  let T : G :=
    { toEquiv := ⟨tfun, tfun, htfun_inv, htfun_inv⟩
      map_rel_iff' := fun {k} R tup => by
        cases R with
        | zero =>
          change tfun (tup 0) = 0 ↔ tup 0 = 0
          exact ⟨fun h => by rw [← htfun_inv (tup 0), h, htfun_zero],
                 fun h => by rw [h, htfun_zero]⟩
        | add =>
          change tfun (tup 0) + tfun (tup 1) = tfun (tup 2) ↔ tup 0 + tup 1 = tup 2
          rw [← htfun_add]
          exact (Equiv.mk tfun tfun htfun_inv htfun_inv).injective.eq_iff }
  have hT_fix_S' : ∀ v ∈ S', T • v = v := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hS'sub hv)
    have hij : i ≠ j := fun h => hv₀not (h ▸ hv)
    change e i + zsm ((e i) j) (e n) = e i
    rw [show (e i) j = 0 from Finsupp.single_eq_of_ne hij.symm]
    simp [zsm]
  have hT_mem := hS'fix T hT_fix_S'
  have hstab_x : ∀ g ∈ Subgroup.closure
      ({σ : G | ∀ a ∈ U, σ • a = a} ∪ {σ : G | ∀ a ∈ S, σ • a = a}), g • x = x := by
    intro g hg
    refine Subgroup.closure_induction ?_ (one_smul G x)
      (fun g₁ g₂ _ _ h₁ h₂ => by rw [mul_smul, h₂, h₁])
      (fun g₁ _ h₁ => inv_smul_eq_iff.mpr h₁.symm) hg
    rintro σ (hσU | hσS)
    · exact hσU x (Finset.mem_singleton_self x)
    · rw [relAut_vecF2_sum]
      exact Finset.sum_congr rfl fun i hi => hσS (e i) (Finset.mem_image_of_mem e hi)
  have hTx_eq : T • x = x := hstab_x T hT_mem
  have hsum_eval : ∀ (m k : ℕ), (∑ i ∈ Finset.range m, e i) k = ∑ i ∈ Finset.range m, (e i) k := by
    intro m k
    induction m with
    | zero => simp [hzero_at]
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Finsupp.add_apply, ih]
  have hxj : x j = 1 := by
    rw [show x = ∑ i ∈ Finset.range n, e i from rfl, hsum_eval, Finset.sum_eq_single j]
    · exact Finsupp.single_eq_same
    · intro i _ hij
      exact Finsupp.single_eq_of_ne hij.symm
    · intro hbad; exact absurd hj_mem hbad
  have hxn : x n = 0 := by
    rw [show x = ∑ i ∈ Finset.range n, e i from rfl, hsum_eval]
    refine Finset.sum_eq_zero fun i hi => ?_
    exact Finsupp.single_eq_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hi)).symm
  have hTxn : (T • x) n = 1 := by
    change (x + zsm (x j) (e n)) n = 1
    rw [Finsupp.add_apply, hxn, hxj, zero_add]
    change (e n) n = 1
    exact Finsupp.single_eq_same
  rw [hTx_eq, hxn] at hTxn
  exact zero_ne_one hTxn

end Cslib.Automata.Register
