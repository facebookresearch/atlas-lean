/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.DclSupport
public import CSLibExt.Foundations.Nominal.Splits

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Splits and partition bounds over imaginary support systems

This module proves a split-support lemma and split support and orbit bounds, building on Klin,
Lasota and Toruńczyk (FoSSaCS 2021), over any deductively closed imaginary support system
`DclSystem G Imag` (`DclSupport`):

* `dclSplitOrbitBound`: an explicit bound in terms of the
  system's universal-container function `univBound`, specializing definitionally to
  `splitOrbitBound` when `univBound = id` (`DclSystem.ofPerm`).
* `DclSystem.exists_support_of_isSplitOn`: bounded common supports for splits over `DclSystem`.
* `DclSystem.splits_support_card_le`, `DclSystem.hasAtMostOrbits_splits`,
  `DclSystem.orbitFinite_splits`: support and orbit bounds for splits over `DclSystem`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021.
-/

@[expose] public section

namespace Cslib.Nominal

open scoped Pointwise

/-- Numerical orbit bound for splits of a group-invariant family with at most $l$ orbits and least
closed supports of size at most $d$, evaluated using the support system’s container bound. -/
def dclSplitOrbitBound (univBound : ℕ → ℕ) (l d : ℕ) : ℕ :=
  2 ^ (l * (univBound (splitSupportBound (2 * d) l d) + 1) ^ d)

namespace DclSystem

section Splits

variable {G Imag X : Type*} [Group G] [MulAction G Imag] [DecidableEq Imag]
  [MulAction G X] [DclNominalSet G Imag X]

omit [MulAction G Imag] [DecidableEq Imag] [DclNominalSet G Imag X] in
private theorem smul_set_biUnion_dcl {ι : Type*} (g : G) (s : Finset ι) (f : ι → Set X) :
    g • (⋃ i ∈ s, f i) = ⋃ i ∈ s, g • f i := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [Set.mem_iUnion, exists_prop, Set.mem_smul_set_iff_inv_smul_mem]

omit [DclNominalSet G Imag X] in
/-- Equivariance of `IsSplit` for a `G`-equivariant family `ℱ` of `DclFSSet`s. -/
theorem isSplit_smul_dcl {ℱ : Set (DclFSSet G Imag X)}
    (hℱinv : ∀ g : G, ∀ {F}, F ∈ ℱ → g • F ∈ ℱ)
    (g : G) {U V : Set X} (h : IsSplit (DclFSSet.carrier '' ℱ) U V) :
    IsSplit (DclFSSet.carrier '' ℱ) (g • U) (g • V) := by
  classical
  have hfin : ∀ {W : Set X} (𝒲 : Finset (Set X)),
      (↑𝒲 : Set (Set X)) ⊆ DclFSSet.carrier '' ℱ → (⋃ F ∈ 𝒲, F) = W →
      ∃ 𝒲' : Finset (Set X),
        (↑𝒲' : Set (Set X)) ⊆ DclFSSet.carrier '' ℱ ∧ (⋃ F ∈ 𝒲', F) = g • W := by
    intro W 𝒲 hsub heq
    refine ⟨𝒲.image (g • ·), ?_, ?_⟩
    · intro H hH
      obtain ⟨F', hF', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hH)
      obtain ⟨F, hF, rfl⟩ := hsub hF'
      exact ⟨g • F, hℱinv g hF, rfl⟩
    · rw [← heq, smul_set_biUnion_dcl]
      ext x
      simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
      exact ⟨fun ⟨_, ⟨F, hF, rfl⟩, hx⟩ => ⟨F, hF, hx⟩,
        fun ⟨F, hF, hx⟩ => ⟨g • F, ⟨F, hF, rfl⟩, hx⟩⟩
  obtain ⟨hUV, hdisj, ⟨𝒰, h𝒰sub, h𝒰eq⟩, ⟨𝒱, h𝒱sub, h𝒱eq⟩⟩ := h
  exact ⟨by rw [← Set.smul_set_union, hUV, Set.smul_set_univ],
    Set.disjoint_image_of_injective (MulAction.injective g) hdisj,
    hfin 𝒰 h𝒰sub h𝒰eq, hfin 𝒱 h𝒱sub h𝒱eq⟩

omit [DecidableEq Imag] [DclNominalSet G Imag X] in
private theorem supports_compl_of_partition_dcl {C S : Finset Imag} {D U V : Set X}
    (hD : ∀ π : dclFixing G C, π.1 • D = D)
    (hUV : U ∪ V = D) (hdisj : Disjoint U V)
    (hU : MulAction.Supports (dclFixing G C) (S : Set Imag) U) :
    MulAction.Supports (dclFixing G C) (S : Set Imag) V := by
  intro π hπ
  have hπU : π.1 • U = U := hU π hπ
  have hπD : π.1 • D = D := hD π
  have hmemV : ∀ x, x ∈ V ↔ x ∈ D ∧ x ∉ U := by
    intro x
    refine ⟨fun hxV => ⟨hUV ▸ Or.inr hxV, fun hxU => Set.disjoint_left.mp hdisj hxU hxV⟩, ?_⟩
    rintro ⟨hxD, hxU⟩
    rw [← hUV] at hxD
    exact hxD.resolve_left hxU
  ext x
  change x ∈ π.1 • V ↔ x ∈ V
  rw [Set.mem_smul_set_iff_inv_smul_mem, hmemV, hmemV]
  have h1 : π.1⁻¹ • x ∈ D ↔ x ∈ D := by rw [← Set.mem_smul_set_iff_inv_smul_mem, hπD]
  have h2 : π.1⁻¹ • x ∈ U ↔ x ∈ U := by rw [← Set.mem_smul_set_iff_inv_smul_mem, hπU]
  rw [h1, h2]

/-- The fresh orbit `F♯` over `C` in a `DclSystem`: the `dclFixing G C`-closure of elements of `F`
whose relative imaginary support over `C` is disjoint from that of `F`. -/
def freshOrbit (sys : DclSystem G Imag) (C : Finset Imag) (F : DclFSSet G Imag X) : Set X :=
  {z : X | ∃ (π : dclFixing G C) (y : X), y ∈ F.carrier ∧
    Disjoint (sys.dclSuppOver C y) (sys.dclSuppOver C F) ∧ π • y = z}

theorem freshOrbit_subset (sys : DclSystem G Imag) {C : Finset Imag} {D : Set X}
    (hD : ∀ π : dclFixing G C, π.1 • D = D) {F : DclFSSet G Imag X} (hFD : F.carrier ⊆ D) :
    sys.freshOrbit C F ⊆ D := by
  rintro z ⟨π, y, hyF, -, rfl⟩
  have hmem : π.1 • y ∈ π.1 • D := Set.smul_mem_smul_set (hFD hyF)
  rwa [hD π] at hmem

theorem freshOrbit_invariant (sys : DclSystem G Imag) (C : Finset Imag) (F : DclFSSet G Imag X)
    (π : dclFixing G C) : π.1 • sys.freshOrbit C F = sys.freshOrbit C F := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨σ, y, hyF, hdisj, hσ⟩
    refine ⟨π * σ, y, hyF, hdisj, ?_⟩
    rw [mul_smul]
    change π.1 • (σ.1 • y) = z
    have hσ' : σ.1 • y = π.1⁻¹ • z := hσ
    rw [hσ', smul_inv_smul]
  · rintro ⟨σ, y, hyF, hdisj, rfl⟩
    refine ⟨π⁻¹ * σ, y, hyF, hdisj, ?_⟩
    change (π.1⁻¹ * σ.1) • y = π.1⁻¹ • (σ.1 • y)
    rw [mul_smul]

theorem freshOrbit_smul (sys : DclSystem G Imag) (C : Finset Imag) (σ : dclFixing G C)
    (F : DclFSSet G Imag X) : sys.freshOrbit C (σ • F) = sys.freshOrbit C F := by
  ext z
  constructor
  · rintro ⟨π, y, hy, hdisj, rfl⟩
    rw [DclFSSet.fixing_smul_carrier, Set.mem_smul_set_iff_inv_smul_mem] at hy
    refine ⟨π * σ, σ⁻¹ • y, hy, ?_, ?_⟩
    · rw [sys.dclSuppOver_smul C σ F] at hdisj
      rw [sys.dclSuppOver_smul C σ⁻¹ y]
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp ha
      exact Finset.disjoint_left.mp hdisj hb'
        (Finset.mem_image.mpr ⟨σ.1⁻¹ • b, hb, smul_inv_smul σ.1 b⟩)
    · change (π.1 * σ.1) • (σ.1⁻¹ • y) = π.1 • y
      rw [mul_smul, smul_inv_smul]
  · rintro ⟨π, y, hy, hdisj, rfl⟩
    refine ⟨π * σ⁻¹, σ • y, Set.smul_mem_smul_set hy, ?_, ?_⟩
    · rw [sys.dclSuppOver_smul C σ y, sys.dclSuppOver_smul C σ F]
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b₂, hb₂, hEq⟩ := Finset.mem_image.mp hb
      exact Finset.disjoint_left.mp hdisj hb₁ (MulAction.injective σ.1 hEq ▸ hb₂)
    · change (π.1 * σ.1⁻¹) • (σ.1 • y) = π.1 • y
      rw [mul_smul, inv_smul_smul]

private theorem freshOrbit_inter_self (sys : DclSystem G Imag) {C : Finset Imag}
    (hC : sys.IsClosed C) (F : DclFSSet G Imag X) :
    sys.freshOrbit C (F.interInvariant C (sys.freshOrbit C F) (sys.freshOrbit_invariant C F)) =
      sys.freshOrbit C F := by
  apply Set.Subset.antisymm
  · exact sys.freshOrbit_subset (sys.freshOrbit_invariant C F) Set.inter_subset_right
  · rintro z ⟨π, y, hyF, hdisj, rfl⟩
    have hySharp : y ∈ sys.freshOrbit C F := ⟨1, y, hyF, hdisj, one_smul _ _⟩
    have hsub := sys.dclSuppOver_interInvariant_subset hC (sys.freshOrbit C F)
      (sys.freshOrbit_invariant C F) F
    exact ⟨π, y, ⟨hyF, hySharp⟩, Finset.disjoint_of_subset_right hsub hdisj, rfl⟩

/-- **Cover step** for `exists_support_of_isSplitOn` over `DclSystem`: if `𝒲` covers `D`, then
`D = ⋃_{F ∈ 𝒲} F♯`. -/
private theorem cover_by_freshOrbit (sys : DclSystem G Imag) {C : Finset Imag}
    (hC : sys.IsClosed C) {D : Set X} (hD : ∀ π : dclFixing G C, π.1 • D = D)
    {𝒲 : Finset (DclFSSet G Imag X)} (hcov : ∀ x ∈ D, ∃ F ∈ 𝒲, x ∈ F.carrier)
    (hsub : ∀ F ∈ 𝒲, F.carrier ⊆ D) :
    ⋃ F ∈ 𝒲, sys.freshOrbit C F = D := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun F hF => sys.freshOrbit_subset hD (hsub F hF)
  · intro x hxD
    let A : Finset Imag := C ∪ sys.dclSuppOver C x
    let B : Finset Imag := C ∪ 𝒲.biUnion fun F => sys.dclSuppOver C F
    have hA : sys.IsClosed A := sys.isClosed_union_dclSuppOver hC x
    have hB : sys.IsClosed B := by
      have hEq : B = C ∪ 𝒲.biUnion fun F => C ∪ sys.dclSuppOver C F := by
        ext u
        simp only [B, Finset.mem_union, Finset.mem_biUnion]
        constructor
        · rintro (huC | ⟨F, hF, huF⟩)
          · exact Or.inl huC
          · exact Or.inr ⟨F, hF, Or.inr huF⟩
        · rintro (huC | ⟨F, hF, huC | huF⟩)
          · exact Or.inl huC
          · exact Or.inl huC
          · exact Or.inr ⟨F, hF, huF⟩
      rw [hEq]
      exact hC.union (IsClosed.biUnion 𝒲 fun F _ => sys.isClosed_union_dclSuppOver hC F)
    obtain ⟨g, hgC, hgdisj⟩ := sys.exists_fresh hC hA hB
    let π : dclFixing G C := ⟨g, mem_dclFixing_iff.mpr hgC⟩
    have hyD : π • x ∈ D := by
      have : π.1 • x ∈ π.1 • D := Set.smul_mem_smul_set hxD
      rwa [hD π] at this
    obtain ⟨F, hF𝒲, hyF⟩ := hcov (π • x) hyD
    refine Set.mem_iUnion₂.mpr ⟨F, hF𝒲, π⁻¹, π • x, hyF, ?_, inv_smul_smul π x⟩
    rw [sys.dclSuppOver_smul C π x]
    have hAC : A \ C = sys.dclSuppOver C x :=
      Finset.union_sdiff_cancel_left (sys.dclSuppOver_disjoint C x).symm
    have hFB : sys.dclSuppOver C F ⊆ B \ C := by
      intro u hu
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F, hF𝒲, hu⟩),
        Finset.disjoint_left.mp (sys.dclSuppOver_disjoint C F) hu⟩
    rw [hAC] at hgdisj
    exact Finset.disjoint_of_subset_right hFB hgdisj

/-- **Disjoint-support step** for `exists_support_of_isSplitOn` over `DclSystem`: when `y ∈ F♯` has
relative support disjoint from that of `F`, we have `y ∈ F`. -/
private theorem mem_of_freshOrbit_eq_of_disjoint (sys : DclSystem G Imag) {C : Finset Imag}
    (hC : sys.IsClosed C) {F : DclFSSet G Imag X} {y : X} (hy : y ∈ sys.freshOrbit C F)
    (hdisj : Disjoint (sys.dclSuppOver C y) (sys.dclSuppOver C F)) :
    y ∈ F.carrier := by
  obtain ⟨π, x, hxF, hxdisj, rfl⟩ := hy
  let B : Finset Imag := C ∪ sys.dclSuppOver C F
  let A : Finset Imag := C ∪ sys.dclSuppOver C x
  have hB : sys.IsClosed B := sys.isClosed_union_dclSuppOver hC F
  have hA : sys.IsClosed A := sys.isClosed_union_dclSuppOver hC x
  obtain ⟨θ, hθB, hθA⟩ := sys.exists_fixing_eq_of_agree hB hA 1 π.1 fun u hu => by
    rw [one_smul]
    rcases Finset.mem_union.mp hu with huC | hux
    · rw [dclFixing_apply_of_mem π huC]
      exact ⟨Iff.rfl, fun _ => rfl⟩
    · have hu_notB : u ∉ B := by
        intro hBmem
        rcases Finset.mem_union.mp hBmem with hCmem | hFmem
        · exact Finset.disjoint_left.mp (sys.dclSuppOver_disjoint C x) hux hCmem
        · exact Finset.disjoint_left.mp hxdisj hux hFmem
      have hπu_notB : π.1 • u ∉ B := by
        intro hBmem
        rcases Finset.mem_union.mp hBmem with hCmem | hFmem
        · exact Finset.disjoint_left.mp (sys.dclSuppOver_disjoint C x) hux
            ((dclFixing_mem_iff π u).mp hCmem)
        · have hmem : π.1 • u ∈ sys.dclSuppOver C (π • x) := by
            rw [sys.dclSuppOver_smul C π x]
            exact Finset.mem_image_of_mem _ hux
          exact Finset.disjoint_left.mp hdisj hmem hFmem
      exact ⟨⟨fun h => absurd h hu_notB, fun h => absurd h hπu_notB⟩, fun h => absurd h hu_notB⟩
  let θ' : dclFixing G C :=
    ⟨θ, mem_dclFixing_iff.mpr fun c hc => hθB c (Finset.mem_union_left _ hc)⟩
  have hθx : θ' • x = π • x := by
    apply sys.smul_eq_of_agree_on_dclSuppOver
    intro u hu
    have h := hθA u (Finset.mem_union_right _ hu)
    rwa [one_smul] at h
  have hθF : θ' • F = F := by
    apply sys.dclSuppOver_supports C F θ'
    intro u hu
    exact hθB u (Finset.mem_union_right _ (Finset.mem_coe.mp hu))
  have hmem : θ' • x ∈ (θ' • F).carrier := Set.smul_mem_smul_set hxF
  rwa [hθx, hθF] at hmem

/-- **Shared-support step** for `exists_support_of_isSplitOn` over `DclSystem`: if `H ⊆ F♯` is
nonempty and disjoint from `F`, then `F` and `H` share at least one element of relative imaginary
support over `C`. -/
private theorem not_disjoint_dclSuppOver_of_disjoint_carrier (sys : DclSystem G Imag)
    {C : Finset Imag} (hC : sys.IsClosed C) {F H : DclFSSet G Imag X}
    (hHF : H.carrier ⊆ sys.freshOrbit C F) (hdisjFH : Disjoint F.carrier H.carrier)
    (hHne : H.carrier.Nonempty) :
    ¬Disjoint (sys.dclSuppOver C F) (sys.dclSuppOver C H) := by
  intro hsuppDisj
  obtain ⟨x, hxH⟩ := hHne
  let C' : Finset Imag := C ∪ sys.dclSuppOver C H
  let A : Finset Imag := C' ∪ sys.dclSuppOver C' x
  let B : Finset Imag := C' ∪ sys.dclSuppOver C F
  have hC' : sys.IsClosed C' := sys.isClosed_union_dclSuppOver hC H
  have hA : sys.IsClosed A := sys.isClosed_union_dclSuppOver hC' x
  have hB : sys.IsClosed B := by
    have hEq : B = C' ∪ (C ∪ sys.dclSuppOver C F) := by
      ext u; simp only [B, C', Finset.mem_union]; tauto
    rw [hEq]
    exact hC'.union (sys.isClosed_union_dclSuppOver hC F)
  obtain ⟨g, hgC', hgF⟩ := sys.exists_fresh hC' hA hB
  let π : dclFixing G C := ⟨g, mem_dclFixing_iff.mpr fun c hc =>
    hgC' c (Finset.mem_union_left _ hc)⟩
  have hπH : π • H = H := by
    apply sys.dclSuppOver_supports C H π
    intro u hu
    exact hgC' u (Finset.mem_union_right _ (Finset.mem_coe.mp hu))
  have hyH : π • x ∈ H.carrier := by
    have hmem : π • x ∈ (π • H).carrier := Set.smul_mem_smul_set hxH
    rwa [hπH] at hmem
  have hySharp : π • x ∈ sys.freshOrbit C F := hHF hyH
  have hyDisj : Disjoint (sys.dclSuppOver C (π • x)) (sys.dclSuppOver C F) := by
    rw [sys.dclSuppOver_smul C π x]
    have hAC' : A \ C' = sys.dclSuppOver C' x :=
      Finset.union_sdiff_cancel_left (sys.dclSuppOver_disjoint C' x).symm
    rw [hAC'] at hgF
    refine Finset.disjoint_left.mpr fun b hb hbF => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    by_cases haH : a ∈ sys.dclSuppOver C H
    · have hfix : g • a = a := hgC' a (Finset.mem_union_right _ haH)
      rw [hfix] at hbF
      exact Finset.disjoint_left.mp hsuppDisj hbF haH
    · have haC' : a ∈ sys.dclSuppOver C' x := by
        rw [sys.dclSuppOver_union]
        exact Finset.mem_sdiff.mpr ⟨ha, haH⟩
      have hmemB : g • a ∈ B \ C' := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hbF, ?_⟩
        intro hmemC'
        rcases Finset.mem_union.mp hmemC' with hCmem | hHmem
        · exact Finset.disjoint_left.mp (sys.dclSuppOver_disjoint C x) ha
            ((dclFixing_mem_iff π a).mp hCmem)
        · exact Finset.disjoint_left.mp hsuppDisj hbF hHmem
      exact Finset.disjoint_left.mp hgF (Finset.mem_image_of_mem _ haC') hmemB
  have hyF : π • x ∈ F.carrier := sys.mem_of_freshOrbit_eq_of_disjoint hC hySharp hyDisj
  exact Set.disjoint_left.mp hdisjFH hyF hyH

/-- Maximum cardinality of relative imaginary support over `C` among elements of `𝒲`. -/
noncomputable def maxSuppOver (sys : DclSystem G Imag) (C : Finset Imag)
    (𝒲 : Finset (DclFSSet G Imag X)) : ℕ :=
  𝒲.sup fun F => (sys.dclSuppOver C F).card

omit [DclNominalSet G Imag X] in
private theorem card_dclSuppOver_le_maxSuppOver (sys : DclSystem G Imag) {C : Finset Imag}
    {𝒲 : Finset (DclFSSet G Imag X)} {F : DclFSSet G Imag X} (hF : F ∈ 𝒲) :
    (sys.dclSuppOver C F).card ≤ sys.maxSuppOver C 𝒲 :=
  Finset.le_sup (f := fun F : DclFSSet G Imag X => (sys.dclSuppOver C F).card) hF

omit [DclNominalSet G Imag X] in
private theorem supports_empty_biUnion_dcl (sys : DclSystem G Imag) {C : Finset Imag}
    (hC : sys.IsClosed C) {𝒲 : Finset (DclFSSet G Imag X)}
    (hzero : ∀ F ∈ 𝒲, sys.dclSuppOver C F = ∅) :
    MulAction.Supports (dclFixing G C) ((∅ : Finset Imag) : Set Imag)
      (⋃ F ∈ 𝒲, F.carrier) := by
  intro π _
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [Set.mem_iUnion, exists_prop]
  refine exists_congr fun F => and_congr_right fun hF => ?_
  have hfix : π⁻¹ • F = F := (sys.dclSuppOver_eq_empty_iff hC F).mp (hzero F hF) π⁻¹
  have hmem : π.1⁻¹ • x ∈ (π⁻¹ • F).carrier ↔ x ∈ F.carrier := by
    change π.1⁻¹ • x ∈ π.1⁻¹ • F.carrier ↔ x ∈ F.carrier
    exact Set.smul_mem_smul_set_iff
  rw [hfix] at hmem
  exact hmem

/-- **Split supports over `DclSystem`** (building on Klin, Lasota and Toruńczyk, FoSSaCS 2021):
for a `DclNominalSet` `X` over `(G, Imag)` with `[DecidableEq Imag]`, let `C` be `dcl`-closed,
`D ⊆ X` be `dclFixing G C`-invariant, and `ℱ` be a `dclFixing G C`-invariant family of finitely
supported subsets of `D` with at most `l` orbits under `dclFixing G C` and
`(sys.dclSuppOver C F).card ≤ d` for all `F ∈ ℱ`. If `U ∪ V = D`, `U` and `V` are disjoint and are
the unions of finite subfamilies `𝒰, 𝒱 ⊆ ℱ`, and `sys.maxSuppOver C 𝒰 + sys.maxSuppOver C 𝒱 ≤ k`,
then some `S` with `sys.IsClosed (C ∪ S)` and `S.card ≤ splitSupportBound k l d` supports both `U`
and `V` under `dclFixing G C`. -/
theorem exists_support_of_isSplitOn (sys : DclSystem G Imag) :
    ∀ (k : ℕ) {C : Finset Imag} {D : Set X} {ℱ : Set (DclFSSet G Imag X)} {l d : ℕ}
      {U V : Set X} {𝒰 𝒱 : Finset (DclFSSet G Imag X)},
      sys.IsClosed C →
      (∀ π : dclFixing G C, π.1 • D = D) →
      (∀ π : dclFixing G C, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ) →
      (∀ F ∈ ℱ, F.carrier ⊆ D) →
      HasAtMostOrbits (dclFixing G C) ℱ l →
      (∀ F ∈ ℱ, (sys.dclSuppOver C F).card ≤ d) →
      U ∪ V = D → Disjoint U V →
      (↑𝒰 : Set (DclFSSet G Imag X)) ⊆ ℱ → (⋃ F ∈ 𝒰, F.carrier) = U →
      (↑𝒱 : Set (DclFSSet G Imag X)) ⊆ ℱ → (⋃ F ∈ 𝒱, F.carrier) = V →
      sys.maxSuppOver C 𝒰 + sys.maxSuppOver C 𝒱 ≤ k →
      ∃ S : Finset Imag, sys.IsClosed (C ∪ S) ∧ S.card ≤ splitSupportBound k l d ∧
        MulAction.Supports (dclFixing G C) (S : Set Imag) U ∧
        MulAction.Supports (dclFixing G C) (S : Set Imag) V := by
  classical
  intro k
  induction k with
  | zero =>
    intro C D ℱ l d U V 𝒰 𝒱 hC hD _ _ _ _ hUV hdisj _ hU _ _ hdim
    have hU0 : sys.maxSuppOver C 𝒰 = 0 := Nat.eq_zero_of_add_eq_zero_right (Nat.le_zero.mp hdim)
    have hzero : ∀ F ∈ 𝒰, sys.dclSuppOver C F = ∅ := fun F hF =>
      Finset.card_eq_zero.mp
        (Nat.le_zero.mp ((sys.card_dclSuppOver_le_maxSuppOver hF).trans hU0.le))
    have hsupU : MulAction.Supports (dclFixing G C) ((∅ : Finset Imag) : Set Imag) U := by
      rw [← hU]
      exact sys.supports_empty_biUnion_dcl hC hzero
    exact ⟨∅, by simpa using hC, le_rfl, hsupU,
      supports_compl_of_partition_dcl hD hUV hdisj hsupU⟩
  | succ k ih =>
    intro C D ℱ l d U V 𝒰 𝒱 hC hD hℱinv hℱsub hℱorb hℱdim hUV hdisj h𝒰sub hU h𝒱sub hV hdim
    have hspecial_left :
        ∀ {D' : Set X} {ℱ' : Set (DclFSSet G Imag X)} {U' V' : Set X}
          {𝒰' 𝒱' : Finset (DclFSSet G Imag X)},
          (∀ π : dclFixing G C, π.1 • D' = D') →
          (∀ π : dclFixing G C, ∀ {F}, F ∈ ℱ' → π • F ∈ ℱ') →
          (∀ F ∈ ℱ', F.carrier ⊆ D') →
          HasAtMostOrbits (dclFixing G C) ℱ' l →
          (∀ F ∈ ℱ', (sys.dclSuppOver C F).card ≤ d) →
          U' ∪ V' = D' → Disjoint U' V' →
          (↑𝒰' : Set (DclFSSet G Imag X)) ⊆ ℱ' → (⋃ F ∈ 𝒰', F.carrier) = U' →
          (↑𝒱' : Set (DclFSSet G Imag X)) ⊆ ℱ' → (⋃ F ∈ 𝒱', F.carrier) = V' →
          sys.maxSuppOver C 𝒰' + sys.maxSuppOver C 𝒱' ≤ k + 1 →
          (∃ F₀ ∈ 𝒰', D' = sys.freshOrbit C F₀) →
          ∃ S : Finset Imag, sys.IsClosed (C ∪ S) ∧
            S.card ≤ d + splitSupportBound k (l * (d + 1) ^ d) d ∧
            MulAction.Supports (dclFixing G C) (S : Set Imag) U' ∧
            MulAction.Supports (dclFixing G C) (S : Set Imag) V' := by
      intro D' ℱ' U' V' 𝒰' 𝒱' hD' hℱ'inv hℱ'sub hℱ'orb hℱ'dim hUV' hdisj'
        h𝒰'sub hU' h𝒱'sub hV' hdim' ⟨F₀, hF₀𝒰', hD'eq⟩
      let 𝒱ne : Finset (DclFSSet G Imag X) := 𝒱'.filter fun H => H.carrier.Nonempty
      have h𝒱ne_sub : (↑𝒱ne : Set (DclFSSet G Imag X)) ⊆ ℱ' := fun H hH =>
        h𝒱'sub (Finset.mem_filter.mp (Finset.mem_coe.mp hH)).1
      have h𝒱ne_union : (⋃ H ∈ 𝒱ne, H.carrier) = V' := by
        rw [← hV']
        apply Set.Subset.antisymm
        · exact Set.iUnion₂_subset fun H hH =>
            Set.subset_iUnion₂_of_subset H (Finset.mem_filter.mp hH).1 Set.Subset.rfl
        · refine Set.iUnion₂_subset fun H hH x hx => ?_
          exact Set.mem_iUnion₂.mpr ⟨H, Finset.mem_filter.mpr ⟨hH, ⟨x, hx⟩⟩, hx⟩
      by_cases h𝒱ne_empty : 𝒱ne = ∅
      · have hV'empty : V' = ∅ := by simp [← h𝒱ne_union, h𝒱ne_empty]
        have hsupV' :
            MulAction.Supports (dclFixing G C) ((∅ : Finset Imag) : Set Imag) V' := by
          intro π _
          rw [hV'empty, Set.smul_set_empty]
        have hsupU' := supports_compl_of_partition_dcl hD' (Set.union_comm _ _ ▸ hUV')
          hdisj'.symm hsupV'
        exact ⟨∅, by simpa using hC, Nat.zero_le _, hsupU', hsupV'⟩
      · have hclaim3 : ∀ H ∈ 𝒱ne,
            ¬Disjoint (sys.dclSuppOver C F₀) (sys.dclSuppOver C H) := by
          intro H hH
          have hH𝒱' : H ∈ 𝒱' := (Finset.mem_filter.mp hH).1
          have hHne : H.carrier.Nonempty := (Finset.mem_filter.mp hH).2
          have hF₀U' : F₀.carrier ⊆ U' := by
            rw [← hU']
            exact Set.subset_iUnion₂_of_subset F₀ hF₀𝒰' Set.Subset.rfl
          have hHV' : H.carrier ⊆ V' := by
            rw [← hV']
            exact Set.subset_iUnion₂_of_subset H hH𝒱' Set.Subset.rfl
          exact sys.not_disjoint_dclSuppOver_of_disjoint_carrier hC
            (hD'eq ▸ hℱ'sub H (h𝒱'sub hH𝒱'))
            (Disjoint.mono hF₀U' hHV' hdisj') hHne
        let T : Finset Imag := sys.dclSuppOver C F₀
        have hTcard : T.card ≤ d := hℱ'dim F₀ (h𝒰'sub hF₀𝒰')
        let C' : Finset Imag := C ∪ T
        have hC' : sys.IsClosed C' := sys.isClosed_union_dclSuppOver hC F₀
        let lift : dclFixing G C' → dclFixing G C := fun π =>
          ⟨π.1, mem_dclFixing_iff.mpr fun c hc =>
            dclFixing_apply_of_mem π (Finset.mem_union_left _ hc)⟩
        have hD'C' : ∀ π : dclFixing G C', π.1 • D' = D' := fun π => hD' (lift π)
        have hℱ'invC' : ∀ π : dclFixing G C', ∀ {F}, F ∈ ℱ' → π • F ∈ ℱ' :=
          fun π _ hF => hℱ'inv (lift π) hF
        have hℱ'orbC' : HasAtMostOrbits (dclFixing G C') ℱ' (l * (d + 1) ^ d) :=
          (sys.hasAtMostOrbits_add_constants T hC hC' hℱ'inv hℱ'orb hℱ'dim).mono
            (Nat.mul_le_mul_left l (Nat.pow_le_pow_left (Nat.succ_le_succ hTcard) d))
        have hℱ'dimC' : ∀ F ∈ ℱ', (sys.dclSuppOver C' F).card ≤ d := by
          intro F hF
          rw [sys.dclSuppOver_union]
          exact (Finset.card_le_card Finset.sdiff_subset).trans (hℱ'dim F hF)
        have hdim𝒰' : sys.maxSuppOver C' 𝒰' ≤ sys.maxSuppOver C 𝒰' := by
          refine Finset.sup_le fun F hF => ?_
          rw [sys.dclSuppOver_union]
          exact (Finset.card_le_card Finset.sdiff_subset).trans
            (sys.card_dclSuppOver_le_maxSuppOver hF)
        have hdim𝒱' : sys.maxSuppOver C' 𝒱ne + 1 ≤ sys.maxSuppOver C 𝒱' := by
          obtain ⟨H₁, hH₁⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒱ne_empty
          have hlt : ∀ H ∈ 𝒱ne, (sys.dclSuppOver C' H).card + 1 ≤
              (sys.dclSuppOver C H).card := by
            intro H hH
            rw [sys.dclSuppOver_union]
            obtain ⟨a, haT, haH⟩ := Finset.not_disjoint_iff.mp (hclaim3 H hH)
            have hssub : sys.dclSuppOver C H \ T ⊂ sys.dclSuppOver C H :=
              Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq =>
                (Finset.mem_sdiff.mp (hEq.symm ▸ haH)).2 haT⟩
            exact Finset.card_lt_card hssub
          have hle : sys.maxSuppOver C' 𝒱ne + 1 ≤ sys.maxSuppOver C 𝒱ne := by
            by_cases h0 : sys.maxSuppOver C' 𝒱ne = 0
            · rw [h0, zero_add]
              exact (Nat.succ_le_succ (Nat.zero_le _)).trans
                ((hlt H₁ hH₁).trans (sys.card_dclSuppOver_le_maxSuppOver hH₁))
            · obtain ⟨H, hH, hHeq⟩ := Finset.exists_mem_eq_sup 𝒱ne
                (Finset.nonempty_iff_ne_empty.mpr h𝒱ne_empty)
                (fun F : DclFSSet G Imag X => (sys.dclSuppOver C' F).card)
              change sys.maxSuppOver C' 𝒱ne = (sys.dclSuppOver C' H).card at hHeq
              rw [hHeq]
              exact (hlt H hH).trans (sys.card_dclSuppOver_le_maxSuppOver hH)
          exact hle.trans (Finset.sup_mono (Finset.filter_subset _ _))
        have hdimC' : sys.maxSuppOver C' 𝒰' + sys.maxSuppOver C' 𝒱ne ≤ k := by omega
        obtain ⟨T', hCT'_cl, hT'card, hT'U', hT'V'⟩ :=
          ih hC' hD'C' hℱ'invC' hℱ'sub hℱ'orbC' hℱ'dimC'
            hUV' hdisj' h𝒰'sub hU' h𝒱ne_sub h𝒱ne_union hdimC'
        have hcl_union : sys.IsClosed (C ∪ (T ∪ T')) := by
          simpa [C', Finset.union_assoc] using hCT'_cl
        refine ⟨T ∪ T', hcl_union,
          (Finset.card_union_le T T').trans (Nat.add_le_add hTcard hT'card), ?_, ?_⟩
        · intro π hπ
          have hπC' : π.1 ∈ dclFixing G C' :=
            mem_dclFixing_iff.mpr fun c hc => by
              rcases Finset.mem_union.mp hc with hcC | hcT
              · exact dclFixing_apply_of_mem π hcC
              · exact hπ (Finset.mem_coe.mpr (Finset.mem_union_left _ hcT))
          exact hT'U' ⟨π.1, hπC'⟩ fun {a} ha =>
            hπ (Finset.mem_coe.mpr (Finset.mem_union_right _ ha))
        · intro π hπ
          have hπC' : π.1 ∈ dclFixing G C' :=
            mem_dclFixing_iff.mpr fun c hc => by
              rcases Finset.mem_union.mp hc with hcC | hcT
              · exact dclFixing_apply_of_mem π hcC
              · exact hπ (Finset.mem_coe.mpr (Finset.mem_union_left _ hcT))
          exact hT'V' ⟨π.1, hπC'⟩ fun {a} ha =>
            hπ (Finset.mem_coe.mpr (Finset.mem_union_right _ ha))
    have hspecial :
        ∀ {D' : Set X} {ℱ' : Set (DclFSSet G Imag X)} {U' V' : Set X}
          {𝒰' 𝒱' : Finset (DclFSSet G Imag X)},
          (∀ π : dclFixing G C, π.1 • D' = D') →
          (∀ π : dclFixing G C, ∀ {F}, F ∈ ℱ' → π • F ∈ ℱ') →
          (∀ F ∈ ℱ', F.carrier ⊆ D') →
          HasAtMostOrbits (dclFixing G C) ℱ' l →
          (∀ F ∈ ℱ', (sys.dclSuppOver C F).card ≤ d) →
          U' ∪ V' = D' → Disjoint U' V' →
          (↑𝒰' : Set (DclFSSet G Imag X)) ⊆ ℱ' → (⋃ F ∈ 𝒰', F.carrier) = U' →
          (↑𝒱' : Set (DclFSSet G Imag X)) ⊆ ℱ' → (⋃ F ∈ 𝒱', F.carrier) = V' →
          sys.maxSuppOver C 𝒰' + sys.maxSuppOver C 𝒱' ≤ k + 1 →
          (∃ F₀ ∈ 𝒰' ∪ 𝒱', D' = sys.freshOrbit C F₀) →
          ∃ S : Finset Imag, sys.IsClosed (C ∪ S) ∧
            S.card ≤ d + splitSupportBound k (l * (d + 1) ^ d) d ∧
            MulAction.Supports (dclFixing G C) (S : Set Imag) U' ∧
            MulAction.Supports (dclFixing G C) (S : Set Imag) V' := by
      intro D' ℱ' U' V' 𝒰' 𝒱' hD' hℱ'inv hℱ'sub hℱ'orb hℱ'dim hUV' hdisj'
        h𝒰'sub hU' h𝒱'sub hV' hdim' ⟨F₀, hF₀, hD'eq⟩
      rcases Finset.mem_union.mp hF₀ with hF₀𝒰' | hF₀𝒱'
      · exact hspecial_left hD' hℱ'inv hℱ'sub hℱ'orb hℱ'dim hUV' hdisj'
          h𝒰'sub hU' h𝒱'sub hV' hdim' ⟨F₀, hF₀𝒰', hD'eq⟩
      · obtain ⟨S, hScl, hScard, hSV', hSU'⟩ :=
          hspecial_left hD' hℱ'inv hℱ'sub hℱ'orb hℱ'dim
            (Set.union_comm _ _ ▸ hUV') hdisj'.symm h𝒱'sub hV' h𝒰'sub hU'
            (Nat.add_comm _ _ ▸ hdim') ⟨F₀, hF₀𝒱', hD'eq⟩
        exact ⟨S, hScl, hScard, hSU', hSV'⟩
    obtain ⟨reps, hreps_card, hreps_sub, hreps_cov⟩ := hℱorb
    have hℱorb : HasAtMostOrbits (dclFixing G C) ℱ l :=
      ⟨reps, hreps_card, hreps_sub, hreps_cov⟩
    let hit : Finset (DclFSSet G Imag X) :=
      reps.filter fun r => ∃ F ∈ 𝒰 ∪ 𝒱, F ∈ MulAction.orbit (dclFixing G C) r
    have hchoose : ∀ r ∈ hit, ∃ F ∈ 𝒰 ∪ 𝒱, F ∈ MulAction.orbit (dclFixing G C) r :=
      fun r hr => (Finset.mem_filter.mp hr).2
    choose repF hrepF_mem hrepF_orb using hchoose
    have hper : ∀ (r : DclFSSet G Imag X) (hr : r ∈ hit),
        ∃ S : Finset Imag, sys.IsClosed (C ∪ S) ∧
          S.card ≤ d + splitSupportBound k (l * (d + 1) ^ d) d ∧
          MulAction.Supports (dclFixing G C) (S : Set Imag)
            (U ∩ sys.freshOrbit C (repF r hr)) := by
      intro r hr
      let F₀ := repF r hr
      let D' := sys.freshOrbit C F₀
      have hD' : ∀ π : dclFixing G C, π.1 • D' = D' := sys.freshOrbit_invariant C F₀
      let restrictF : DclFSSet G Imag X → DclFSSet G Imag X := fun H => H.interInvariant C D' hD'
      have hrestrict_eqv : ∀ (π : dclFixing G C) (H : DclFSSet G Imag X),
          restrictF (π • H) = π • restrictF H := DclFSSet.interInvariant_smul C D' hD'
      let ℱ' : Set (DclFSSet G Imag X) := restrictF '' ℱ
      have hℱ'inv : ∀ π : dclFixing G C, ∀ {H}, H ∈ ℱ' → π • H ∈ ℱ' := by
        rintro π _ ⟨H, hH, rfl⟩
        exact ⟨π • H, hℱinv π hH, hrestrict_eqv π H⟩
      have hℱ'sub : ∀ H ∈ ℱ', H.carrier ⊆ D' := by
        rintro _ ⟨_, -, rfl⟩
        exact Set.inter_subset_right
      have hℱ'orb : HasAtMostOrbits (dclFixing G C) ℱ' l := hℱorb.image hrestrict_eqv
      have hℱ'dim : ∀ H ∈ ℱ', (sys.dclSuppOver C H).card ≤ d := by
        rintro _ ⟨H, hH, rfl⟩
        exact (Finset.card_le_card (sys.dclSuppOver_interInvariant_subset hC D' hD' H)).trans
          (hℱdim H hH)
      let 𝒰' : Finset (DclFSSet G Imag X) := 𝒰.image restrictF
      let 𝒱' : Finset (DclFSSet G Imag X) := 𝒱.image restrictF
      have h𝒰'sub : (↑𝒰' : Set (DclFSSet G Imag X)) ⊆ ℱ' := by
        intro H hH
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hH)
        exact ⟨K, h𝒰sub hK, rfl⟩
      have h𝒱'sub : (↑𝒱' : Set (DclFSSet G Imag X)) ⊆ ℱ' := by
        intro H hH
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hH)
        exact ⟨K, h𝒱sub hK, rfl⟩
      have hU' : (⋃ H ∈ 𝒰', H.carrier) = U ∩ D' := by
        rw [← hU]
        ext x
        simp only [𝒰', Set.mem_iUnion, Finset.mem_image, Set.mem_inter_iff, exists_prop]
        exact ⟨fun ⟨_, ⟨K, hK, rfl⟩, hxK, hxD'⟩ => ⟨⟨K, hK, hxK⟩, hxD'⟩,
          fun ⟨⟨K, hK, hxK⟩, hxD'⟩ => ⟨restrictF K, ⟨K, hK, rfl⟩, hxK, hxD'⟩⟩
      have hV' : (⋃ H ∈ 𝒱', H.carrier) = V ∩ D' := by
        rw [← hV]
        ext x
        simp only [𝒱', Set.mem_iUnion, Finset.mem_image, Set.mem_inter_iff, exists_prop]
        exact ⟨fun ⟨_, ⟨K, hK, rfl⟩, hxK, hxD'⟩ => ⟨⟨K, hK, hxK⟩, hxD'⟩,
          fun ⟨⟨K, hK, hxK⟩, hxD'⟩ => ⟨restrictF K, ⟨K, hK, rfl⟩, hxK, hxD'⟩⟩
      have hUV' : (U ∩ D') ∪ (V ∩ D') = D' := by
        rw [← Set.union_inter_distrib_right, hUV]
        have hF₀ℱ : F₀ ∈ ℱ := by
          rcases Finset.mem_union.mp (hrepF_mem r hr) with h | h
          · exact h𝒰sub h
          · exact h𝒱sub h
        exact Set.inter_eq_right.mpr (sys.freshOrbit_subset hD (hℱsub F₀ hF₀ℱ))
      have hdisj' : Disjoint (U ∩ D') (V ∩ D') :=
        Disjoint.mono Set.inter_subset_left Set.inter_subset_left hdisj
      have hdim𝒰' : sys.maxSuppOver C 𝒰' ≤ sys.maxSuppOver C 𝒰 := by
        refine Finset.sup_le fun H hH => ?_
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hH
        exact (Finset.card_le_card (sys.dclSuppOver_interInvariant_subset hC D' hD' K)).trans
          (sys.card_dclSuppOver_le_maxSuppOver hK)
      have hdim𝒱' : sys.maxSuppOver C 𝒱' ≤ sys.maxSuppOver C 𝒱 := by
        refine Finset.sup_le fun H hH => ?_
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hH
        exact (Finset.card_le_card (sys.dclSuppOver_interInvariant_subset hC D' hD' K)).trans
          (sys.card_dclSuppOver_le_maxSuppOver hK)
      have hmem' : restrictF F₀ ∈ 𝒰' ∪ 𝒱' := by
        rcases Finset.mem_union.mp (hrepF_mem r hr) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem restrictF h)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem restrictF h)
      obtain ⟨S, hScl, hScard, hSU', -⟩ := hspecial hD' hℱ'inv hℱ'sub hℱ'orb hℱ'dim
        hUV' hdisj' h𝒰'sub hU' h𝒱'sub hV' ((Nat.add_le_add hdim𝒰' hdim𝒱').trans hdim)
        ⟨restrictF F₀, hmem', (sys.freshOrbit_inter_self hC F₀).symm⟩
      exact ⟨S, hScl, hScard, hSU'⟩
    choose SF hSFcl hSFcard hSFsup using hper
    let S : Finset Imag := hit.attach.biUnion fun r => SF r.1 r.2
    have hScl : sys.IsClosed (C ∪ S) := by
      have hEq : C ∪ S = C ∪ hit.attach.biUnion fun r => C ∪ SF r.1 r.2 := by
        ext u
        simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and]
        constructor
        · rintro (huC | ⟨r, huS⟩)
          · exact Or.inl huC
          · exact Or.inr ⟨r, Or.inr huS⟩
        · rintro (huC | ⟨r, huC | huS⟩)
          · exact Or.inl huC
          · exact Or.inl huC
          · exact Or.inr ⟨r, huS⟩
      rw [hEq]
      exact hC.union (IsClosed.biUnion hit.attach fun r _ => hSFcl r.1 r.2)
    have hcoverD : (⋃ r ∈ hit.attach, sys.freshOrbit C (repF r.1 r.2)) = D := by
      have hclaim1 : (⋃ F ∈ 𝒰 ∪ 𝒱, sys.freshOrbit C F) = D := by
        apply sys.cover_by_freshOrbit hC hD
        · intro x hxD
          rw [← hUV] at hxD
          rcases hxD with hxU | hxV
          · rw [← hU] at hxU
            obtain ⟨F, hF, hxF⟩ := Set.mem_iUnion₂.mp hxU
            exact ⟨F, Finset.mem_union_left _ hF, hxF⟩
          · rw [← hV] at hxV
            obtain ⟨F, hF, hxF⟩ := Set.mem_iUnion₂.mp hxV
            exact ⟨F, Finset.mem_union_right _ hF, hxF⟩
        · intro F hF
          rcases Finset.mem_union.mp hF with h | h
          · exact hℱsub F (h𝒰sub h)
          · exact hℱsub F (h𝒱sub h)
      rw [← hclaim1]
      apply Set.Subset.antisymm
      · refine Set.iUnion₂_subset fun r _ =>
          Set.subset_iUnion₂_of_subset (repF r.1 r.2) (hrepF_mem r.1 r.2) Set.Subset.rfl
      · refine Set.iUnion₂_subset fun F hF => ?_
        have hFℱ : F ∈ ℱ := by
          rcases Finset.mem_union.mp hF with h | h
          · exact h𝒰sub h
          · exact h𝒱sub h
        obtain ⟨r, hr, hFr⟩ := hreps_cov F hFℱ
        have hrhit : r ∈ hit := Finset.mem_filter.mpr ⟨hr, F, hF, hFr⟩
        have hsame : sys.freshOrbit C F = sys.freshOrbit C (repF r hrhit) := by
          obtain ⟨π₁, hπ₁⟩ := hFr
          obtain ⟨π₂, hπ₂⟩ := hrepF_orb r hrhit
          dsimp only at hπ₁ hπ₂
          rw [← hπ₁, ← hπ₂, sys.freshOrbit_smul, sys.freshOrbit_smul]
        rw [hsame]
        exact Set.subset_iUnion₂_of_subset ⟨r, hrhit⟩ (Finset.mem_attach _ _) Set.Subset.rfl
    have hsupU : MulAction.Supports (dclFixing G C) (S : Set Imag) U := by
      intro π hπ
      have hUeq : U = ⋃ r ∈ hit.attach, U ∩ sys.freshOrbit C (repF r.1 r.2) := by
        have hUD : U ⊆ D := hUV ▸ Set.subset_union_left
        calc U = U ∩ D := (Set.inter_eq_left.mpr hUD).symm
          _ = U ∩ ⋃ r ∈ hit.attach, sys.freshOrbit C (repF r.1 r.2) := by rw [hcoverD]
          _ = ⋃ r ∈ hit.attach, U ∩ sys.freshOrbit C (repF r.1 r.2) := Set.inter_iUnion₂ _ _
      change π.1 • U = U
      rw [hUeq, smul_set_biUnion_dcl]
      refine Set.iUnion₂_congr fun r _ => ?_
      apply hSFsup r.1 r.2 π
      intro a ha
      exact hπ (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨r, Finset.mem_attach _ _, ha⟩))
    refine ⟨S, hScl, ?_, hsupU, supports_compl_of_partition_dcl hD hUV hdisj hsupU⟩
    calc S.card ≤ ∑ r ∈ hit.attach, (SF r.1 r.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ hit.attach, (d + splitSupportBound k (l * (d + 1) ^ d) d) :=
          Finset.sum_le_sum fun r _ => hSFcard r.1 r.2
      _ = hit.card * (d + splitSupportBound k (l * (d + 1) ^ d) d) := by simp
      _ ≤ reps.card * (d + splitSupportBound k (l * (d + 1) ^ d) d) :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ ≤ l * (d + splitSupportBound k (l * (d + 1) ^ d) d) :=
          Nat.mul_le_mul_right _ hreps_card

/-- **Support bound for splits over `DclSystem`**: for a `DclNominalSet` `X` over `(G, Imag)` with
`[DecidableEq Imag]`, if `ℱ` is a `G`-invariant family of `DclFSSet`s with at most `l` orbits under
`G` and `(sys.dclSupp F).card ≤ d` for all `F ∈ ℱ`, then every split `(U, V)` of
`DclFSSet.carrier '' ℱ` has a `dcl`-closed `S` with `S.card ≤ splitSupportBound (2 * d) l d`
supporting both `U` and `V` under `G`. -/
theorem splits_support_card_le (sys : DclSystem G Imag) {ℱ : Set (DclFSSet G Imag X)} {l d : ℕ}
    (hℱinv : ∀ g : G, ∀ {F}, F ∈ ℱ → g • F ∈ ℱ)
    (hℱorb : HasAtMostOrbits G ℱ l)
    (hℱdim : ∀ F ∈ ℱ, (sys.dclSupp F).card ≤ d)
    {U V : Set X} (hsplit : IsSplit (DclFSSet.carrier '' ℱ) U V) :
    ∃ S : Finset Imag, sys.IsClosed S ∧ S.card ≤ splitSupportBound (2 * d) l d ∧
      MulAction.Supports G (S : Set Imag) U ∧
      MulAction.Supports G (S : Set Imag) V := by
  classical
  obtain ⟨hUV, hdisj, ⟨𝒰₀, h𝒰₀sub, h𝒰₀eq⟩, ⟨𝒱₀, h𝒱₀sub, h𝒱₀eq⟩⟩ := hsplit
  have hliftU : ∀ H ∈ 𝒰₀, ∃ F ∈ ℱ, F.carrier = H := fun H hH => h𝒰₀sub hH
  have hliftV : ∀ H ∈ 𝒱₀, ∃ F ∈ ℱ, F.carrier = H := fun H hH => h𝒱₀sub hH
  choose liftU hliftU_mem hliftU_eq using hliftU
  choose liftV hliftV_mem hliftV_eq using hliftV
  let 𝒰 : Finset (DclFSSet G Imag X) := 𝒰₀.attach.image fun H => liftU H.1 H.2
  let 𝒱 : Finset (DclFSSet G Imag X) := 𝒱₀.attach.image fun H => liftV H.1 H.2
  have h𝒰sub : (↑𝒰 : Set (DclFSSet G Imag X)) ⊆ ℱ := by
    intro F hF
    obtain ⟨⟨H, hH⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact hliftU_mem H hH
  have h𝒱sub : (↑𝒱 : Set (DclFSSet G Imag X)) ⊆ ℱ := by
    intro F hF
    obtain ⟨⟨H, hH⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact hliftV_mem H hH
  have h𝒰eq : (⋃ F ∈ 𝒰, F.carrier) = U := by
    rw [← h𝒰₀eq]
    ext x
    simp only [𝒰, Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, exists_prop]
    exact ⟨fun ⟨_, ⟨⟨H, hH⟩, rfl⟩, hx⟩ => ⟨H, hH, hliftU_eq H hH ▸ hx⟩,
      fun ⟨H, hH, hx⟩ => ⟨liftU H hH, ⟨⟨H, hH⟩, rfl⟩, (hliftU_eq H hH).symm ▸ hx⟩⟩
  have h𝒱eq : (⋃ F ∈ 𝒱, F.carrier) = V := by
    rw [← h𝒱₀eq]
    ext x
    simp only [𝒱, Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, exists_prop]
    exact ⟨fun ⟨_, ⟨⟨H, hH⟩, rfl⟩, hx⟩ => ⟨H, hH, hliftV_eq H hH ▸ hx⟩,
      fun ⟨H, hH, hx⟩ => ⟨liftV H hH, ⟨⟨H, hH⟩, rfl⟩, (hliftV_eq H hH).symm ▸ hx⟩⟩
  have hℱorb0 : HasAtMostOrbits (dclFixing G (∅ : Finset Imag)) ℱ l := by
    obtain ⟨reps, hcard, hsub, hcov⟩ := hℱorb
    refine ⟨reps, hcard, hsub, fun F hF => ?_⟩
    obtain ⟨r, hr, g, rfl⟩ := hcov F hF
    exact ⟨r, hr, ⟨g, mem_dclFixing_iff.mpr fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
  have hℱdim0 : ∀ F ∈ ℱ, (sys.dclSuppOver ∅ F).card ≤ d := fun F hF => by
    simpa using hℱdim F hF
  have hdim𝒰 : sys.maxSuppOver ∅ 𝒰 ≤ d := Finset.sup_le fun F hF => hℱdim0 F (h𝒰sub hF)
  have hdim𝒱 : sys.maxSuppOver ∅ 𝒱 ≤ d := Finset.sup_le fun F hF => hℱdim0 F (h𝒱sub hF)
  obtain ⟨S, hScl, hScard, hSU, hSV⟩ :=
    sys.exists_support_of_isSplitOn (C := ∅) (D := Set.univ) (2 * d) sys.isClosed_empty
      (fun _ => Set.smul_set_univ) (fun π _ hF => hℱinv π.1 hF)
      (fun _ _ => Set.subset_univ _) hℱorb0 hℱdim0 hUV hdisj h𝒰sub h𝒰eq h𝒱sub h𝒱eq (by omega)
  rw [Finset.empty_union] at hScl
  refine ⟨S, hScl, hScard, ?_, ?_⟩
  · intro g hg
    exact hSU ⟨g, mem_dclFixing_iff.mpr fun _ h => absurd h (Finset.notMem_empty _)⟩ hg
  · intro g hg
    exact hSV ⟨g, mem_dclFixing_iff.mpr fun _ h => absurd h (Finset.notMem_empty _)⟩ hg

/-- **Orbit bound for splits over `DclSystem`** (building on Klin, Lasota and Toruńczyk, FoSSaCS
2021): for a `DclNominalSet` `X` over `(G, Imag)` with `[DecidableEq Imag]`, if `ℱ` is a
`G`-invariant family of `DclFSSet`s with at most `l` orbits under `G` and `(sys.dclSupp F).card ≤ d`
for all `F ∈ ℱ`, then the set of splits of `DclFSSet.carrier '' ℱ` has at most
`dclSplitOrbitBound sys.univBound l d` orbits under `G`. -/
theorem hasAtMostOrbits_splits (sys : DclSystem G Imag) {ℱ : Set (DclFSSet G Imag X)} {l d : ℕ}
    (hℱinv : ∀ g : G, ∀ {F}, F ∈ ℱ → g • F ∈ ℱ)
    (hℱorb : HasAtMostOrbits G ℱ l)
    (hℱdim : ∀ F ∈ ℱ, (sys.dclSupp F).card ≤ d) :
    HasAtMostOrbits G {p : Set X × Set X | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2}
      (dclSplitOrbitBound sys.univBound l d) := by
  classical
  let N : ℕ := splitSupportBound (2 * d) l d
  obtain ⟨S₀, hS₀cl, hS₀card, hS₀univ⟩ := sys.exists_universal N
  have hS₀cl' : sys.IsClosed S₀ := hS₀cl
  have hℱorb0 : HasAtMostOrbits (dclFixing G (∅ : Finset Imag)) ℱ l := by
    obtain ⟨reps, hcard, hsub, hcov⟩ := hℱorb
    refine ⟨reps, hcard, hsub, fun F hF => ?_⟩
    obtain ⟨r, hr, g, rfl⟩ := hcov F hF
    exact ⟨r, hr, ⟨g, mem_dclFixing_iff.mpr fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
  have hℱorbS₀ : HasAtMostOrbits (dclFixing G S₀) ℱ (l * (sys.univBound N + 1) ^ d) := by
    have h := sys.hasAtMostOrbits_add_constants (C := ∅) S₀ sys.isClosed_empty
      (by simpa using hS₀cl') (fun π _ hF => hℱinv π.1 hF) hℱorb0
      (fun F hF => by simpa using hℱdim F hF)
    rw [Finset.empty_union] at h
    exact h.mono (Nat.mul_le_mul_left l (Nat.pow_le_pow_left (Nat.succ_le_succ hS₀card) d))
  obtain ⟨oreps, horeps_card, _, horeps_cov⟩ := hℱorbS₀
  let Gset : Set (Set X × Set X) := {p | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2}
  have hG_inv : ∀ (g : G) {p : Set X × Set X}, p ∈ Gset → g • p ∈ Gset :=
    fun g _ hp => isSplit_smul_dcl hℱinv g hp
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
      rw [eq_compl_of_partition hp₁.1 hp₁.2.1, eq_compl_of_partition hp₂.1 hp₂.2.1, h1]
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
    obtain ⟨S, hScl, hScard, hSU, -⟩ := sys.splits_support_card_le hℱinv hℱorb hℱdim hp
    obtain ⟨g, hgS₀⟩ := hS₀univ S hScl hScard
    have hgp_mem : g • p ∈ Gset := hG_inv g hp
    have hgp_sup : MulAction.Supports G (S₀ : Set Imag) (g • p).1 :=
      (supports_image_smul hSU g).mono (Finset.coe_subset.mpr hgS₀)
    have hBmem : sig (g • p) ∈ validSigs := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), g • p, hgp_mem, hgp_sup, rfl⟩
    refine ⟨repP (sig (g • p)) hBmem,
      Finset.mem_image.mpr ⟨⟨sig (g • p), hBmem⟩, Finset.mem_attach _ _, rfl⟩, g⁻¹, ?_⟩
    have hEq : repP (sig (g • p)) hBmem = g • p :=
      hsig_inj (hrepP_mem _ hBmem) hgp_mem (hrepP_sup _ hBmem) hgp_sup (hrepP_sig _ hBmem)
    change g⁻¹ • repP (sig (g • p)) hBmem = p
    rw [hEq, inv_smul_smul]

/-- **Orbit-finiteness of splits over `DclSystem`**: for a `DclNominalSet` `X` over `(G, Imag)`
with `[DecidableEq Imag]`, if `ℱ` is a `G`-invariant family of `DclFSSet`s with at most `l` orbits
under `G` and `(sys.dclSupp F).card ≤ d` for every `F ∈ ℱ`, then the set of splits `(U, V)` of
`DclFSSet.carrier '' ℱ` is orbit-finite under `G` (stated as `OrbitFinite G A` for an arbitrary
auxiliary `G`-set `A` matching the `Cslib.Nominal.OrbitFinite` signature). -/
theorem orbitFinite_splits (sys : DclSystem G Imag) (A : Type*) [MulAction G A]
    {ℱ : Set (DclFSSet G Imag X)} {l d : ℕ}
    (hℱinv : ∀ g : G, ∀ {F}, F ∈ ℱ → g • F ∈ ℱ)
    (hℱorb : HasAtMostOrbits G ℱ l)
    (hℱdim : ∀ F ∈ ℱ, (sys.dclSupp F).card ≤ d) :
    OrbitFinite G A {p : Set X × Set X | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2} := by
  have hEqv : ∀ g : G,
      g • {p : Set X × Set X | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2} =
        {p : Set X × Set X | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2} := by
    intro g
    ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun h => by simpa [smul_inv_smul] using isSplit_smul_dcl hℱinv g h,
      fun h => isSplit_smul_dcl hℱinv g⁻¹ h⟩
  exact (orbitFinite_iff_exists_hasAtMostOrbits hEqv).mpr
    ⟨dclSplitOrbitBound sys.univBound l d, sys.hasAtMostOrbits_splits hℱinv hℱorb hℱdim⟩

@[simp]
theorem dclSplitOrbitBound_ofPerm (Atom : Type*) [Infinite Atom] [DecidableEq Atom] (l d : ℕ) :
    dclSplitOrbitBound (ofPerm Atom).univBound l d = splitOrbitBound l d := rfl

end Splits

end DclSystem

end Cslib.Nominal
