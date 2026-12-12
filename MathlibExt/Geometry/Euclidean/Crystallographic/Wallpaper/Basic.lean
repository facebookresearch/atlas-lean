/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.CrystallographicShared
public import MathlibExt.Geometry.Euclidean.Crystallographic.Basic

/-!
# Crystallographic groups up to affine equivalence

This file connects the crystallographic-group API of
`MathlibExt.Geometry.CrystallographicShared` with `AffineIsometryEquiv.IsCrystallographic`, shows
that affine equivalence is an equivalence relation, and reduces the count of crystallographic
groups up to affine equivalence to a classification by a finite list of pairwise inequivalent
groups.

* `isDiscrete_iff_discreteTopology`: the proper-discontinuity condition `IsDiscrete` is
  discreteness of the group in the topology of pointwise convergence.
* `isCrystallographicGroup_iff`: `IsCrystallographicGroup G` holds if and only if `G` is
  crystallographic in the sense of `AffineIsometryEquiv.IsCrystallographic`.
* `affinelyEquivalent_iff_image_eq`: two groups of isometries are affinely equivalent exactly when
  conjugation by an affine automorphism maps the affine maps of one
  (`MathlibExt.Geometry.Wallpaper.toAff`) onto those of the other;
  hence `AffinelyEquivalent` is reflexive, symmetric and transitive
  (`affinelyEquivalent_equivalence`).
* `crystallographicCount_eq_of_classification`: if finitely many crystallographic groups are
  pairwise inequivalent and every crystallographic group is equivalent to one of them, then
  `crystallographicCount d` is their number.
-/

@[expose] public section

open Module

namespace MathlibExt.Geometry.CrystallographicShared

variable {d : ℕ}

/-! ### Translations, discreteness and crystallographic groups -/

/-- An isometry is the translation by `v` exactly when it is `AffineIsometryEquiv.constVAdd`. -/
theorem isTranslationBy_iff {g : EuclideanIsom d} {v : E d} :
    IsTranslationBy g v ↔ g = AffineIsometryEquiv.constVAdd ℝ (E d) v := by
  constructor
  · intro h
    ext x
    simp [h x, add_comm]
  · rintro rfl x
    simp [add_comm]

/-- The proper-discontinuity condition `IsDiscrete` is discreteness in the topology of pointwise
convergence. -/
theorem isDiscrete_iff_discreteTopology (G : Subgroup (EuclideanIsom d)) :
    IsDiscrete G ↔ DiscreteTopology G := by
  rw [AffineIsometryEquiv.discreteTopology_iff_finite_dist_le]
  refine ⟨fun h x r ↦ ?_, fun h x ε _ ↦ h x ε⟩
  rcases lt_or_ge 0 r with hr | hr
  · exact h x r hr
  · exact (h x 1 one_pos).subset fun g hg ↦ ⟨hg.1, hg.2.trans (hr.trans zero_le_one)⟩

/-- A group of isometries of `E d` is crystallographic in the sense of `IsCrystallographicGroup`
if and only if it is crystallographic in the sense of `AffineIsometryEquiv.IsCrystallographic`. -/
theorem isCrystallographicGroup_iff (G : Subgroup (EuclideanIsom d)) :
    IsCrystallographicGroup G ↔ AffineIsometryEquiv.IsCrystallographic G := by
  rw [AffineIsometryEquiv.isCrystallographic_iff, ← isDiscrete_iff_discreteTopology]
  constructor
  · rintro ⟨hd, v, hv, hvG⟩
    refine ⟨hd, eq_top_iff.2 ?_⟩
    have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
      hv.span_eq_top_of_card_eq_finrank' (by simp)
    rw [← hspan]
    refine Submodule.span_mono (Set.range_subset_iff.2 fun i ↦ ?_)
    obtain ⟨g, hg, hgv⟩ := hvG i
    rw [isTranslationBy_iff] at hgv
    subst hgv
    exact hg
  · rintro ⟨hd, hspan⟩
    refine ⟨hd, ?_⟩
    obtain ⟨s, hsL, hss, hli⟩ :=
      exists_linearIndependent ℝ (AffineIsometryEquiv.translationLattice G : Set (E d))
    let b : Basis s ℝ (E d) := Basis.mk hli (by rw [Subtype.range_coe, hss, hspan])
    let _ : Fintype s := FiniteDimensional.fintypeBasisIndex b
    let e : s ≃ Fin d := Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_basis b, finrank_euclideanSpace_fin])
    refine ⟨fun i ↦ b (e.symm i), b.linearIndependent.comp _ e.symm.injective, fun i ↦ ?_⟩
    refine ⟨AffineIsometryEquiv.constVAdd ℝ (E d) (b (e.symm i)), ?_, isTranslationBy_iff.2 rfl⟩
    rw [← AffineIsometryEquiv.mem_translationLattice, Basis.mk_apply]
    exact hsL (e.symm i).2

/-! ### Affine equivalence -/

end MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.Wallpaper

open MathlibExt.Geometry.CrystallographicShared

variable {d : ℕ}

/-- The affine map of an isometry, as a group homomorphism. -/
def toAffHom : EuclideanIsom d →* AffineGroup d where
  toFun g := g.toAffineEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The group of affine maps of a group of isometries. -/
noncomputable def toAff (G : Subgroup (EuclideanIsom d)) : Subgroup (AffineGroup d) :=
  G.map toAffHom

end MathlibExt.Geometry.Wallpaper

namespace MathlibExt.Geometry.CrystallographicShared

variable {d : ℕ}

/-- Two groups of isometries are affinely equivalent exactly when conjugation by some affine
automorphism maps the affine maps of the first onto those of the second. -/
theorem affinelyEquivalent_iff_image_eq {G₁ G₂ : Subgroup (EuclideanIsom d)} :
    AffinelyEquivalent G₁ G₂ ↔
      ∃ φ : AffineGroup d, (fun h ↦ φ * h * φ⁻¹) '' (Wallpaper.toAff G₁ : Set (AffineGroup d)) =
        Wallpaper.toAff G₂ := by
  refine exists_congr fun φ ↦ ?_
  have : {h : AffineGroup d | ∃ g ∈ G₁, h = φ * g.toAffineEquiv * φ⁻¹} =
      (fun h ↦ φ * h * φ⁻¹) '' (Wallpaper.toAff G₁ : Set (AffineGroup d)) := by
    ext h
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.toAffineEquiv, ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, rfl⟩
  have h₂ : {h : AffineGroup d | ∃ g ∈ G₂, h = g.toAffineEquiv} =
      (Wallpaper.toAff G₂ : Set (AffineGroup d)) := by
    ext h
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
  rw [this, ← h₂]

/-- Affine equivalence is reflexive. -/
theorem affinelyEquivalent_refl (G : Subgroup (EuclideanIsom d)) : AffinelyEquivalent G G :=
  affinelyEquivalent_iff_image_eq.2 ⟨1, by simp⟩

/-- Affine equivalence is symmetric. -/
theorem AffinelyEquivalent.symm {G₁ G₂ : Subgroup (EuclideanIsom d)}
    (h : AffinelyEquivalent G₁ G₂) : AffinelyEquivalent G₂ G₁ := by
  obtain ⟨φ, hφ⟩ := affinelyEquivalent_iff_image_eq.1 h
  refine affinelyEquivalent_iff_image_eq.2 ⟨φ⁻¹, ?_⟩
  rw [← hφ, Set.image_image]
  simp [mul_assoc]

/-- Affine equivalence is transitive. -/
theorem AffinelyEquivalent.trans {G₁ G₂ G₃ : Subgroup (EuclideanIsom d)}
    (h₁₂ : AffinelyEquivalent G₁ G₂) (h₂₃ : AffinelyEquivalent G₂ G₃) :
    AffinelyEquivalent G₁ G₃ := by
  obtain ⟨φ, hφ⟩ := affinelyEquivalent_iff_image_eq.1 h₁₂
  obtain ⟨ψ, hψ⟩ := affinelyEquivalent_iff_image_eq.1 h₂₃
  refine affinelyEquivalent_iff_image_eq.2 ⟨ψ * φ, ?_⟩
  rw [← hψ, ← hφ, Set.image_image]
  simp [mul_assoc]

/-- Affine equivalence is an equivalence relation on groups of isometries of `E d`. -/
theorem affinelyEquivalent_equivalence :
    Equivalence (AffinelyEquivalent : Subgroup (EuclideanIsom d) → _ → Prop) :=
  ⟨affinelyEquivalent_refl, AffinelyEquivalent.symm, AffinelyEquivalent.trans⟩

/-! ### Counting classes -/

/-- If crystallographic groups `M i`, indexed by a finite type `ι`, are pairwise affinely
inequivalent and every crystallographic group is affinely equivalent to one of them, then there
are exactly `Fintype.card ι` crystallographic groups up to affine equivalence. -/
theorem crystallographicCount_eq_of_classification {ι : Type*} [Fintype ι]
    (M : ι → CrystallographicGroup d)
    (hinj : ∀ i j, AffinelyEquivalent (M i).1 (M j).1 → i = j)
    (hsurj : ∀ G : CrystallographicGroup d, ∃ i, AffinelyEquivalent (M i).1 G.1) :
    crystallographicCount d = Fintype.card ι := by
  let cls : CrystallographicGroup d → Set (CrystallographicGroup d) :=
    fun G₀ ↦ {H | AffinelyEquivalent G₀.1 H.1}
  have hcls {A B : CrystallographicGroup d} (h : AffinelyEquivalent A.1 B.1) : cls A = cls B := by
    ext H
    exact ⟨fun hH ↦ h.symm.trans hH, fun hH ↦ h.trans hH⟩
  have hset : {S : Set (CrystallographicGroup d) | ∃ G₀ : CrystallographicGroup d,
      S = {H : CrystallographicGroup d | AffinelyEquivalent G₀.1 H.1}} =
      Set.range (cls ∘ M) := by
    ext S
    constructor
    · rintro ⟨G₀, rfl⟩
      obtain ⟨i, hi⟩ := hsurj G₀
      exact ⟨i, hcls hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨M i, rfl⟩
  have hinj' : Function.Injective (cls ∘ M) := by
    intro i j h
    have hj : M j ∈ cls (M i) := by
      rw [show cls (M i) = cls (M j) from h]
      exact affinelyEquivalent_refl _
    exact hinj i j hj
  rw [crystallographicCount, hset, hinj'.encard_range]
  simp

end MathlibExt.Geometry.CrystallographicShared
