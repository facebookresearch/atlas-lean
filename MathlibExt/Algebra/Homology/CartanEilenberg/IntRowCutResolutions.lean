/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRowCutEndpointComplexes
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRowCutInteriorComplexes
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Tactic.SplitIfs
public import Lean.Elab.Tactic.Omega

/-!
# Projective resolutions of row-cut boundaries and homology

The interior columns use the given boundary and homology resolutions. The endpoint columns use
the cycle or opcycle resolutions, and omitted degrees use zero objects.

Transport along the comparison isomorphisms gives projective resolutions whose complexes and
augmentations are exactly those of the cut boundary or homology columns.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

private def storedBoundaryResolution (p : ℤ) : ProjectiveResolution (A.boundaries p) where
  complex := hBoundaries Q.bicomplex p
  projective n := by
    obtain ⟨R, h, _⟩ := Q.boundaries_resolution p
    rw [← h]
    exact R.projective n
  π := Q.boundariesAug p
  quasiIso := Q.quasiIso_boundariesAug p

private def storedHomologyResolution (p : ℤ) : ProjectiveResolution (A.homology p) where
  complex := hHomologyCx Q.bicomplex p
  projective n := by
    obtain ⟨R, h, _⟩ := Q.homology_resolution p
    rw [← h]
    exact R.projective n
  π := Q.homologyAug p
  quasiIso := Q.quasiIso_homologyAug p

private def transportResolution {X Y : C} (R : ProjectiveResolution Y)
    (K : ChainComplex C ℕ) (α : K ⟶ (ChainComplex.single₀ C).obj X)
    (eK : K ≅ R.complex) (eX : X ≅ Y)
    (h : α ≫ (ChainComplex.single₀ C).map eX.hom = eK.hom ≫ R.π) :
    ProjectiveResolution X where
  complex := K
  projective n := Projective.of_iso (HomologicalComplex.Hom.isoApp eK n).symm (R.projective n)
  π := α
  quasiIso := by
    let s := (ChainComplex.single₀ C).map eX.hom
    letI : IsIso s := inferInstance
    haveI : QuasiIso (α ≫ s) := by
      change QuasiIso (α ≫ (ChainComplex.single₀ C).map eX.hom)
      rw [h]
      infer_instance
    exact quasiIso_of_comp_right α s

private def zeroResolution {X : C} (K : ChainComplex C ℕ)
    (α : K ⟶ (ChainComplex.single₀ C).obj X)
    (hK : ∀ n : ℕ, IsZero (K.X n)) (hX : IsZero X) : ProjectiveResolution X where
  complex := K
  projective n := (hK n).projective
  π := α
  quasiIso := by
    have hzero : IsZero K := by
      apply (IsZero.iff_id_eq_zero _).2
      ext n
      exact (hK n).eq_of_src _ _
    letI : IsIso α := hzero.isIso ((ChainComplex.single₀ C).map_isZero hX) α
    infer_instance

private theorem inverseAugmentationSquare {X Y : C} {K L : ChainComplex C ℕ}
    (eK : K ≅ L) (eX : X ≅ Y)
    (α : K ⟶ (ChainComplex.single₀ C).obj X)
    (β : L ⟶ (ChainComplex.single₀ C).obj Y)
    (h : eK.hom ≫ β = α ≫ (ChainComplex.single₀ C).map eX.hom) :
    β ≫ (ChainComplex.single₀ C).map eX.inv = eK.inv ≫ α := by
  apply (cancel_epi eK.hom).1
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    Functor.map_id, Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private theorem upperRetained (b p : ℤ) (hp : p ≤ b) :
    ∃ i : ℕ, (ComplexShape.embeddingUpIntLE b).op.f i = p := by
  refine ⟨(b - p).toNat, ?_⟩
  change b - ((b - p).toNat : ℤ) = p
  rw [Int.toNat_of_nonneg (by omega)]
  omega

private theorem lowerRetained (a p : ℤ) (hp : a ≤ p) :
    ∃ i : ℕ, (ComplexShape.embeddingUpIntGE a).op.f i = p := by
  refine ⟨(p - a).toNat, ?_⟩
  change a + ((p - a).toNat : ℤ) = p
  rw [Int.toNat_of_nonneg (by omega)]
  omega

private theorem down_prev_eq (p : ℤ) : (ComplexShape.down ℤ).prev p = p + 1 :=
  (ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel (p + 1) p from rfl)

private theorem down_next_eq (p : ℤ) : (ComplexShape.down ℤ).next p = p - 1 :=
  (ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel p (p - 1) from by
    change p - 1 + 1 = p
    omega)

/-- The upper-cut homology complex is a projective resolution of the cut homology object. -/
def upperRowCutHomologyResolution (b p : ℤ) :
    ProjectiveResolution ((A.stupidTrunc (ComplexShape.embeddingUpIntLE b).op).homology p) := by
  let e := (ComplexShape.embeddingUpIntLE b).op
  let K := hHomologyCx (Q.rowCutBicomplex e) p
  let α := Q.rowCutHomologyAugmentation e p
  exact if hp : p < b then by
    let i := Classical.choose (upperRetained b p (by omega))
    have hi : e.f i = p := Classical.choose_spec (upperRetained b p (by omega))
    let j := Classical.choose (upperRetained b (p + 1) (by omega))
    have hj : e.f j = (ComplexShape.down ℤ).prev p := by
      rw [down_prev_eq]
      exact Classical.choose_spec (upperRetained b (p + 1) (by omega))
    letI := A.isIso_homologyMap_ιStupidTrunc e hi hj
    let eK := Q.rowCutHomologyInclusionIso e hi hj
    let eX := asIso (homologyMap (A.ιStupidTrunc e) p)
    exact transportResolution (Q.storedHomologyResolution p) K α eK eX
      (Q.rowCutHomologyInclusionMap_augmentation e p).symm
  else if hpb : p = b then by
    subst p
    have hi : e.f 0 = b := by change b - (0 : ℤ) = b; omega
    have hprev : ∀ j : ℕ, e.f j ≠ (ComplexShape.down ℤ).prev b := by
      intro j hj
      rw [down_prev_eq] at hj
      change b - (j : ℤ) = b + 1 at hj
      omega
    exact transportResolution (Q.cyclesResolution b) K α
      (Q.rowCutHomologyCyclesIso e hi hprev)
      (A.stupidTruncHomologyCyclesIso e hi hprev)
      (Q.rowCutHomologyCyclesIso_augmentation e hi hprev)
  else by
    have hnot : ∀ j : ℕ, e.f j ≠ p := by
      intro j hj
      change b - (j : ℤ) = p at hj
      omega
    exact zeroResolution K α
      (fun n => (HomologicalComplex.eval C (.down ℕ) n).map_isZero
        (Q.rowCutHomologyComplex_isZero_of_notMem e p hnot))
      (ShortComplex.isZero_homology_of_isZero_X₂ ((A.stupidTrunc e).sc p)
        (A.isZero_stupidTrunc_X e p hnot))
/-- The transported upper-cut homology resolution has the cut complex and its specified
augmentation. -/
theorem upperRowCutHomologyResolution_data (b p : ℤ) :
    ∃ h : (Q.upperRowCutHomologyResolution b p).complex =
        hHomologyCx (Q.rowCutBicomplex (ComplexShape.embeddingUpIntLE b).op) p,
      h ▸ (Q.upperRowCutHomologyResolution b p).π =
        Q.rowCutHomologyAugmentation (ComplexShape.embeddingUpIntLE b).op p := by
  classical
  unfold upperRowCutHomologyResolution
  split_ifs with hp hpb
  · exact ⟨rfl, rfl⟩
  · subst p
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The upper-cut boundary resolution uses the given interior resolution and the zero
incoming-endpoint complex. -/
def upperRowCutBoundaryResolution (b p : ℤ) :
    ProjectiveResolution ((A.stupidTrunc (ComplexShape.embeddingUpIntLE b).op).boundaries p) := by
  let e := (ComplexShape.embeddingUpIntLE b).op
  let K := hBoundaries (Q.rowCutBicomplex e) p
  let α := Q.rowCutBoundariesAugmentation e p
  exact if hp : p < b then by
    let i := Classical.choose (upperRetained b p (by omega))
    have hi : e.f i = p := Classical.choose_spec (upperRetained b p (by omega))
    let j := Classical.choose (upperRetained b (p + 1) (by omega))
    have hj : e.f j = (ComplexShape.down ℤ).prev p := by
      rw [down_prev_eq]
      exact Classical.choose_spec (upperRetained b (p + 1) (by omega))
    letI := A.isIso_ιStupidTrunc_f e hi
    letI := A.isIso_ιStupidTrunc_f e hj
    letI := isIso_boundariesMap_of_isIso_components (A.ιStupidTrunc e) p
    exact transportResolution (Q.storedBoundaryResolution p) K α
      (Q.rowCutBoundaryInclusionIso e hi hj) (asIso (boundariesMap (A.ιStupidTrunc e) p))
      (Q.rowCutBoundaryInclusionMap_augmentation e p).symm
  else if hpb : p = b then by
    subst p
    have hprev : ∀ j : ℕ, e.f j ≠ (ComplexShape.down ℤ).prev b := by
      intro j hj
      rw [down_prev_eq] at hj
      change b - (j : ℤ) = b + 1 at hj
      omega
    exact zeroResolution K α
      (fun n => (HomologicalComplex.eval C (.down ℕ) n).map_isZero
        (Q.rowCutBoundaryComplex_isZero_of_prev_notMem e b hprev))
      (A.isZero_boundaries_stupidTrunc_of_prev_notMem e b hprev)
  else by
    have hnot : ∀ j : ℕ, e.f j ≠ p := by
      intro j hj
      change b - (j : ℤ) = p at hj
      omega
    exact zeroResolution K α
      (fun n => (HomologicalComplex.eval C (.down ℕ) n).map_isZero
        (Q.rowCutBoundaryComplex_isZero_of_notMem e p hnot))
      (isZero_boundaries_of_isZero_X (A.stupidTrunc e) p (A.isZero_stupidTrunc_X e p hnot))
/-- The lower-cut boundary resolution uses the given boundary resolution in every retained
degree. -/
def lowerRowCutBoundaryResolution (a p : ℤ) :
    ProjectiveResolution ((A.stupidTrunc (ComplexShape.embeddingUpIntGE a).op).boundaries p) := by
  let e := (ComplexShape.embeddingUpIntGE a).op
  let K := hBoundaries (Q.rowCutBicomplex e) p
  let α := Q.rowCutBoundariesAugmentation e p
  exact if hp : a ≤ p then by
    let i := Classical.choose (lowerRetained a p hp)
    have hi : e.f i = p := Classical.choose_spec (lowerRetained a p hp)
    let j := Classical.choose (lowerRetained a (p + 1) (by omega))
    have hj : e.f j = (ComplexShape.down ℤ).prev p := by
      rw [down_prev_eq]
      exact Classical.choose_spec (lowerRetained a (p + 1) (by omega))
    letI := A.isIso_πStupidTrunc_f e hi
    letI := A.isIso_πStupidTrunc_f e hj
    letI := isIso_boundariesMap_of_isIso_components (A.πStupidTrunc e) p
    let eK := Q.rowCutBoundaryProjectionIso e hi hj
    let eX := asIso (boundariesMap (A.πStupidTrunc e) p)
    exact transportResolution (Q.storedBoundaryResolution p) K α eK.symm eX.symm
      (inverseAugmentationSquare eK eX (Q.boundariesAug p) α
        (Q.rowCutBoundaryProjectionMap_augmentation e p))
  else by
    have hnot : ∀ j : ℕ, e.f j ≠ p := by
      intro j hj
      change a + (j : ℤ) = p at hj
      omega
    exact zeroResolution K α
      (fun n => (HomologicalComplex.eval C (.down ℕ) n).map_isZero
        (Q.rowCutBoundaryComplex_isZero_of_notMem e p hnot))
      (isZero_boundaries_of_isZero_X (A.stupidTrunc e) p (A.isZero_stupidTrunc_X e p hnot))
/-- The upper-cut boundary resolution has the cut complex and its specified augmentation,
including the zero endpoint. -/
theorem upperRowCutBoundaryResolution_data (b p : ℤ) :
    ∃ h : (Q.upperRowCutBoundaryResolution b p).complex =
        hBoundaries (Q.rowCutBicomplex (ComplexShape.embeddingUpIntLE b).op) p,
      h ▸ (Q.upperRowCutBoundaryResolution b p).π =
        Q.rowCutBoundariesAugmentation (ComplexShape.embeddingUpIntLE b).op p := by
  classical
  unfold upperRowCutBoundaryResolution
  split_ifs with hp hpb
  · exact ⟨rfl, rfl⟩
  · subst p
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The lower-cut boundary resolution has the cut complex and its specified augmentation. -/
theorem lowerRowCutBoundaryResolution_data (a p : ℤ) :
    ∃ h : (Q.lowerRowCutBoundaryResolution a p).complex =
        hBoundaries (Q.rowCutBicomplex (ComplexShape.embeddingUpIntGE a).op) p,
      h ▸ (Q.lowerRowCutBoundaryResolution a p).π =
        Q.rowCutBoundariesAugmentation (ComplexShape.embeddingUpIntGE a).op p := by
  classical
  unfold lowerRowCutBoundaryResolution
  split_ifs with hp
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The lower-cut homology resolution uses the interior homology resolution and the opcycle
endpoint resolution. -/
def lowerRowCutHomologyResolution (a p : ℤ) :
    ProjectiveResolution ((A.stupidTrunc (ComplexShape.embeddingUpIntGE a).op).homology p) := by
  let e := (ComplexShape.embeddingUpIntGE a).op
  let K := hHomologyCx (Q.rowCutBicomplex e) p
  let α := Q.rowCutHomologyAugmentation e p
  exact if hp : a < p then by
    let i := Classical.choose (lowerRetained a p (by omega))
    have hi : e.f i = p := Classical.choose_spec (lowerRetained a p (by omega))
    let j := Classical.choose (lowerRetained a (p - 1) (by omega))
    have hj : e.f j = (ComplexShape.down ℤ).next p := by
      rw [down_next_eq]
      exact Classical.choose_spec (lowerRetained a (p - 1) (by omega))
    letI := A.isIso_homologyMap_πStupidTrunc e hi hj
    let eK := Q.rowCutHomologyProjectionIso e hi hj
    let eX := asIso (homologyMap (A.πStupidTrunc e) p)
    exact transportResolution (Q.storedHomologyResolution p) K α eK.symm eX.symm
      (inverseAugmentationSquare eK eX (Q.homologyAug p) α
        (Q.rowCutHomologyProjectionMap_augmentation e p))
  else if hpa : p = a then by
    subst p
    have hi : e.f 0 = a := by change a + (0 : ℤ) = a; omega
    have hnext : ∀ j : ℕ, e.f j ≠ (ComplexShape.down ℤ).next a := by
      intro j hj
      rw [down_next_eq] at hj
      change a + (j : ℤ) = a - 1 at hj
      omega
    exact transportResolution (Q.opcyclesResolution a) K α
      (Q.rowCutHomologyOpcyclesIso e hi hnext)
      (A.stupidTruncHomologyOpcyclesIso e hi hnext)
      (Q.rowCutHomologyOpcyclesIso_augmentation e hi hnext)
  else by
    have hnot : ∀ j : ℕ, e.f j ≠ p := by
      intro j hj
      change a + (j : ℤ) = p at hj
      omega
    exact zeroResolution K α
      (fun n => (HomologicalComplex.eval C (.down ℕ) n).map_isZero
        (Q.rowCutHomologyComplex_isZero_of_notMem e p hnot))
      (ShortComplex.isZero_homology_of_isZero_X₂ ((A.stupidTrunc e).sc p)
        (A.isZero_stupidTrunc_X e p hnot))
/-- The lower-cut homology resolution has the cut complex and its specified augmentation,
including the opcycle endpoint. -/
theorem lowerRowCutHomologyResolution_data (a p : ℤ) :
    ∃ h : (Q.lowerRowCutHomologyResolution a p).complex =
        hHomologyCx (Q.rowCutBicomplex (ComplexShape.embeddingUpIntGE a).op) p,
      h ▸ (Q.lowerRowCutHomologyResolution a p).π =
        Q.rowCutHomologyAugmentation (ComplexShape.embeddingUpIntGE a).op p := by
  classical
  unfold lowerRowCutHomologyResolution
  split_ifs with hp hpa
  · exact ⟨rfl, rfl⟩
  · subst p
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

end CategoryTheory.CartanEilenbergResolutionInt
