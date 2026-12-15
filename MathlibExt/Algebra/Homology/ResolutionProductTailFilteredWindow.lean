/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailFilteredTransport
public import MathlibExt.CategoryTheory.Filtration.ZeroSourceGradedPiece

/-!
# Original finite image windows and their canonical total readers

The native graded piece of the actual image-filtration map from cutoff
`q` to cutoff `p` is an original finite image window. Once `q > n - b`,
the earned zero upper image makes its quotient projection invertible.
The window then reads the original image at `p`; for `p ≤ 0`, negative
resolution support gives the same original total homology.

All quotient cutoffs retain their original projections and compose.
The canonical finite readers commute with both cutoffs and arbitrary
tail-to-total coefficient squares. No spectral-page or convergence
comparison is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open HomologicalComplex₂.ResolutionProductTailCommonBoundary

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- A larger original image window projects to its actual smaller cutoff. -/
def originalTailFilteredWindowCutoff (p q q' n : ℤ) (hpq : p ≤ q) (hqq' : q ≤ q') :
    FilteredObject.gradedPiece (homOfLE (hpq.trans hqq')).op
        (originalTailHomologyFilteredObject M n) ⟶
      FilteredObject.gradedPiece (homOfLE hpq).op (originalTailHomologyFilteredObject M n) :=
  FilteredObject.gradedPieceCutoff (homOfLE hpq).op (homOfLE hqq').op
    (originalTailHomologyFilteredObject M n)

/-- The original finite cutoff keeps the quotient of its unchanged lower image. -/
@[reassoc]
theorem originalTailFilteredWindowCutoff_π (p q q' n : ℤ) (hpq : p ≤ q) (hqq' : q ≤ q') :
    cokernel.π ((originalTailHomologyFilteredObject M n).filtration.diagram.map
        (homOfLE (hpq.trans hqq')).op) ≫ originalTailFilteredWindowCutoff M p q q' n hpq hqq' =
      cokernel.π ((originalTailHomologyFilteredObject M n).filtration.diagram.map
        (homOfLE hpq).op) :=
  FilteredObject.gradedPieceCutoff_π (homOfLE hpq).op (homOfLE hqq').op _

/-- An unchanged cutoff gives the identity on the same original image window. -/
theorem originalTailFilteredWindowCutoff_id (p q n : ℤ) (hpq : p ≤ q) :
    originalTailFilteredWindowCutoff M p q q n hpq (le_refl q) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π ((originalTailHomologyFilteredObject M n).filtration.diagram.map
    (homOfLE hpq).op))).1
  rw [originalTailFilteredWindowCutoff_π, Category.comp_id]

/-- Original finite quotient cutoffs retain composition. -/
theorem originalTailFilteredWindowCutoff_comp (p q q' q'' n : ℤ)
    (hpq : p ≤ q) (hqq' : q ≤ q') (hq'q'' : q' ≤ q'') :
    originalTailFilteredWindowCutoff M p q' q'' n (hpq.trans hqq') hq'q'' ≫
        originalTailFilteredWindowCutoff M p q q' n hpq hqq' =
      originalTailFilteredWindowCutoff M p q q'' n hpq (hqq'.trans hq'q'') := by
  apply (cancel_epi (cokernel.π ((originalTailHomologyFilteredObject M n).filtration.diagram.map
    (homOfLE (hpq.trans (hqq'.trans hq'q''))).op))).1
  simp only [Category.assoc, originalTailFilteredWindowCutoff_π_assoc,
    originalTailFilteredWindowCutoff_π]

section Endpoints

variable [HasCountableProducts C] [LocallySmall.{v} C] [WellPowered.{v} C]
    [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
    (b : ℤ) (hbelow : ∀ i r : ℤ, i < b → IsZero ((M.X i).X r))

/-- An earned zero upper image identifies the actual finite window with its original lower image. -/
def originalTailFilteredWindowImageIso (p q n : ℤ) (hpq : p ≤ q) (hq : n - b < q) :
    FilteredObject.gradedPiece (homOfLE hpq).op (originalTailHomologyFilteredObject M n) ≅
      imagePiece M p n :=
  FilteredObject.zeroSourceGradedPieceIso (homOfLE hpq).op (originalTailHomologyFilteredObject M n)
    (originalTailHomologyFilteredObject_upper_isZero M b hbelow q n hq)

/-- The canonical finite-image reader preserves the original quotient projection. -/
@[reassoc]
theorem originalTailFilteredWindowImageIso_π (p q n : ℤ) (hpq : p ≤ q) (hq : n - b < q) :
    cokernel.π ((originalTailHomologyFilteredObject M n).filtration.diagram.map (homOfLE hpq).op) ≫
        (originalTailFilteredWindowImageIso M b hbelow p q n hpq hq).hom = 𝟙 (imagePiece M p n) :=
  FilteredObject.zeroSourceGradedPieceIso_π (homOfLE hpq).op _ _

/-- All sufficiently high actual cutoffs have the same canonical original image reader. -/
theorem originalTailFilteredWindowImageIso_cutoff (p q q' n : ℤ) (hpq : p ≤ q)
    (hqq' : q ≤ q') (hq : n - b < q) (hq' : n - b < q') :
    originalTailFilteredWindowCutoff M p q q' n hpq hqq' ≫
        (originalTailFilteredWindowImageIso M b hbelow p q n hpq hq).hom =
      (originalTailFilteredWindowImageIso M b hbelow p q' n (hpq.trans hqq') hq').hom :=
  FilteredObject.zeroSourceGradedPieceIso_cutoff (homOfLE hpq).op (homOfLE hqq').op _ _ _

variable (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

/-- Actual lower and negative support give the finite-window edge to original total homology. -/
def originalTailFilteredWindowTotalIso (p q n : ℤ) (hpq : p ≤ q) (hp : p ≤ 0)
    (hq : n - b < q) :
    FilteredObject.gradedPiece (homOfLE hpq).op (originalTailHomologyFilteredObject M n) ≅
      M.dualResolutionTotal.homology n := by
  letI : IsIso ((originalTailHomologyFilteredObject M n).filtration.ι.app (op p)) := by
    change IsIso (originalTailHomologyFilteredObjectLowerIso M hneg p n hp).hom
    infer_instance
  exact FilteredObject.zeroSourceUnderlyingGradeIso (homOfLE hpq).op
    (originalTailHomologyFilteredObject M n)
    (originalTailHomologyFilteredObject_upper_isZero M b hbelow q n hq)

/-- The finite total edge retains the original lower-image inclusion into total homology. -/
@[reassoc]
theorem originalTailFilteredWindowTotalIso_π (p q n : ℤ) (hpq : p ≤ q) (hp : p ≤ 0)
    (hq : n - b < q) :
    cokernel.π ((originalTailHomologyFilteredObject M n).filtration.diagram.map (homOfLE hpq).op) ≫
      (originalTailFilteredWindowTotalIso M b hbelow hneg p q n hpq hp hq).hom =
        image.ι (toTotal M p n) := by
  letI : IsIso ((originalTailHomologyFilteredObject M n).filtration.ι.app (op p)) := by
    change IsIso (originalTailHomologyFilteredObjectLowerIso M hneg p n hp).hom
    infer_instance
  exact FilteredObject.zeroSourceUnderlyingGradeIso_π (homOfLE hpq).op _ _

/-- Increasing the actual finite cutoff preserves the same original total edge. -/
theorem originalTailFilteredWindowTotalIso_cutoff (p q q' n : ℤ) (hpq : p ≤ q)
    (hqq' : q ≤ q') (hp : p ≤ 0) (hq : n - b < q) (hq' : n - b < q') :
    originalTailFilteredWindowCutoff M p q q' n hpq hqq' ≫
        (originalTailFilteredWindowTotalIso M b hbelow hneg p q n hpq hp hq).hom =
      (originalTailFilteredWindowTotalIso M b hbelow hneg p q' n (hpq.trans hqq') hp hq').hom := by
  apply (cancel_epi (cokernel.π ((originalTailHomologyFilteredObject M n).filtration.diagram.map
    (homOfLE (hpq.trans hqq')).op))).1
  simp only [Category.assoc, originalTailFilteredWindowCutoff_π_assoc,
    originalTailFilteredWindowTotalIso_π]

end Endpoints

section Coefficients

variable (N : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [N.HasTotal (.down ℤ)]
    (τ : M.dualResolutionTailDecreasingFunctor ⟶ N.dualResolutionTailDecreasingFunctor)
    (t : M.dualResolutionTotal ⟶ N.dualResolutionTotal)
    (ht : ∀ p : ℤ, τ.app (op p) ≫ N.dualResolutionTailInclusion p =
      M.dualResolutionTailInclusion p ≫ t)

/-- Arbitrary original tail-to-total coefficients commute with every actual finite cutoff. -/
theorem originalTailFilteredWindowCutoff_coefficient (p q q' n : ℤ) (hpq : p ≤ q)
    (hqq' : q ≤ q') :
    FilteredObject.gradedPieceMap (homOfLE (hpq.trans hqq')).op
        (originalTailFilteredCoefficient M N τ t ht n) ≫
      originalTailFilteredWindowCutoff N p q q' n hpq hqq' =
        originalTailFilteredWindowCutoff M p q q' n hpq hqq' ≫
          FilteredObject.gradedPieceMap (homOfLE hpq).op
            (originalTailFilteredCoefficient M N τ t ht n) :=
  FilteredObject.gradedPieceCutoff_coefficient (homOfLE hpq).op (homOfLE hqq').op _

variable [HasCountableProducts C] [LocallySmall.{v} C] [WellPowered.{v} C]
    [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
    (b : ℤ) (belowM : ∀ i r : ℤ, i < b → IsZero ((M.X i).X r))
    (belowN : ∀ i r : ℤ, i < b → IsZero ((N.X i).X r))

/-- The canonical original finite-image window reader preserves the actual image coefficient. -/
theorem originalTailFilteredWindowImageIso_coefficient (p q n : ℤ) (hpq : p ≤ q)
    (hq : n - b < q) :
    FilteredObject.gradedPieceMap (homOfLE hpq).op (originalTailFilteredCoefficient M N τ t ht n) ≫
        (originalTailFilteredWindowImageIso N b belowN p q n hpq hq).hom =
      (originalTailFilteredWindowImageIso M b belowM p q n hpq hq).hom ≫
        originalTailImageCoefficient M N τ t ht p n :=
  FilteredObject.zeroSourceGradedPieceIso_coefficient (homOfLE hpq).op _ _ _

variable (hM : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))
    (hN : ∀ i r : ℤ, r < 0 → IsZero ((N.X i).X r))

/-- The earned finite-window total edge preserves the original total-homology coefficient. -/
theorem originalTailFilteredWindowTotalIso_coefficient (p q n : ℤ) (hpq : p ≤ q)
    (hp : p ≤ 0) (hq : n - b < q) :
    FilteredObject.gradedPieceMap (homOfLE hpq).op (originalTailFilteredCoefficient M N τ t ht n) ≫
        (originalTailFilteredWindowTotalIso N b belowN hN p q n hpq hp hq).hom =
      (originalTailFilteredWindowTotalIso M b belowM hM p q n hpq hp hq).hom ≫ homologyMap t n := by
  letI : IsIso ((originalTailHomologyFilteredObject M n).filtration.ι.app (op p)) := by
    change IsIso (originalTailHomologyFilteredObjectLowerIso M hM p n hp).hom
    infer_instance
  letI : IsIso ((originalTailHomologyFilteredObject N n).filtration.ι.app (op p)) := by
    change IsIso (originalTailHomologyFilteredObjectLowerIso N hN p n hp).hom
    infer_instance
  exact FilteredObject.zeroSourceUnderlyingGradeIso_coefficient (homOfLE hpq).op _ _ _

end Coefficients

end HomologicalComplex₂
