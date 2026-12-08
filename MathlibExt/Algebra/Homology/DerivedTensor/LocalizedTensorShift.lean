/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.LocalizedProjectiveComparison
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.CategoryTheory.Shift.Localization

/-!
# Native shift coherence of localized fixed-projective tensor

Native tensor-total commutation with integer shifts and native derived localization induce
shift compatibility for the full localized fixed-tensor functor. Native localization proves
its zero and addition coherence and the computation comparison commutes with shifts.
Actual fixed-complex maps, including the earned projective model comparisons, preserve this
shift structure. No additional shift/coherence certificate is an input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- Native localization transports the actual tensor-total shift structure and proves its
zero/addition coherence on all derived coefficient objects. -/
instance localizedTensorLeft_commShift (K : Complex R) [IsKFlat K] :
    (localizedTensorLeft K).CommShift ℤ :=
  Functor.commShiftOfLocalization DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) ℤ
    (tensorTotalLeft K ⋙ DerivedCategory.Q) (localizedTensorLeft K)

/-- The actual localization computation isomorphism respects the induced shift structure. -/
instance localizedTensorComputation_commShift (K : Complex R) [IsKFlat K] :
    NatTrans.CommShift (localizedTensorComputation K).hom ℤ :=
  NatTrans.commShift_iso_hom_of_localization DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) (A := ℤ)
    (tensorTotalLeft K ⋙ DerivedCategory.Q) (localizedTensorLeft K)

/-- The full-derived fixed-complex map preserves native shifts, including their tensor signs. -/
instance localizedTensorMap_commShift {K K' : Complex R} [IsKFlat K] [IsKFlat K']
    (f : K ⟶ K') : NatTrans.CommShift (localizedTensorMap f) ℤ := by
  dsimp only [localizedTensorMap]
  infer_instance

/-- Canonical comparison from actual projective augmentations respects the full-derived
shift structure, using the transported actual comparison homotopies. -/
instance localizedProjectiveComparison_commShift {K K' A : Complex R}
    [K.IsKProjective] [K'.IsKProjective] [IsKFlat K] [IsKFlat K']
    (q : K ⟶ A) [QuasiIso q] (r : K' ⟶ A) [QuasiIso r] :
    NatTrans.CommShift (localizedProjectiveComparison q r).hom ℤ := by
  change NatTrans.CommShift
    (localizedTensorMap (projectiveAugmentationHomotopyEquiv q r).hom) ℤ
  infer_instance

/-- Every derived coefficient morphism respects the localized tensor shift computation. -/
theorem localizedTensor_shift_naturality (K : Complex R) [IsKFlat K]
    {X Y : DerivedCategory (ModuleCat.{u} R)} (f : X ⟶ Y) (n : ℤ) :
    (localizedTensorLeft K).map (f⟦n⟧') ≫
        ((localizedTensorLeft K).commShiftIso n).hom.app Y =
      ((localizedTensorLeft K).commShiftIso n).hom.app X ≫
        ((localizedTensorLeft K).map f)⟦n⟧' :=
  ((localizedTensorLeft K).commShiftIso n).hom.naturality f

end ModuleCat.DerivedTensor
