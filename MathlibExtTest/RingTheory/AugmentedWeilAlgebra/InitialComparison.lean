/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
The initial comparison from the ordinary scalar algebra to the underlying augmented
initial algebra is invertible. Scalars can be read through the comparison and its
inverse by using the original chosen initial objects.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AugmentedWeilAlgebra

namespace AugmentedWeilInitialComparisonTest

private abbrev AW := AugmentedWeilAlgebra.{0} ℚ
private abbrev Ordinary := CommAlgCat.{0} ℚ
private abbrev F : AW ⥤ Ordinary := forgetToCommAlgCat
private abbrev W : AW := trivialScalar ℚ
private abbrev comparison := initialComparison F

private def ordinaryScalar : (⊥_ Ordinary) ≅ CommAlgCat.of ℚ ℚ :=
  initialIsoIsInitial (CommAlgCat.isInitialSelf (R := ℚ))
private def augmentedScalar : (⊥_ AW) ≅ W :=
  initialIsoIsInitial (scalarCoefficientIsInitial.{0} ℚ)
private def lower : F.obj W ≅ CommAlgCat.of ℚ ℚ :=
  CommAlgCat.isoMk (ULift.algEquiv : (F.obj W : Type) ≃ₐ[ℚ] ℚ)
private def comparisonIso : (⊥_ Ordinary) ≅ F.obj (⊥_ AW) :=
  ordinaryScalar.trans (lower.symm.trans (F.mapIso augmentedScalar).symm)

private theorem comparison_isIso : IsIso comparison := by
  have h : comparison = comparisonIso.hom := initial.hom_ext _ _
  rw [h]
  infer_instance

private def ordinaryInput : (⊥_ Ordinary : Ordinary) := ordinaryScalar.inv.hom (-3)
private def augmentedInput : (F.obj (⊥_ AW) : Type) :=
  (F.map augmentedScalar.inv).hom (ULift.up 7)

/-- The actual comparison takes the separately supplied ordinary input to scalar `−3`. -/
example : ((F.map augmentedScalar.hom).hom (comparison.hom ordinaryInput)).down = -3 := by
  have hx : ordinaryInput = algebraMap ℚ (⊥_ Ordinary : Ordinary) (-3) :=
    ordinaryScalar.inv.hom.commutes (-3)
  rw [hx, comparison.hom.commutes, (F.map augmentedScalar.hom).hom.commutes]
  rfl

/-- The actual inverse takes the independently supplied augmented input to scalar `7`. -/
example :
    letI := comparison_isIso
    ordinaryScalar.hom.hom ((inv comparison).hom augmentedInput) = 7 := by
  let := comparison_isIso
  have hx : augmentedInput = algebraMap ℚ (F.obj (⊥_ AW) : Type) 7 :=
    (F.map augmentedScalar.inv).hom.commutes 7
  rw [hx, (inv comparison).hom.commutes, ordinaryScalar.hom.hom.commutes]
  rfl

end AugmentedWeilInitialComparisonTest
