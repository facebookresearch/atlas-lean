/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexCoefficientComparisonIso
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive functors and specified finite-fiber totals

Additive functors preserve the finite diagonal coproducts of a total.
These coproducts define the mapped total through graded-object preservation.
The canonical coefficient comparison and the finite total-comparison
isomorphism have inverse maps on the original summand inclusions.
The hypotheses are the original total, additivity and finite total fibers.
Finite fibers describe the chosen shapes and their diagonal index families.
The total complexes use the corresponding diagonal coproducts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w₁ w₂ w

namespace HomologicalComplex₂.CoefficientTotal

variable {C : Type u} [Category.{v} C] [Preadditive C]
    {D : Type u'} [Category.{v'} D] [Preadditive D]
    (Φ : C ⥤ D) [Φ.Additive]
    {I₁ : Type w₁} {I₂ : Type w₂} {J : Type w}
    {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
    [TotalComplexShape c₁ c₂ c] [DecidableEq J] [FiniteTotalFibers c₁ c₂ c]
    (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c]

/-- Additive functors preserve each finite diagonal coproduct. -/
theorem preserves_actual_finiteTotalFamily (j : J) :
    PreservesColimit (Discrete.functor
      (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) j)) Φ := by
  letI : Finite (TotalFiber c₁ c₂ c j) := inferInstance
  infer_instance

/-- Finite fibers and the original total determine the mapped total. -/
theorem hasTotalMapped_of_finiteFibers : (mapBicomplex Φ K).HasTotal c := by
  letI : ∀ j : J, PreservesColimit (Discrete.functor
      (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) j)) Φ :=
    preserves_actual_finiteTotalFamily Φ c K
  exact CategoryTheory.GradedObject.hasMap_of_preserves Φ K.toGradedObject
    (ComplexShape.π c₁ c₂ c)

/-- The canonical comparison is invertible with only the original total as an input. -/
theorem comparison_isIso_from_originalFiniteTotal :
    letI : (mapBicomplex Φ K).HasTotal c := hasTotalMapped_of_finiteFibers Φ c K
    IsIso (comparison Φ c K) := by
  letI : (mapBicomplex Φ K).HasTotal c := hasTotalMapped_of_finiteFibers Φ c K
  exact comparison_isIso_of_finiteFibers Φ c K

end HomologicalComplex₂.CoefficientTotal
