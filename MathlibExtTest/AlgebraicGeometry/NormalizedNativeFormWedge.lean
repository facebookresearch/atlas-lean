/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.NormalizedNativeFormWedge
import Mathlib.Tactic.Linter.Lint
import MathlibExtTest.AlgebraicGeometry.SimplicialDeRhamModels

open CategoryTheory MonoidalCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
open scoped Simplicial TensorProduct

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Q : AlgebraReplacementFunctor k)
    (D : AffineDRSystem Q) (A : SAlg k)

-- The map is defined on the actual tensor product of cochain complexes.
noncomputable example : normalizedForms (D.forms A) 1 ⊗ normalizedForms (D.forms A) 1 ⟶
    normalizedForms (D.forms A) 2 := (normalized_native_form_wedge k Q D A).map

-- The degree-(1,1) component evaluates on the literal signed shuffle, before any
-- passage to homology or quotient by degenerate simplices.
example (z w : (normalizedForms (D.forms A) 1).X (-1)) :
    formCoefficient (D.forms A) 2 2
      ((HomologicalComplex.ιTensorObj _ _ (-1) (-1) (-2) (by decide) ≫
        (normalized_native_form_wedge k Q D A).map.f (-2)).hom (z ⊗ₜ[k] w)) =
      formWedgeShuffle (D.forms A) 1 1 (formCoefficient (D.forms A) 1 1 z)
        (formCoefficient (D.forms A) 1 1 w) :=
  (normalized_native_form_wedge k Q D A).normalized 1 1 z w

-- On the polynomial plane, the degreewise wedge is not the zero operation.
open MathlibExtTest.AlgebraicGeometry.SimplicialDeRhamModels in
example : termWedge (A := polynomialAlgebra) (op ⦋0⦌)
    (formGenerator polynomialAlgebra 1 _ ![1, MvPolynomial.X 0])
    (formGenerator polynomialAlgebra 1 _ ![1, MvPolynomial.X 1]) ≠ 0 := by
  rw [wedge_generators]
  intro h
  apply twoForm_ne_zero
  refine Eq.trans ?_ h
  symm
  change (1 * 1 : P) • exteriorPower.ιMulti P 2 (M := Ω[P⁄ℚ]) _ = twoForm
  rw [mul_one, one_smul]
  unfold twoForm
  apply congrArg (exteriorPower.ιMulti P 2 (M := Ω[P⁄ℚ]))
  funext i
  fin_cases i
  · exact (KaehlerDifferential.mvPolynomialBasis_apply ℚ (Fin 2) 0).symm
  · exact (KaehlerDifferential.mvPolynomialBasis_apply ℚ (Fin 2) 1).symm

#print axioms normalized_native_form_wedge

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.NormalizedNativeFormWedge
