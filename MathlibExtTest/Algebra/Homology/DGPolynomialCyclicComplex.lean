/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DGPolynomialCyclicComplex

@[expose] public section

open CategoryTheory
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open MathlibExt.Algebra.Homology.DGPolynomialCyclicComplex
open WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

universe u

variable {k : Type u} [CommRing k] {A : MathlibExt.Algebra.Homology.DGAlgebra k}
  (M : HochschildMixedModel A)

/-- The differential of the constructed complex is the cyclic differential `b + uB`. -/
example (r : ℤ) :
    (dg_polynomial_cyclic_complex k A M).complex.d r (r + 1) =
      ModuleCat.ofHom (cyclicDifferential M r) :=
  polynomialCyclicComplex_d M r

/-- Its terms are the polynomial cyclic values. -/
example (r : ℤ) :
    (dg_polynomial_cyclic_complex k A M).complex.X r = ModuleCat.of k (CyclicValues M r) :=
  rfl

/-- On the coefficient of `u^0` the differential is `b` alone. -/
example (r : ℤ) (x : CyclicSummand M r 0) :
    cyclicDifferential M r (includeCoefficient M r 0 x) = internalBlock M r 0 x := by
  rw [cyclicDifferential_includeCoefficient, connesBlock_zero_apply, add_zero]

/-- The differential squares to zero. -/
example (r : ℤ) :
    (dg_polynomial_cyclic_complex k A M).complex.d r (r + 1) ≫
      (dg_polynomial_cyclic_complex k A M).complex.d (r + 1) (r + 1 + 1) = 0 :=
  HomologicalComplex.d_comp_d _ _ _ _
