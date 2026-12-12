/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DGCyclicAssociatedGraded

@[expose] public section

open CategoryTheory
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open MathlibExt.Algebra.Homology.DGCyclicAssociatedGraded
open WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

universe u

variable {k : Type u} [CommRing k] {A : MathlibExt.Algebra.Homology.DGAlgebra k}
  {M : HochschildMixedModel A} {C : PolynomialCyclicModel M} (H : HodgeFiltrationModel C)

/-- The comparison map is the descent of the `u^{-j}` coefficient through the mapping cone. -/
example (j : ℕ) : (dg_cyclic_associated_graded_comparison k A M C H j).map =
    CochainComplex.mappingCone.descShortComplex (gradedShortComplex H j) :=
  rfl

/-- The `u^{-j}` coefficient vanishes on the previous step. -/
example (j : ℕ) (r : ℤ) :
    (consecutiveInclusion H j).f r ≫ coefficientProjection H j r = 0 :=
  consecutiveInclusion_coefficientProjection H j r

/-- The `u^{-j}` coefficient is onto in every degree. -/
example (j : ℕ) (r : ℤ) : Function.Surjective (coefficientProjection H j r).hom :=
  coefficientProjection_surjective H j r

/-- The comparison is a quasi-isomorphism. -/
example (j : ℕ) : QuasiIso (dg_cyclic_associated_graded_comparison k A M C H j).map :=
  (dg_cyclic_associated_graded_comparison k A M C H j).quasiIso
