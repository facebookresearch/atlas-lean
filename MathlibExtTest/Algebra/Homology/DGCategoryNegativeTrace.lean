/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryNegativeTrace

/-!
# Tests for the completed negative-cyclic model of a DG category's mixed trace
-/

@[expose] public section

namespace MathlibExtTest.Algebra.Homology.DGCategoryNegativeTrace

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable {k : Type u} [Field k] {C : DGCat k} (M : TraceMixedModel C)

/-- The degree `n` term is the product of the trace terms of degrees `n - 2 i`. -/
example (n : ℤ) : (dg_category_negative_trace k C M).complex.X n = term (mixedTrace M) 0 n :=
  rfl

/-- The comparison with the product terms is the identity. -/
example (n : ℤ) : (dg_category_negative_trace k C M).termIso n = Iso.refl _ :=
  rfl

/-- The differential is the product differential `d + u ε`. -/
example (n : ℤ) :
    (dg_category_negative_trace k C M).complex.d n (n + 1) = differential (mixedTrace M) 0 n :=
  CochainComplex.of_d _ _ n

/-- The product differential squares to zero. -/
example (n : ℤ) :
    differential (mixedTrace M) 0 n ≫ differential (mixedTrace M) 0 (n + 1) = 0 :=
  MathlibExt.Algebra.Homology.DGCategoryNegativeTrace.differential_comp_differential M n

end MathlibExtTest.Algebra.Homology.DGCategoryNegativeTrace
