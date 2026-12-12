/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeFiltration

@[expose] public section

open CategoryTheory Opposite
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeFiltration
open WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

universe u

variable {k : Type u} [CommRing k] {A : MathlibExt.Algebra.Homology.DGAlgebra k}
  (M : HochschildMixedModel A) (C : PolynomialCyclicModel M)

/-- The filtered object of the construction is the complex of `C`. -/
example : (dg_cyclic_hodge_filtration k A M C).filtered.X = C.complex := rfl

/-- The step at the index `p` is the Hodge submodule `F_{-p}` in every degree. -/
example (p r : ℤ) :
    ((dg_cyclic_hodge_filtration k A M C).filtered.filtration.obj (op p)).X r =
      ModuleCat.of k (hodgeSubmodule M r (-p)) :=
  rfl

/-- A coefficient `x u^{-i}` with `i ≤ j` lies in `F_j`. -/
example (r j : ℤ) (i : ℕ) (hi : (i : ℤ) ≤ j) (x : CyclicSummand M r i) :
    includeCoefficient M r i x ∈ hodgeSubmodule M r j :=
  includeCoefficient_mem_hodgeSubmodule M r j i hi x

/-- The cyclic differential keeps each Hodge step. -/
example (r j : ℤ) (x : CyclicValues M r) (hx : x ∈ hodgeSubmodule M r j) :
    cyclicDifferential M r x ∈ hodgeSubmodule M (r + 1) j :=
  cyclicDifferential_mem_hodgeSubmodule M r j hx

/-- The steps increase with `j`. -/
example (r : ℤ) : hodgeSubmodule M r 0 ≤ hodgeSubmodule M r 1 :=
  hodgeSubmodule_mono M r (by norm_num)
