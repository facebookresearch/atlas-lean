/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.RingTheory.FiniteLength

/-!
# Finite length of module homology

For a short complex of modules, homology is a quotient of its cycle submodule. Thus finite
length of the middle module implies finite length of homology. The scalar and module carrier
universes are independent, and the scalar ring need not be commutative.
-/

public section

set_option autoImplicit false

open CategoryTheory

universe u v

namespace CategoryTheory.ShortComplex

/-- Over any ring R, a short complex of modules in an independent carrier universe has
finite-length homology whenever its middle module has finite length. No exactness of the
short complex is assumed. -/
theorem isFiniteLength_homology {R : Type u} [Ring R]
    (S : ShortComplex (ModuleCat.{v} R)) (h : IsFiniteLength R S.X₂) :
    IsFiniteLength R S.homology := by
  have hcycles : IsFiniteLength R S.cycles :=
    h.of_injective (f := S.iCycles.hom)
      ((ModuleCat.mono_iff_injective S.iCycles).mp inferInstance)
  exact hcycles.of_surjective (f := S.homologyπ.hom)
    ((ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance)

end CategoryTheory.ShortComplex
