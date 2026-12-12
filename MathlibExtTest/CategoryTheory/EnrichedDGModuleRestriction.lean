/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.EnrichedDGModuleRestriction
import Batteries.Tactic.Lint

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels

universe u

variable {k : Type u} [CommRing k] {C D E : DGCat k}

-- Identity restriction evaluates a transformation of any degree at the original object.
example {M N : RightModule k C} (n : ℤ) (a : DGHom k n M N) (x : Cᵒᵖ) :
    DGFunctor.dgApp k n x ((enriched_dg_module_restriction k C C (𝟙 C)).functor.dgMap n a) =
      DGFunctor.dgApp k n x a :=
  eq_of_heq ((enriched_dg_module_restriction k C C (𝟙 C)).component_eq M N n a x)

-- Two restrictions evaluate at the composite image, including in nonzero degrees.
example (f : C ⟶ D) (g : D ⟶ E) {M N : RightModule k E} (n : ℤ) (a : DGHom k n M N)
    (x : Cᵒᵖ) :
    let R := enriched_dg_module_restriction k C D f
    let S := enriched_dg_module_restriction k D E g
    DGFunctor.dgApp k n x (R.functor.dgMap n (S.functor.dgMap n a)) =
      DGFunctor.dgApp k n (op (g.obj (f.obj x.unop))) a := by
  intro R S
  exact (eq_of_heq (R.component_eq _ _ n (S.functor.dgMap n a) x)).trans
    (eq_of_heq (S.component_eq M N n a (op (f.obj x.unop))))

#print axioms enriched_dg_module_restriction
#lint only unusedArguments in MathlibExt.CategoryTheory.EnrichedDGModuleRestriction
