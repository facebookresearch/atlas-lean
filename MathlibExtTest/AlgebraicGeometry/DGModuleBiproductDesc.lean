/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGModuleBiproductDesc

/-! Precomposing the biproduct descent with either inclusion recovers the corresponding map, and
the sum of module maps has the sum of the components. -/

open CategoryTheory CategoryTheory.Limits MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

example {k : Type*} [Field k] (C : DGCat k) (M N V : RightModule k C)
    (Q : ModuleBiproductModel M N) (a : M ⟶ V) (b : N ⟶ V) :
    Q.inl ≫ (dg_diagram_biproduct_desc k C M N V Q a b).map = a := by
  apply moduleMap_ext_of_components
  intro x
  rw [moduleComponent_comp, (dg_diagram_biproduct_desc k C M N V Q a b).normalized,
    ← Category.assoc, Q.inl_eq, biprod.inl_desc]

example {k : Type*} [Field k] (C : DGCat k) (M N V : RightModule k C)
    (Q : ModuleBiproductModel M N) (a : M ⟶ V) (b : N ⟶ V) :
    Q.inr ≫ (dg_diagram_biproduct_desc k C M N V Q a b).map = b := by
  apply moduleMap_ext_of_components
  intro x
  rw [moduleComponent_comp, (dg_diagram_biproduct_desc k C M N V Q a b).normalized,
    ← Category.assoc, Q.inr_eq, biprod.inr_desc]

example {k : Type*} [Field k] (C : DGCat k) (M N : RightModule k C) (a b : M ⟶ N)
    (x : Cᵒᵖ) :
    moduleComponent (moduleMapSum a b) x = moduleComponent a x + moduleComponent b x :=
  moduleComponent_moduleMapSum a b x
