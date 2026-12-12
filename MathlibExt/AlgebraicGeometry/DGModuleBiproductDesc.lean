/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DGModuleBiproductMap
public import MathlibExt.CategoryTheory.DGModuleUniversalConeModels

/-!
# Descent from a DG-module biproduct

For a biproduct model of right DG modules `M` and `N` and maps `a : M ⟶ V`, `b : N ⟶ V`, the
descent map is the sum of the two projections followed by `a` and `b`. At every object its
component is the native biproduct descent of the components of `a` and `b`.
-/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels

universe u

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

/-- Native descent from a module biproduct is fixed on both blocks. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_diagram_biproduct_desc (k : Type u) [Field k] (C : DGCat k)
    (M N V : RightModule k C) (Q : ModuleBiproductModel M N) (a : M ⟶ V) (b : N ⟶ V) :
    ModuleBiproductDescModel Q a b where
  map := moduleMapSum (Q.fst ≫ a) (Q.snd ≫ b)
  normalized x := by
    rw [moduleComponent_moduleMapSum, moduleComponent_comp, moduleComponent_comp, Q.fst_eq,
      Q.snd_eq, biprod.desc_eq, Preadditive.comp_add, Category.assoc, Category.assoc]

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
