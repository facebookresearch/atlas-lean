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
# Lift to a DG-module biproduct

For a biproduct model of right DG modules `M` and `N` and maps `a : V ⟶ M`, `b : V ⟶ N`, the
lift is the sum of `a` and `b` followed by the two inclusions. At every object its component,
followed by the value isomorphism, is the native biproduct lift of the components of `a` and `b`.
-/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels

universe u

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

/-- Native lift to a module biproduct is fixed on both projections. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_diagram_biproduct_lift (k : Type u) [Field k] (C : DGCat k)
    (M N V : RightModule k C) (Q : ModuleBiproductModel M N) (a : V ⟶ M) (b : V ⟶ N) :
    ModuleBiproductLiftModel Q a b where
  map := moduleMapSum (a ≫ Q.inl) (b ≫ Q.inr)
  normalized x := by
    rw [moduleComponent_moduleMapSum, moduleComponent_comp, moduleComponent_comp,
      Preadditive.add_comp, Category.assoc, Category.assoc, Q.inl_eq, Q.inr_eq, biprod.lift_eq]

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
