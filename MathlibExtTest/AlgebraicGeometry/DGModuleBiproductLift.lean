/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGModuleBiproductLift

/-! Following the biproduct lift by either projection recovers the corresponding map. -/

open CategoryTheory CategoryTheory.Limits MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

example {k : Type*} [Field k] (C : DGCat k) (M N V : RightModule k C)
    (Q : ModuleBiproductModel M N) (a : V ⟶ M) (b : V ⟶ N) :
    (dg_diagram_biproduct_lift k C M N V Q a b).map ≫ Q.fst = a := by
  apply moduleMap_ext_of_components
  intro x
  rw [moduleComponent_comp, Q.fst_eq, ← Category.assoc,
    (dg_diagram_biproduct_lift k C M N V Q a b).normalized, biprod.lift_fst]

example {k : Type*} [Field k] (C : DGCat k) (M N V : RightModule k C)
    (Q : ModuleBiproductModel M N) (a : V ⟶ M) (b : V ⟶ N) :
    (dg_diagram_biproduct_lift k C M N V Q a b).map ≫ Q.snd = b := by
  apply moduleMap_ext_of_components
  intro x
  rw [moduleComponent_comp, Q.snd_eq, ← Category.assoc,
    (dg_diagram_biproduct_lift k C M N V Q a b).normalized, biprod.lift_snd]
