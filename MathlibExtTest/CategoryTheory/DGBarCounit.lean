/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGBarCounit

open CategoryTheory MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels

-- Normalization is not merely existence: any proposed counit has the canonical map.
example {k : Type*} [Field k] {A B : DGCat k} {f : A ⟶ B} {T : EnvelopingMap f}
    {R : RestrictionModel T.functor} (L : ExtensionModel T.functor R)
    {DA : EnvelopingModuleModel (diagonal A)} {DB : EnvelopingModuleModel (diagonal B)}
    {FA : FreeDiagonalSystem A} {FB : FreeDiagonalSystem B}
    {PA : BarDiagonalModel DA FA} {PB : BarDiagonalModel DB FB}
    (F : BarRestrictionMapModel f T R PA PB) (C : BarCounitModel L F) :
    C.map = (barCounit L F).map := C.map_eq L F _
