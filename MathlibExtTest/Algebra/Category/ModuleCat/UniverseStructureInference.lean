/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Algebra.Category.ModuleCat.UniverseTensorExactness

/-! Independent inference of the larger-universe original-ring module structures and unit values. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace UniverseStructureInference
universe u v
variable (R : Type u) [CommRing R]
open ModuleCat.UniverseScalarRestriction

example : Category (Modules.{u,v} R) := inferInstance
example : Preadditive (Modules.{u,v} R) := inferInstance
example : Abelian (Modules.{u,v} R) := inferInstance
example : MonoidalCategory (Modules.{u,v} R) := inferInstance
example : SymmetricCategory (Modules.{u,v} R) := inferInstance
example : MonoidalClosed (Modules.{u,v} R) := inferInstance

example (x : ULift.{v} R) : (unitIso.{u,v} R).hom x = x :=
  unitIso_hom_value (R := R) x

example (x : ULift.{v} R) : (unitIso.{u,v} R).inv x = x :=
  unitIso_inv_value (R := R) x

end UniverseStructureInference
