/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.EquatorialAntipodeGroups
import Mathlib.Tactic

open EquatorialAntipodes AlgebraicTopology CategoryTheory CategoryTheory.Limits ZeroObject

-- Despite having the same degree-one torsion, the two quotient spaces are not homotopy equivalent.
example : ¬ Nonempty (ContinuousMap.HomotopyEquiv (Space 2) (Space 3)) := by
  rintro ⟨f⟩
  let h := singularHomologyℤMapIso 2 (X := TopCat.of (Space 2)) (Y := TopCat.of (Space 3))
    (TopCat.ofHom f.toFun) (TopCat.ofHom f.invFun) f.left_inv.some f.right_inv.some
  have two : singularHomologyℤ 2 (TopCat.of (Space 2)) ≅ AddCommGrpCat.of ℤ := by
    simpa using two_groups 2
  have three : singularHomologyℤ 2 (TopCat.of (Space 3)) ≅ 0 := by simpa using threeSphere_groups 2
  have hz := (isZero_zero AddCommGrpCat.{0}).of_iso (two.symm ≪≫ h ≪≫ three)
  have bad := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 (AddCommGrpCat.of ℤ)) 0) (1 : ℤ)
  exact one_ne_zero bad
