/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.OneStepMassActionLigandBinding
import Mathlib.Tactic.NormNum

/-! # Regression checks for the one-step binding model -/

open WantedExt.Biology.OneStepMassActionLigandBindingWanted

private noncomputable def unitModel : ModelData :=
  (oneStepMassActionLigandBinding 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

example : unitModel.isBindingEquilibrium 1 0 0 := by
  norm_num [unitModel, oneStepMassActionLigandBinding]

example : ¬ unitModel.isClosedEquilibrium 1 1 0 0 := by
  norm_num [unitModel, oneStepMassActionLigandBinding]

example : unitModel.obsRelaxationRate 2 = 3 := by
  norm_num [unitModel, oneStepMassActionLigandBinding]
