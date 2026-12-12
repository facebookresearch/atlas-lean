/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.AssignmentVacancyFloor
import Mathlib.Tactic

open MathlibExt.GameTheory.AssignmentVacancyFloor

example : vacancies (Equiv.refl Bool) (fun _ => Set.Ioc (0 : ℝ) 1) = 0 := by
  simp [vacancies, MeasureTheory.measureReal_def]
