/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.MinuteAlveolarVentilation
import Mathlib.Tactic.NormNum

/-! # Minute and alveolar ventilation examples -/

open Domains.Biology.Physiology.MinuteAlveolarVentilation

-- A tidal volume of 0.5 L, a dead space of 0.15 L and 12 breaths per minute give 6 L/min of
-- minute ventilation, 1.8 L/min of dead-space ventilation and 4.2 L/min of alveolar ventilation.
example : minuteVentilation 0.5 12 = 6 ∧ deadSpaceVentilation 0.15 12 = 1.8 ∧
    alveolarVentilation 0.5 0.15 12 = 4.2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [minuteVentilation, deadSpaceVentilation, alveolarVentilation]

-- The split `VE = VA + VDot` at those values, from the theorem.
example : minuteVentilation 0.5 12 =
    alveolarVentilation 0.5 0.15 12 + deadSpaceVentilation 0.15 12 :=
  (minute_alveolar_ventilation 0.5 0.15 12 (by norm_num) (by norm_num) (by norm_num)).1

-- Doubling the dead space at the same tidal volume and rate lowers alveolar ventilation.
example : alveolarVentilation 0.5 0.3 12 < alveolarVentilation 0.5 0.15 12 :=
  (minute_alveolar_ventilation 0.5 0.15 12 (by norm_num) (by norm_num) (by norm_num)).2.2.2
    0.15 0.3 (by norm_num) (by norm_num) (by norm_num)

-- With no dead space, all of the minute ventilation reaches the alveoli.
example (VT f : ℝ) : alveolarVentilation VT 0 f = minuteVentilation VT f := by
  simp [alveolarVentilation, minuteVentilation]
