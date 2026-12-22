/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DoseRobustDiscordanceClock
import Mathlib.Tactic

open InformationTheory Finset Set

-- At s=2/3 the common guarantee is 2/9. A lottery that puts positive mass
-- on x=1/2 as well as on the balanced inspection misses it strictly.
example (w : Fin 2 → ℝ) (wp : ∀ i,0<w i) (unit : ∑ i,w i=1) :
    let x : Fin 2 → ℝ := ![1/2,2/3]
    min (∑ i,w i*(x i*(1-x i))) ((∑ i,w i*((x i)^2*(1-(x i)^2)))/(10/9))<2/9 := by
  intro x
  have q := dose_robust_discordance_clock w x wp unit
    (by intro i; fin_cases i <;> constructor <;> norm_num [x]) (2/3) (by norm_num) (by norm_num)
  have ne := q.2.not.mpr (by intro all; have h := all 0; norm_num [x] at h)
  convert lt_of_le_of_ne q.1 ne using 1 <;> norm_num
