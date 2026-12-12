/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FalliblePilotPowerContrast
import Mathlib.Tactic

open InformationTheory Real

-- With a one-unit half-gap and half-unit transfer, reliability 35/44
-- makes load three neutral; load four instead rewards increasing the transfer.
example : let p := (35/44:ℝ)
    let F := fun m t : ℝ => p*(log (m+t-1)+log (m-t+1))+
      (1-p)*(log (m+t+1)+log (m-t-1))
    deriv (F 3) (1/2)=0 ∧ 0<deriv (F 4) (1/2) := by
  intro p F
  have h := fallible_pilot_power_contrast 1 3 (1/2) p (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have zero := h.1.mpr (by norm_num [p])
  exact ⟨zero,(((h.2 zero).2 4 (by norm_num)).mpr (by norm_num))⟩
