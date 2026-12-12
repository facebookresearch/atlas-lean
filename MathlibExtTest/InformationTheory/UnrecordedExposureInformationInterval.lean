/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnrecordedExposureInformationInterval
import Mathlib.Tactic

open InformationTheory Real

-- Half the observations at each of two no-hit probabilities attains the
-- secant endpoint when the marginal no-hit probability is one half.
example : let A := (negMulLog (1/4)+negMulLog (3/4))/2
    A^2/(1/4)∈Set.Icc (A^2/(1/4)) ((negMulLog (1/2))^2/(1/4)) := by
  intro A
  have h := (unrecorded_exposure_information_interval (1/4) (1/2) (3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (A^2/(1/4))
  have z := h.mpr ⟨1/2,0,1/2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by dsimp only [A]; ring⟩
  convert z using 1; dsimp only [A]; ring
