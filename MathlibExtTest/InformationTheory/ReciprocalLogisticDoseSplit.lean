/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReciprocalLogisticDoseSplit
import Mathlib.Tactic

open InformationTheory Set

-- At baseline odds four or one quarter, every deterministic dose loses to the split.
example : let H := fun z : ℝ => z/(1+z)^2
    ∃ x>1,∀ t>0,min (H (4*t)) (H (t/4))<(H (4*x)+H (x/4))/2 := by
  intro H
  obtain ⟨x,x1,_,one,_,_,strict⟩ := reciprocal_logistic_dose_split 4 (by norm_num)
  refine ⟨x,x1.lt_of_ne (fun eq => ?_),strict (by norm_num)⟩
  have no := one.mp eq.symm; norm_num at no
