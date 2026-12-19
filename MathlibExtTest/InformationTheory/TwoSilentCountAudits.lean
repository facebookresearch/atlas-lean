/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoSilentCountAudits
import Mathlib.Tactic

open InformationTheory Set

-- Two silent quartile audits can hide a scaled midpoint distortion of exactly one fifth.
example : let D := fun (g : Fin 4 → ℝ) t => (1-t)^2*(g 1-g 0)+
      2*t*(1-t)*(g 2-g 1)+t^2*(g 3-g 2)
    ∃ g,(∀ i,g i∈Icc (0:ℝ) 1) ∧ D g (1/4)=0 ∧ D g (3/4)=0 ∧ |D g (1/2)|=1/5 := by
  intro D
  obtain ⟨g,box,cert⟩ := two_silent_count_audits (1/4) (3/4) (by norm_num)
  have atHalf := (cert (1/2) (by constructor <;> norm_num)).1
  refine ⟨g,box.1,box.2.1,box.2.2,?_⟩
  convert atHalf using 1; norm_num
