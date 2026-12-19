/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SymmetricSourceDeficiency
import Mathlib.Tactic

open InformationTheory

-- A 3/4-correct source bit cannot simulate rows 0 and 1/2 exactly. The unique
-- closest postprocessing reports success with probabilities zero and one half.
example :
    let R := fun u v : ℝ => max |((1+1/2)*u+(1-1/2)*v)/2-(1/4-1/4)|
      |((1-1/2)*u+(1+1/2)*v)/2-(1/4+1/4)|
    ∀ u ∈ Set.Icc (0:ℝ) 1,∀ v ∈ Set.Icc (0:ℝ) 1, R u v=1/8 ↔ u=0 ∧ v=1/2 := by
  intro R u hu v hv
  have h := (symmetric_source_deficiency (1/2) (1/4) (1/4) ⟨by norm_num,by norm_num⟩
    ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩).2.2.2 u hu v hv
  have vbest := h.2
  change R u v=_ ↔ _ at vbest; norm_num at vbest; exact vbest
