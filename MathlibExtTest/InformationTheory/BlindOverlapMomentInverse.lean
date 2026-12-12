/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindOverlapMomentInverse
import Mathlib.Tactic

open InformationTheory MeasureTheory

-- With windows 1/4 and 1/2 and activity 2/3, the nonzero overlap probability
-- is one half and its raw second moment (including detector zeros) is 5/288.
example : let J := fun (j : ℕ) => 2*(2/3:ℝ)*
      ((∫ _ in (0:ℝ)..((1/2-1/4)/2),(1/4:ℝ)^j)+(∫ x in (0:ℝ)..(1/4:ℝ),x^j))
    J 0=1/2 ∧ J 2=5/288 := by
  intro J
  have h := blind_overlap_moment_inverse (1/4) (1/2) (2/3) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨h.1.trans (by norm_num),h.2.2.1.trans (by norm_num)⟩
