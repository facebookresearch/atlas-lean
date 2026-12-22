/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RetrySwitchTailSpectroscopy
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The switch prices really equate mean costs: s is survival at a cutoff,
-- t at the next, and one additional attempt costs s in expectation.
example (A s t : ℝ) (st : t<s) (us : s<1) :
    let C := (1-s)*s/(s-t)-A
    (C+A)/(1-s)=(C+A+s)/(1-t) := by intro C; dsimp only [C]; field_simp [(sub_pos.mpr (st.trans us)).ne']; ring

-- Two *different* persistent source laws have the same first three observed
-- tail invariants. Only the subleading rate separates the particular curves.
example :
    let F := fun a b w : ℚ => (w*(b-a)/((1-b)*(1-a)),a/b,w*(b-a)/((1-w)*(1-b)^2))
    F (1/7) (4/7) (22/45)=F (2/11) (8/11) (7/30) ∧
      (1/7:ℚ)<(4/7)^2 ∧ (2/11:ℚ)<(8/11)^2 ∧ (4/7:ℚ)≠8/11 := by norm_num
