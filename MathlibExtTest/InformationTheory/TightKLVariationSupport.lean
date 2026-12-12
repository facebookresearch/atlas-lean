/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TightKLVariationSupport
import Mathlib.Tactic.NormNum

open scoped BigOperators
open MathlibExt.InformationTheory (bernoulliKL)
open MathlibExt.Probability.MarkovMixing (tvDist)

-- At slope ln 2 the two contacting likelihood ratios are ln 2 and 2 ln 2.
example {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (hac : ∀ i, Q i = 0 → P i = 0)
    (hp1 : ∑ i, P i = 1) (hq1 : ∑ i, Q i = 1) :
    Real.log 2 * tvDist P Q + 1 + Real.log (Real.log 2) - Real.log 2 ≤
      ∑ i, P i * Real.log (P i / Q i) := by
  have hs : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (InformationTheory.tight_kl_variation_support (α := α)
    (Real.log 2) hs).1 P Q hp hq hac hp1 hq1
  simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2),
    show (2 : ℝ)-1 = 1 by norm_num, div_one] using h

-- The same specialization is attained, not merely bounded from below.
example :
    let s := Real.log 2
    let q := (1-s)/s
    let p := (s+s)*q
    q < p ∧ bernoulliKL p q = s*(p-q) + 1 + Real.log s - s := by
  have hs : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨_, _, hlt, _, _, heq⟩ :=
    InformationTheory.tight_kl_variation_support (α := Bool) (Real.log 2) hs
  simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2),
    show (2 : ℝ)-1 = 1 by norm_num, div_one] using And.intro hlt heq
