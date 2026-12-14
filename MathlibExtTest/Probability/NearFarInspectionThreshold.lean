/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NearFarInspectionThreshold
import Mathlib.Tactic

/-! # Moment threshold for near-or-far inspection reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan defines samplers on finite seed sets. The inspected-interval law, dyadic tail test and matching examples are local. -/

namespace NearFarInspectionThresholdTest
open MathlibExt.Probability.NearFarInspectionThreshold

-- At q=1/6, a finite first inspected-length moment suffices exactly at its cutoff;
-- mere normalization leaves two different inspection tails with the same survey.
private def detects (h : ℕ) (q : ℝ) := ∀ f g : ℕ → ℝ, feasible h f → feasible h g →
  (∀ k, 2*q*f k+(1-2*q)*f (2*k)=2*q*g k+(1-2*q)*g (2*k)) → f=g

example : detects 1 (1/6) ∧ ¬detects 0 (1/6) := by
  constructor
  · exact (threshold 1 (1/6) (by norm_num) (by norm_num)).2 (by norm_num)
  · intro h; have e := (threshold 0 (1/6) (by norm_num) (by norm_num)).1 h
    norm_num at e

end NearFarInspectionThresholdTest
