/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GeometricMartingaleDelay
import Mathlib.Tactic

/-! # One-marginal calibration of a fair walk at geometric time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan discusses transition powers of finite walks. The stopped nearest-neighbor embedding from one pair of marginals and its feasible clock range are local. -/

namespace GeometricMartingaleDelayTest
open Finset MathlibExt.Probability.GeometricMartingaleDelay

private noncomputable def initial : ℕ → ℝ
  | 1 | 2 => 1/2
  | _ => 0

private noncomputable def target : ℕ → ℝ
  | 0 => 1/10
  | 1 => 1/2
  | 2 | 3 => 1/5
  | _ => 0

-- The second interior site binds. At the least clock mean, 2, that site never holds;
-- the first site still holds with probability 4/5.
example (t : ℝ) :
    (∀ j < 2, 0 ≤ (∑ i ∈ range 4, (target i-initial i)*((i-(j+1):ℕ):ℝ)) ∧
      2*(∑ i ∈ range 4, (target i-initial i)*((i-(j+1):ℕ):ℝ)) ≤ t*target (j+1)) ↔ 2 ≤ t := by
  constructor
  · intro h; have second := (h 1 (by decide)).2
    norm_num [sum_range_succ,initial,target] at second; linarith
  · intro h j hj; interval_cases j <;> norm_num [sum_range_succ,initial,target] <;> linarith

end GeometricMartingaleDelayTest
