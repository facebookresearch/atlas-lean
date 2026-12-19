/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IntervalCoincidenceCountVariance
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- Four queries at radius one quarter have variance 17/16, while a binomial
-- with the same success chance 7/16 would have smaller variance 63/64.
example : let L := fun x : ℝ => min 1 (x+1/4)-max 0 (x-1/4)
    let E : ℝ → (ℕ → ℝ) → ℝ := fun x => Nat.rec (fun g : ℕ → ℝ => g 0)
      (fun _ s g => (1-L x)*s g+L x*s (fun k => g (k+1))) 4
    (∫ x in (0:ℝ)..1,E x (fun k => (k:ℝ)^2))-(7/4)^2=17/16 := by
  intro L E
  have h := (interval_coincidence_count_variance 4 (1/4) (by norm_num) (by norm_num)).2.1
  convert h using 1 <;> norm_num [E,L]
