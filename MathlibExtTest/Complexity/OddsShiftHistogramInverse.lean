/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddsShiftHistogramInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (w v : ℝ → ℝ) (mass : w 1+w 3=v 1+v 3)
    (readout : w 1/2+w 3/4=v 1/2+v 3/4) : w 1=v 1 ∧ w 3=v 3 := by
  let S : Finset ℝ := {1,3}; let T : Finset ℝ := {1}
  have positive a (ha : a∈S) : 0<a := by simp [S] at ha; rcases ha with rfl|rfl <;> norm_num
  have z := (odds_shift_histogram_inverse S T (by simp [S]) positive
    (by intro t ht; obtain rfl : t=1 := by simpa [T] using ht
        norm_num)
    (by norm_num [S,T]) w v (by simpa [S] using mass)).2.mp
  have data (t : ℝ) (ht : t∈T) : (∑ a∈S,w a/(1+t*a))=∑ a∈S,v a/(1+t*a) := by
    obtain rfl : t=1 := by simpa [T] using ht
    norm_num [S]; linarith only [readout]
  have all := z data
  exact ⟨all 1 (by simp [S]),all 3 (by simp [S])⟩
