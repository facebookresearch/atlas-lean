/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BlindUnanimityCalibrationKnots
import Mathlib.Tactic

/-! # Four paired calibrations for an unknown unanimity batch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), §2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetitions. The four-setting inverse for an uncalibrated singleton and all-success detector is local. -/

namespace BlindUnanimityCalibrationKnotsTest
open Finset

-- Three paired readouts can really agree for distinct arities, two versus three.
example : ∀ t∈({1/6,1/3,5/9} : Finset ℝ),11/162+(37/18)*t^2=(t+1/3)^3 := by
  intro t ht; simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> norm_num

end BlindUnanimityCalibrationKnotsTest
