/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MixedArityParityCalibration
import Mathlib.Tactic

/-! # Calibration of two- and three-sign parity panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, independent repetitions, pp. 68–69; §3.6, signed counters, p. 76. Vadhan analyzes limited independence and signed counters. The joint parity readout with arity-specific gains and offsets is modeled and inverted here. -/

namespace MixedArityParityCalibrationTest
open MathlibExt.Probability.MixedArityParityCalibration
example : readPair 1 2 (1/2) (1/3)=readPair 1 8 (1/4) (1/6) ∧
    readTriple 0 3 (1/2) (1/3) (1/4)=readTriple 0 24 (1/4) (1/6) (1/8) := by
  norm_num [readPair,readTriple]
end MixedArityParityCalibrationTest
