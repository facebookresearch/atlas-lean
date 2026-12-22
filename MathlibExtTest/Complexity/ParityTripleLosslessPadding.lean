/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityTripleLosslessPadding
import Mathlib.Tactic

-- Enumerate full bit words, restricting only the parity of the first three bits.
private def ones (w n : ℕ) := ((List.range n).filter fun j => w.testBit j).length
private def cell (n j parity : ℕ) := ((List.range (2^n)).filter fun w =>
  ones w 3 % 2=parity ∧ ones w n=j).length
private def signal (n : ℕ) := ((List.range (n+1)).map fun j =>
  let a := cell n j 0; let b := cell n j 1
  (a-b)+(b-a)).sum

example : signal 5<2*signal 4 ∧ signal 7=2*signal 6 := by decide
