/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EvenTwoMirrorFiber
import Mathlib.Tactic

/-! # All rivals of a word split across two mirror centers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139. Vadhan evaluates a polynomial codeword. The reader here measures squared reflected differences at two fixed real centers. -/

namespace EvenTwoMirrorFiberTest
open MathlibExt.InformationTheory.EvenTwoMirrorFiber

open Polynomial

example : channel (Polynomial.X^2 : ℝ[X]) 0 = 0 ∧
    channel (Polynomial.X : ℝ[X]) 0 ≠ 0 := by
  simp [channel, Polynomial.pow_comp]

example (Q : ℝ[X]) (ha : channel Q 0 = channel (X^2+(X-1)^2) 0)
    (hb : channel Q 2 = channel (X^2+(X-1)^2) 2) :
    ∃ c e f : ℝ, (e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧
      Q = C c + C e * X^2 + C f * (X-1)^2 := by
  apply fiber (X^2) ((X-1)^2) Q 0 2 (by norm_num) _ _ ha hb
  · simp [pow_comp]
  · apply Polynomial.funext; intro x; simp; ring

end EvenTwoMirrorFiberTest
