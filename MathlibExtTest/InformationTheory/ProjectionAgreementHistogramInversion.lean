/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ProjectionAgreementHistogramInversion
import Mathlib.Tactic

/-! # Recovering distance profiles from coordinate hashes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64; §5.1.1, Definition 5.2, p. 133. Vadhan defines hash families and relative Hamming agreement. The projection transform and exact histogram identification are derived here. -/

open MathlibExt.InformationTheory.ProjectionAgreementHistogramInversion Finset
namespace ProjectionAgreementHistogramInversionTest
-- One pair agrees at both positions; the other, counted twice, agrees at one. The
-- size-zero projection counts all three weighted pairs, and only the first matches in full.
private def x (_ _ : Bool) := false
private def y (r i : Bool) := r && i
private def w (r : Bool) : ℕ := if r then 2 else 1
example : collisions x y w 0=3 ∧ collisions x y w 1=4 ∧ collisions x y w 2=1 := by decide +kernel
end ProjectionAgreementHistogramInversionTest
