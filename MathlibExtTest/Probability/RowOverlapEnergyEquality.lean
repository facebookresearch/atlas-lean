/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RowOverlapEnergyEquality
import Mathlib.Tactic

/-! # Row overlaps and equality in squared norm

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37; §4.1, Definition 4.5, p. 84. Vadhan defines spectral contraction toward uniform for a regular graph. The rectangular weighted identity and the equality partition on destination observables are proved here. -/

open MathlibExt.Probability.RowOverlapEnergyEquality Finset
namespace RowOverlapEnergyEqualityTest
-- A deterministic flip does not lose any energy, even though its transition graph is
-- connected. The destinations never occur in the same row. Uniform resampling loses all
-- the energy of a centered sign observable instead.
private def f (x : Bool) : ℝ := if x then 1 else -1
example : loss (fun _ : Bool ↦ 1/2) (fun i j : Bool ↦ if i=j then 0 else 1) f = 0 ∧
    loss (fun _ : Bool ↦ 1/2) (fun _ _ : Bool ↦ 1/2) f = 1 := by
  norm_num [loss,f,Fintype.sum_bool]
example : ¬ Overlap (fun _ : Bool ↦ 1) (fun i j : Bool ↦ if i=j then 0 else 1) true false := by
  rintro ⟨i,_,a,b⟩; cases i <;> norm_num at *
end RowOverlapEnergyEqualityTest
