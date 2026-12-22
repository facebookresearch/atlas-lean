/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneMissingOrthogonalSeedColumn
import Mathlib.Tactic

/-! # A one-column completion of an orthogonal seed table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.5, support of pairwise-independent families, p. 75. Vadhan uses orthogonal contrasts to bound seed support. The explicit missing sign column and its two possible orientations are proved here. -/

namespace OneMissingOrthogonalSeedColumnTest
open MathlibExt.Probability.OneMissingOrthogonalSeedColumn
example : missing (fun (_ : Bool) (_ : Unit) ↦ (1:ℝ)) true true=1 ∧
    missing (fun (_ : Bool) (_ : Unit) ↦ (1:ℝ)) true false= -1 := by
  let A : Matrix Bool Unit ℝ := fun _ _ ↦ 1
  have gram (i j : Bool) : (A*A.transpose) i j=1 := by
    rw [Matrix.mul_apply]
    change (∑ _ : Unit,(1:ℝ)*1)=1
    simp
  change missing A true true=1 ∧ missing A true false= -1
  norm_num [missing,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,gram]
end OneMissingOrthogonalSeedColumnTest
