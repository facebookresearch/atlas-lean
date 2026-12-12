/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CompressedDilationWordAliases
import Mathlib.Tactic

/-! # Blind coefficients in compressed dilation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, univariate root bound, pp. 13–14; §5.1.3 and Construction 5.23, pp. 139–140 and 148. Vadhan uses univariate root counts for evaluation words and groups neighboring multiplicative evaluations into symbols. Compression by a bank of weighted dilations and its exact alias count are proved here. -/

open MathlibExt.InformationTheory.CompressedDilationWordAliases
namespace CompressedDilationWordAliasesTest
-- Averaging the two opposite sites by addition cancels the linear coefficient.
example (m : Fin 2 → ℚ) (x : ℚ) : sample (fun j : Bool ↦ if j then 1 else -1)
    (fun (_ : Unit) (_ : Bool) ↦ 1) m () x = 2*m 0 := by
  simp [sample,Fin.sum_univ_two]; ring
end CompressedDilationWordAliasesTest
