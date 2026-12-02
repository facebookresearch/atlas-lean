/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.Discrepancy
import Mathlib.Tactic.NormNum

/-! # Tests for uniform discrepancy and the inner product -/

namespace MathlibExt.Computability.CommunicationComplexity.Discrepancy

-- A negative singleton has positive discrepancy, normalized by all four inputs.
example : uniformDiscrepancy (fun (x _ : Bool) => x) {(true, false)} = 1 / 4 := by
  norm_num [uniformDiscrepancy, bitSign, Fintype.card_prod]

-- Equal positive and negative masses cancel before the absolute value.
example : uniformDiscrepancy (fun (x _ : Bool) => x) {(false, false), (true, false)} = 0 := by
  norm_num [uniformDiscrepancy, bitSign, Finset.sum_insert]

private def firstOnly : Bits 2 := fun i => if i = 0 then 1 else 0
private def secondOnly : Bits 2 := fun i => if i = 1 then 1 else 0
private def both : Bits 2 := fun _ => 1

-- Both coordinates contribute, but two contributions cancel modulo two.
example : innerProduct 2 firstOnly both = true ∧ innerProduct 2 secondOnly both = true ∧
    innerProduct 2 both both = false ∧ innerProduct 2 firstOnly secondOnly = false := by
  decide +kernel

end MathlibExt.Computability.CommunicationComplexity.Discrepancy
