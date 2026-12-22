/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuotaErasureConfusion
import Mathlib.Tactic

/-! # Decoding with blockwise erasure quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan treats ordinary symbol substitutions and relative distances. This joint erasure-and-substitution criterion with separate block caps is derived here. -/

open MathlibExt.InformationTheory.QuotaErasureConfusion Finset
namespace QuotaErasureConfusionTest
-- Parents disagree on all four sites but three are in one block. An unused quota unit
-- in the small block cannot cover another disagreement in the large block.
private def block (i : Fin 4) : Bool := decide (i=3)
example : (∑ b, ((diffs block (fun _ ↦ false) (fun _ ↦ true) b).card - 2)) = 1 := by decide +kernel
end QuotaErasureConfusionTest
