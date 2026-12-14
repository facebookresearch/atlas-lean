/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ForbiddenBandRotationQuotas
import Mathlib.Tactic

/-! # Cyclic-shift certificates for two-sided empirical pairing quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan defines sampling from finite uniform seeds. The exact quota criterion and rotation certificate for forbidden-band couplings are local. -/

namespace ForbiddenBandRotationQuotasTest
open Finset

private def l : Fin 5 → ℕ := ![1,1,1,2,3]
private def u : Fin 5 → ℕ := ![2,2,2,3,4]

-- Of all six proposed high-side counts, the shift test accepts precisely two and three.
example : ∀ k : Fin 6,
    ((∀ i : Fin 5, i.val < k.val → u i ≤ 5-k.val+i.val) ∧
      (∀ i : Fin 5, k.val ≤ i.val → i.val-k.val < l i)) ↔ k.val=2 ∨ k.val=3 := by decide

end ForbiddenBandRotationQuotasTest
