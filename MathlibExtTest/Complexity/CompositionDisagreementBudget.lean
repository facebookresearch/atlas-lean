/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CompositionDisagreementBudget
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

example {I Ω : Type*} [Fintype I] [Fintype Ω] (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z)
    (X Y : Ω → I → Bool) (g : (I → Bool) → Bool) (ε : I → ℝ)
    (bounds : ∀ i, (∑ z, if X z i ≠ Y z i then w z else 0) ≤ ε i) :
    (∑ z, if g (X z) ≠ g (Y z) then w z else 0) ≤ ∑ i, ε i :=
  (composition_disagreement_budget w hw X Y g).1.trans (sum_le_sum fun i _ => bounds i)
