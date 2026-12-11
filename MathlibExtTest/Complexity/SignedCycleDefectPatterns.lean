/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SignedCycleDefectPatterns
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics Finset
open scoped BigOperators

example {n : ℕ} (b : Fin n → ZMod 2) (j : Fin n) (odd : (∑ i, b i) ≠ 0) :
    IsLeast {c : ℝ | ∃ x : Fin (n+1) → ZMod 2, x 0 = x (Fin.last n) ∧
      c = ∑ i : Fin n, if x i.succ - x i.castSucc - b i = 0 then 0 else 1} 1 := by
  simpa only [ite_eq_right odd] using
    (signed_cycle_defect_patterns b (fun _ => 1) (fun _ => zero_le_one) j (fun _ => le_rfl)).2
