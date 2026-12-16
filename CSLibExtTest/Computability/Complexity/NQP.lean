/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.NQP

/-! Tests for `NQP`: the definition unfolds to its two guards `1 ≤ k` and `0 < C`, a
fixed-exponent `NTIME` membership gives membership in `NQP`, and the time bound
`2 ^ (C * (log n)^k)` is polynomial at `k = 1` and grows faster than every fixed polynomial
power at `k = 2`. -/

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory

-- Membership unfolds to the two guards on the exponent `k` and the constant `C`.
example (L : DecisionProblem) :
    L ∈ NQP ↔ ∃ k, 1 ≤ k ∧ ∃ C, 0 < C ∧
      langOf L ∈ NTIME (fun n => 2 ^ (C * ((Nat.log 2 n) ^ k))) :=
  Iff.rfl

-- A language decided in time `2 ^ (3 * (log n)^2)` is in `NQP`, with `k = 2` and `C = 3`.
example (L : DecisionProblem)
    (h : langOf L ∈ NTIME (fun n => 2 ^ (3 * ((Nat.log 2 n) ^ 2)))) : L ∈ NQP :=
  ⟨2, by norm_num, 3, by norm_num, h⟩

-- Why `1 ≤ k`: at `k = 0` the bound is the constant `2 ^ C`.
example (C : ℕ) : (fun n : ℕ => 2 ^ (C * ((Nat.log 2 n) ^ 0))) = fun _ => 2 ^ C := by
  funext n
  simp

-- At `k = 1` and `C = 1` the bound is `2 ^ (log n)`, which is `n` at a power of two.
example : 2 ^ (1 * ((Nat.log 2 1024) ^ 1)) = 1024 := by decide

-- At `k = 2` and `C = 1` the bound at `n = 2 ^ 6` is `2 ^ 36 = n ^ 6`, beyond `n ^ 5`.
example : (2 ^ 6) ^ 5 < 2 ^ (1 * ((Nat.log 2 (2 ^ 6)) ^ 2)) := by
  rw [Nat.log_pow (by norm_num)]
  norm_num

end Cslib.Complexity.Classes
