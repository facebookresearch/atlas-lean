/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FiniteDifferenceChainRule
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the finite-difference product and chain-rule bounds

* Two factors with the same window bounds: the bound is `(β + 2 ε)² aⁿ n^{3n}`.
* The identity power series `f y = y`: the bound is `6 ε aⁿ n^{3n}`.
-/

namespace MathlibExtTest.Analysis.FiniteDifferenceChainRule

open MathlibExt.Analysis.FiniteDifferenceChainRule

example (f : Fin 2 → ℕ → ℝ) {n t : ℕ} {a β ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (h0 : ∀ r s, s ≤ n → |f r (t + s)| ≤ β)
    (hd : ∀ r j s, 1 ≤ j → j + s ≤ n →
      |(fwdDiff 1)^[j] (f r) (t + s)| ≤ ε * (a ^ j * (j : ℝ) ^ (3 * j))) :
    |(fwdDiff 1)^[n] (fun τ => f 0 τ * f 1 τ) t| ≤
      (β + 2 * ε) ^ 2 * (a ^ n * (n : ℝ) ^ (3 * n)) := by
  have := abs_fwdDiff_iter_prod_le (k := 2) (B := 3) le_rfl ha f (β := fun _ => β)
    (ε := fun _ => ε) (fun _ => hε) h0 hd
  simpa [Fin.prod_univ_succ, sq] using this

example (u : ℕ → ℝ) {n t : ℕ} {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hε6 : 6 * ε ≤ 1)
    (hn : 1 ≤ n)
    (hu : ∀ j s, j + s ≤ n → |(fwdDiff 1)^[j] u (t + s)| ≤ ε * (a ^ j * (j : ℝ) ^ (3 * j))) :
    |(fwdDiff 1)^[n] (fun τ => u τ) t| ≤ 6 * ε * (a ^ n * (n : ℝ) ^ (3 * n)) := by
  have := abs_fwdDiff_iter_comp_le (c := fun k => if k = 1 then 1 else 0) (f := fun y => y)
    (ρ := ε) (Q := 1) (R := 1) (B := 3) le_rfl ha zero_le_one hε le_rfl (by linarith)
    (fun k => by split_ifs <;> simp)
    (fun y _ => by
      convert hasSum_ite_eq 1 y using 1
      funext k
      split_ifs with h <;> simp [h])
    hn hu
  simpa using this

end MathlibExtTest.Analysis.FiniteDifferenceChainRule
