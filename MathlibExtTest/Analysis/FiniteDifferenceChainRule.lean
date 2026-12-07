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

* The discrete Leibniz rule at order `1`.
* Two factors with the same window bounds: the bound is `(β + 2 ε)² aⁿ n^{3n}`.
* The finite differences of a constant sequence vanish.
-/

namespace MathlibExtTest.Analysis.FiniteDifferenceChainRule

open MathlibExt.Analysis.FiniteDifferenceChainRule

example (f g : ℕ → ℝ) (t : ℕ) :
    (fwdDiff 1)^[1] (fun τ => f τ * g τ) t =
      f t * (g (t + 1) - g t) + (f (t + 1) - f t) * g (t + 1) := by
  rw [fwdDiff_iter_mul]
  simp [Finset.Nat.antidiagonal_succ, fwdDiff]

example (f : Fin 2 → ℕ → ℝ) {n t : ℕ} {a β ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (h0 : ∀ r s, s ≤ n → |f r (t + s)| ≤ β)
    (hd : ∀ r j s, 1 ≤ j → j + s ≤ n →
      |(fwdDiff 1)^[j] (f r) (t + s)| ≤ ε * (a ^ j * (j : ℝ) ^ (3 * j))) :
    |(fwdDiff 1)^[n] (fun τ => f 0 τ * f 1 τ) t| ≤
      (β + 2 * ε) ^ 2 * (a ^ n * (n : ℝ) ^ (3 * n)) := by
  have := abs_fwdDiff_iter_prod_le (k := 2) (B := 3) le_rfl ha f (β := fun _ => β)
    (ε := fun _ => ε) (fun _ => hε) h0 hd
  simpa [Fin.prod_univ_succ, sq] using this

example (c : ℝ) (t : ℕ) : (fwdDiff 1)^[3] (fun _ : ℕ => c) t = 0 :=
  fwdDiff_iter_const_succ c 2 t

end MathlibExtTest.Analysis.FiniteDifferenceChainRule
