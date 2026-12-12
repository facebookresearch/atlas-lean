/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryKrawtchoukOrthogonality
import Mathlib.Tactic.NormNum

/-! # Tests for the orthogonality of the binary Krawtchouk polynomials

* At `n = 2`, the orthogonality sum of `K_1` with itself is `2 ^ 2 * C(2, 1)`, and the sum of
  `K_0` with `K_1` is `0`, each computed from the definition.
* At `n = 3`, `C(3, 1) K_2(1) = C(3, 2) K_1(2)`, computed from the definition.
* At `n = 4` and `k = 1`, the recurrence of `binaryKrawtchouk_recurrence`, evaluated at `1`,
  reads `2 K_2(1) = 2 K_1(1) - 4 K_0(1)`, and both sides are `0`.
* At `n = 4`, `K_1 = 4 - 2 X` evaluates to `2` at `1`, and `K_0` is `1`.
* Negative witness: at `n = 1` and `k = 0`, with `K_{k-1}` read as `K_0` through natural
  subtraction, the two sides of the recurrence differ at `0`, so the hypothesis `1 ≤ k` cannot
  be dropped from this form.
-/

open Finset Polynomial MathlibExt.InformationTheory

example : ∑ i ∈ range 3, (Nat.choose 2 i : ℚ) * (binaryKrawtchouk 2 1).eval (i : ℚ) *
    (binaryKrawtchouk 2 1).eval (i : ℚ) = 2 ^ 2 * (Nat.choose 2 1 : ℚ) := by
  norm_num [Finset.sum_range_succ, binaryKrawtchouk, descPochhammer_succ_eval, eval_finsetSum,
    eval_comp]

example : ∑ i ∈ range 3, (Nat.choose 2 i : ℚ) * (binaryKrawtchouk 2 0).eval (i : ℚ) *
    (binaryKrawtchouk 2 1).eval (i : ℚ) = 0 := by
  norm_num [Finset.sum_range_succ, binaryKrawtchouk, descPochhammer_succ_eval, eval_finsetSum,
    eval_comp]

example : (Nat.choose 3 1 : ℚ) * (binaryKrawtchouk 3 2).eval 1 =
    (Nat.choose 3 2 : ℚ) * (binaryKrawtchouk 3 1).eval 2 := by
  norm_num [Finset.sum_range_succ, binaryKrawtchouk, descPochhammer_succ_eval, eval_finsetSum,
    eval_comp]

-- The recurrence at `n = 4`, `k = 1`, evaluated at `1`.
example : (2 : ℚ) * (binaryKrawtchouk 4 2).eval 1 =
    (4 - 2 * 1) * (binaryKrawtchouk 4 1).eval 1 - 4 * (binaryKrawtchouk 4 0).eval 1 ∧
    (2 : ℚ) * (binaryKrawtchouk 4 2).eval 1 = 0 := by
  have h := congrArg (fun p : Polynomial ℚ => p.eval (1 : ℚ))
    (binaryKrawtchouk_recurrence 4 (k := 1) le_rfl)
  norm_num at h
  refine ⟨by linarith [h], ?_⟩
  norm_num [binaryKrawtchouk, Finset.sum_range_succ, descPochhammer_succ_eval, eval_finsetSum,
    eval_comp]

example : (binaryKrawtchouk 4 1).eval 1 = 2 ∧ binaryKrawtchouk 4 0 = 1 := by
  rw [binaryKrawtchouk_one, binaryKrawtchouk_zero]
  norm_num

-- Negative witness: at `k = 0` the two sides of the recurrence differ at `0`.
example : C ((0 : ℚ) + 1) * binaryKrawtchouk 1 (0 + 1) ≠
    (C (1 : ℚ) - 2 * X) * binaryKrawtchouk 1 0 -
      C ((1 : ℚ) - (0 : ℕ) + 1) * binaryKrawtchouk 1 (0 - 1) := by
  intro h
  have h0 := congrArg (fun p : Polynomial ℚ => p.eval (0 : ℚ)) h
  norm_num [binaryKrawtchouk, Finset.sum_range_succ, descPochhammer_succ_eval, eval_finsetSum,
    eval_comp] at h0
