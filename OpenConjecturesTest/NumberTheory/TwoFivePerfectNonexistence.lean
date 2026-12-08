/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.TwoFivePerfectNonexistence.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.TwoFivePerfectNonexistence

-- Zero is an arithmetic identity but is excluded from the positive target.
example : divisorSumIterateEqualsMultiple 0 2 5 := by
  simp [divisorSumIterateEqualsMultiple, Function.iterate_succ_apply']
example : divisorSumIterateEqualsMultiple 16 2 2 := by
  unfold divisorSumIterateEqualsMultiple
  decide +kernel
example : divisorSumIterateEqualsMultiple 8 2 3 := by
  unfold divisorSumIterateEqualsMultiple
  decide +kernel
example : ¬ divisorSumIterateEqualsMultiple 1 2 5 := by
  simp [divisorSumIterateEqualsMultiple, Function.iterate_succ_apply']
example (h : no_positive_two_five_perfect_number) (n : ℕ) (hn : 0 < n) :
    (fun x => ArithmeticFunction.sigma 1 x)^[2] n ≠ 5 * n := by
  intro heq
  exact h ⟨n, hn, heq⟩
