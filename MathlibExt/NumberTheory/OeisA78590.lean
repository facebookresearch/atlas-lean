/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/78590.lean` (google-deepmind/formal-conjectures, commit
1bb238f2be65a7d796fb29a15f1c89f764062515):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/
module

public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum.Pow


/-!
# OEIS A078590

The Somos-like recurrence `a` does not always satisfy exact divisibility.
The theorem `conjecture_holds` proves this using the failure at `n = 7`.

Source: OEIS A078590 (B. Cloitre, 2002), https://oeis.org/A078590; public Lean proof, theorems
seventh_step_fails and current_formal_conjectures_target_false,
https://github.com/KitaKen1/oeis-a078590-counterexample/blob/3bdf1cee8e7e4cbc4fe83354e4be8ca1eee46de3/lean/OeisA78590CounterexampleFC.lean#L40-L53;
formal-conjectures OEIS/78590.lean,
https://github.com/google-deepmind/formal-conjectures/blob/1bb238f2be65a7d796fb29a15f1c89f764062515/FormalConjectures/OEIS/78590.lean.
Moved from `OpenConjectures/NumberTheory/OeisA78590`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA78590Wanted

/-- `a(1) = a(2) = 1`, `a(n) = (2^a(n-1)+1)/a(n-2)`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => (2 ^ a (n + 2) + 1) / a (n + 1)

/-- The divisibility does not always hold. -/
def conjecture : Prop :=
  ¬ ∀ (n : ℕ), 3 ≤ n → a (n - 2) ∣ 2 ^ a (n - 1) + 1

attribute [local instance 2000] instPowNat

private theorem pow_mod_period (n : ℕ) : 2 ^ n % 171 = 2 ^ (n % 18) % 171 := by
  have hperiod : 2 ^ 18 % 171 = 1 := by norm_num
  conv_lhs => rw [← Nat.mod_add_div n 18]
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
    Nat.pow_mod (2 ^ 18), hperiod, Nat.one_pow]
  simp

private theorem step_fails (m n : ℕ) (hm : m = 171) (hn : n % 18 = 3) :
    ¬ m ∣ 2 ^ n + 1 := by
  subst m
  intro h
  have hz := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, pow_mod_period, hn] at hz
  norm_num at hz

/-- **Exact divisibility fails in OEIS A078590.**
Let $a(0)=0$, $a(1)=a(2)=1$, and, for $n\ge 3$, let $a(n)$ be the natural-number quotient of
$2^{a(n-1)}+1$ by $a(n-2)$. It is not the case that $a(n-2)$ divides $2^{a(n-1)}+1$ for every
$n\ge 3$.

Source: Benoit Cloitre, OEIS A078590 (2002), Comments ("Are all terms integers?"):
https://oeis.org/A078590.

Source: KitaKen1, `seventh_step_fails` (divisibility fails at $n = 7$) and
`current_formal_conjectures_target_false`:
https://github.com/KitaKen1/oeis-a078590-counterexample/blob/3bdf1cee8e7e4cbc4fe83354e4be8ca1eee46de3/lean/OeisA78590CounterexampleFC.lean#L40-L53.

Source: Formal Conjectures (1bb238f2), `OeisA78590.a` (the recurrence) and the statement, listed
as open there:
https://github.com/google-deepmind/formal-conjectures/blob/1bb238f2be65a7d796fb29a15f1c89f764062515/FormalConjectures/OEIS/78590.lean. -/
public theorem conjecture_holds : conjecture
    := by
  intro h
  exact step_fails (a (7 - 2)) (a (7 - 1)) (by norm_num [a])
    (by norm_num [a]) (h 7 (by decide))

end MathlibExt.NumberTheory.OeisA78590Wanted
