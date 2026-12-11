/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.WalshSeedSupport
import Mathlib.Tactic

/-!
# Distance restrictions at strength four

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.5(2), p. 75, asks for a pairwise lower bound.
The five-coordinate distance restriction and fifth-order comparison are derived here.
-/

open Finset MathlibExt.Probability.WalshSeedSupport

namespace MathlibExtTest.WalshSeedSupport

/-- **Five coordinates at strength four.** If one seed of a four-wise binary law has
mass $1/16$, every other positive seed has Hamming distance exactly two or four from it.
In contrast, at strength five on six coordinates the odd-order support bound is $32$.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.6, Problem 3.5(2), p. 75, concerns pairs. The two allowed
distances below use the sum of Walsh coefficients through degree two, not just degree one. -/
public theorem five_distances {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {x : Ω → Fin 5 → Bool}
    (h : Wise 4 p x) (a b : Ω) (ha : p a = 1 / 16) (hne : b ≠ a) (hb : 0 < p b) :
    let d := (univ.filter fun i ↦ x a i ≠ x b i).card
    d = 2 ∨ d = 4 := by
  intro d
  have hh := rigid univ 2 h a b (by norm_num [ha, sum_range_succ, Nat.choose]) hne hb
  change (∑ j ∈ range 3, (((1 - Polynomial.X : Polynomial ℝ) ^ d *
    (1 + Polynomial.X) ^ (5 - d)).coeff j)) = 0 at hh
  have hd : d ≤ 5 := card_le_univ _
  interval_cases d <;> norm_num [sum_range_succ, pow_succ, add_mul, mul_add, sub_mul, mul_sub,
    ← mul_assoc, Polynomial.coeff_X, Polynomial.coeff_mul_X, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_one] at *

example {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {x : Ω → Fin 6 → Bool} (h : Wise 5 p x) :
    32 ≤ (univ.filter fun a ↦ 0 < p a).card := by
  have hh := (odd_bound (univ.erase (0 : Fin 6)) (z := 0) (by simp) 2 h).2
  exact (show 32 = 2 * ∑ j ∈ range 3, (univ.erase (0 : Fin 6)).card.choose j by decide +kernel) ▸ hh

end MathlibExtTest.WalshSeedSupport
