/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.IrreducibleTraceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

namespace Polynomial

private abbrev TraceFiber (p n : ℕ) [Fact p.Prime] (t : ZMod p) :=
  {f : (ZMod p)[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = n ∧ -f.nextCoeff = t}

private def scaledCount (p n : ℕ) (zeroTrace : Bool) : ℤ :=
  (∑ d ∈ n.divisors with ¬ p ∣ d, ArithmeticFunction.moebius d * (p : ℤ) ^ (n / d - 1)) +
    if zeroTrace then ∑ d ∈ n.divisors with p ∣ d, ArithmeticFunction.moebius d * (p : ℤ) ^ (n / d)
    else 0

private theorem checkedCount (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (t : ZMod p) (v : ℕ)
    (hv : scaledCount p n (decide (t = 0)) = (n : ℤ) * v) : Nat.card (TraceFiber p n t) = v := by
  have h := natCard_monic_irreducible_rootTrace (ZMod p) p n hn t
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
  have eq : (n : ℤ) * (Nat.card (TraceFiber p n t) : ℤ) = scaledCount p n (decide (t = 0)) := by
    by_cases ht : t = 0 <;> simpa [scaledCount, ht, TraceFiber] using h
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  exact_mod_cast mul_left_cancel₀ hn' (eq.trans hv)

private theorem divisors_four : Nat.divisors 4 = {1, 2, 4} := by decide

private theorem moebius_four : ArithmeticFunction.moebius 4 = 0 := by
  simpa using ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (show 2 ≠ 0 by decide)

local macro "small_sum" : tactic => `(tactic|
  norm_num [scaledCount, Finset.sum_filter, Nat.prime_two.divisors, Nat.prime_three.divisors,
    divisors_four, ArithmeticFunction.moebius_apply_one, moebius_four,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three] <;> decide)

-- In characteristic two the correction removes the trace-zero quadratic, and separates the
-- two degree-four fibers. In degree one every prescribed trace occurs once.
example : Nat.card (TraceFiber 2 2 0) = 0 := checkedCount 2 2 (by decide) 0 0 (by small_sum)
example : Nat.card (TraceFiber 2 4 0) = 1 := checkedCount 2 4 (by decide) 0 1 (by small_sum)
example : Nat.card (TraceFiber 2 4 1) = 2 := checkedCount 2 4 (by decide) 1 2 (by small_sum)
example : Nat.card (TraceFiber 3 1 2) = 1 := checkedCount 3 1 (by decide) 2 1 (by small_sum)
example : Nat.card (TraceFiber 3 3 0) = 2 := checkedCount 3 3 (by decide) 0 2 (by small_sum)
example : Nat.card (TraceFiber 3 3 2) = 3 := checkedCount 3 3 (by decide) 2 3 (by small_sum)

-- X² + X + 2 is irreducible over F₃ (it has no root) and has root trace −1 = 2.
example : (∀ x : ZMod 3, x ^ 2 + x + 2 ≠ 0) ∧ -(1 : ZMod 3) = 2 := by decide

-- Direct kernel enumeration of monic cubics by testing all possible linear factors.
private abbrev cubicFiber (t : ZMod 3) (a : Fin 3 → ZMod 3) : Prop :=
  -a 2 = t ∧ ∀ x : ZMod 3, x ^ 3 + a 2 * x ^ 2 + a 1 * x + a 0 ≠ 0

example : (Finset.univ.filter (cubicFiber 0)).card = 2 := by decide
example : (Finset.univ.filter (cubicFiber 2)).card = 3 := by decide

end Polynomial
