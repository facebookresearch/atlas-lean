/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.IrreducibleNormCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

namespace Polynomial

private abbrev NormFiber (p n : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) :=
  {f : (ZMod p)[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = n ∧
    f.coeff 0 = (-1 : ZMod p) ^ n * (a : ZMod p)}

private def scaledCount (p n o : ℕ) : ℤ :=
  ∑ d ∈ n.divisors with o ∣ (p - 1) / Nat.gcd d (p - 1),
    ArithmeticFunction.moebius d * Nat.gcd d (p - 1) * (((p ^ (n / d) - 1) / (p - 1) : ℕ) : ℤ)

private theorem checkedCount (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (a : (ZMod p)ˣ) (o v : ℕ)
    (ho : orderOf a = o) (hv : scaledCount p n o = (n : ℤ) * v) :
    Nat.card (NormFiber p n a) = v := by
  have h := natCard_monic_irreducible_rootNorm (ZMod p) n hn a
  dsimp only at h
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card, ho] at h
  have he : (n : ℤ) * (Nat.card (NormFiber p n a) : ℤ) = (n : ℤ) * v := h.trans hv
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  exact_mod_cast mul_left_cancel₀ hn' he

local macro "small_sum" : tactic => `(tactic|
  norm_num [scaledCount, Nat.prime_two.divisors, Nat.prime_three.divisors, Finset.sum_filter,
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three])

private theorem minus_one_order : orderOf (-1 : (ZMod 3)ˣ) = 2 :=
  orderOf_eq_prime_iff.mpr ⟨by decide, by decide⟩

-- The trivial unit group, a degree-one norm, and an order-sensitive quadratic count.
example : Nat.card (NormFiber 2 3 1) = 2 :=
  checkedCount 2 3 (by decide) 1 1 2 orderOf_one (by small_sum)
example : Nat.card (NormFiber 3 1 (-1)) = 1 :=
  checkedCount 3 1 (by decide) (-1) 2 1 minus_one_order (by small_sum)
example : Nat.card (NormFiber 3 2 1) = 1 :=
  checkedCount 3 2 (by decide) 1 1 1 orderOf_one (by small_sum)
example : Nat.card (NormFiber 3 2 (-1)) = 2 :=
  checkedCount 3 2 (by decide) (-1) 2 2 minus_one_order (by small_sum)

-- For odd degree the constant term is the negative of the target norm.
example : (X - C (2 : ZMod 3)).coeff 0 = 1 ∧ (-1 : ZMod 3) ^ 1 * 2 = 1 := by
  simp; decide

-- For quadratics use the root test directly, independently of the divisor sum.
example : (Finset.univ.filter fun j : ZMod 3 => ∀ x : ZMod 3, x ^ 2 + j * x + 1 ≠ 0).card = 1 := by
  decide
example : (Finset.univ.filter fun j : ZMod 3 => ∀ x : ZMod 3, x ^ 2 + j * x - 1 ≠ 0).card = 2 := by
  decide

end Polynomial
