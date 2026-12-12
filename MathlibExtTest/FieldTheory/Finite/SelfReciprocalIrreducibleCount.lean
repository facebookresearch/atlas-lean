/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.SelfReciprocalIrreducibleCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

namespace Polynomial

private abbrev SrimFiber (p m : ℕ) [Fact p.Prime] :=
  {f : (ZMod p)[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = 2 * m ∧ f.reverse = f}

private def scaledCount (p m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors with Odd d, ArithmeticFunction.moebius d *
    ((p : ℤ) ^ (m / d) - if Odd p then 1 else 0)

private theorem checkedCount (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (v : ℕ)
    (hv : scaledCount p m = (2 * m : ℤ) * v) : Nat.card (SrimFiber p m) = v := by
  have h := natCard_monic_irreducible_selfReciprocal (ZMod p) m hm
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
  have he : (2 * m : ℤ) * (Nat.card (SrimFiber p m) : ℤ) = (2 * m : ℤ) * v := h.trans hv
  have hne : (2 * m : ℤ) ≠ 0 := by positivity
  exact_mod_cast mul_left_cancel₀ hne he

local macro "small_sum" : tactic => `(tactic|
  norm_num [scaledCount, Finset.sum_filter, Nat.prime_two.divisors, Nat.prime_three.divisors,
    Nat.odd_iff, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three])

-- m = 1 is included. In odd characteristic the correction survives for m = 2,
-- whereas it cancels across the odd divisors for m = 3.
example : Nat.card (SrimFiber 2 1) = 1 := checkedCount 2 1 (by decide) 1 (by small_sum)
example : Nat.card (SrimFiber 3 1) = 1 := checkedCount 3 1 (by decide) 1 (by small_sum)
example : Nat.card (SrimFiber 2 2) = 1 := checkedCount 2 2 (by decide) 1 (by small_sum)
example : Nat.card (SrimFiber 3 2) = 2 := checkedCount 3 2 (by decide) 2 (by small_sum)
example : Nat.card (SrimFiber 3 3) = 4 := checkedCount 3 3 (by decide) 4 (by small_sum)

-- The self-reciprocal monic quadratics are exactly X² + aX + 1. A quadratic is irreducible
-- iff it has no base-field root, giving a direct check in both characteristics.
example : (Finset.univ.filter fun a : ZMod 2 => ∀ x : ZMod 2, x ^ 2 + a * x + 1 ≠ 0).card = 1 := by
  decide
example : (Finset.univ.filter fun a : ZMod 3 => ∀ x : ZMod 3, x ^ 2 + a * x + 1 ≠ 0).card = 1 := by
  decide

end Polynomial
