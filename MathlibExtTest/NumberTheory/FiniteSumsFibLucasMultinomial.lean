/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteSumsFibLucasMultinomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

open MetaMathlibExt Finset

-- At degree zero the full tuple factorial quotient is one.
example (q : ℕ) :
    ∑ p ∈ (univ : Finset ((Fin q → Fin 1) × (Fin q → Fin 1))).filter
        (fun p => (∑ i, (p.1 i).val) + (∑ i, (p.2 i).val) = 0),
      (Real.sqrt 5) ^ (∑ i, (p.2 i).val) * (((0 : ℕ).factorial : ℝ) /
        ((∏ i, ((p.1 i).val.factorial : ℝ)) * ∏ i, ((p.2 i).val.factorial : ℝ))) *
        (∏ i, (bernoulli (p.2 i).val : ℝ)) *
        ∏ i, ((Nat.fib ((p.1 i).val + 1) : ℝ) / ((p.1 i).val + 1 : ℕ)) = 1 := by
  simp

-- The degree-two Bernoulli tuple requires the corrected2! denominator.
example : (Real.sqrt 5) ^ 2 * (((2 : ℕ).factorial : ℝ) / (1 * ((2 : ℕ).factorial : ℝ))) *
    (bernoulli 2 : ℝ) = 5 / 6 := by
  norm_num [Real.sq_sqrt]

#check add_mul_fibBeta_pow_eq_sum
#check two_pow_mul_add_half_pow
#check two_sqrt5_pow_mul_add
#print axioms add_mul_fibBeta_pow_eq_sum
#print axioms two_pow_mul_add_half_pow
#print axioms two_sqrt5_pow_mul_add

end MathlibExt.NumberTheory.FiniteSumsFibLucasWanted
