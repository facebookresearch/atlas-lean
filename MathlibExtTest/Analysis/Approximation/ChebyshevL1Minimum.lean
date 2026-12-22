/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.ChebyshevL1Minimum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ChebyshevL1MinimumTest
open Polynomial Polynomial.Chebyshev

-- The degree-zero case has norm two, rather than the degree-one value one.
example (p : ℝ[X]) (pm : p.Monic) (pd : p.natDegree = 0) :
    (∫ t in (-1 : ℝ)..1, |p.eval t|) = 2 ↔ p = 1 := by
  simpa using ((monic_integral_abs_minimum 0).2.2 p pm pd).2

-- Among all vertical translates of x², x²−1/4 uniquely attains integral 1/2.
example (a : ℝ) : (∫ t in (-1 : ℝ)..1, |t ^ 2 - a|) = 1 / 2 ↔ a = 1 / 4 := by
  let p : ℝ[X] := X ^ 2 - Polynomial.C a
  have r := ((monic_integral_abs_minimum 2).2.2 p (monic_X_pow_sub_C a (n := 2) (by decide))
    (natDegree_X_pow_sub_C a)).2
  have polynomial_eq : (1 / 4 : ℝ) • U ℝ 2 = X ^ 2 - Polynomial.C (1 / 4) := by
    apply Polynomial.funext; intro z; norm_num [eval_smul, U_two]; ring
  norm_num only [Int.reduceNatCast, Nat.cast_ofNat] at r
  rw [polynomial_eq] at r
  have eqv : p = X ^ 2 - Polynomial.C (1 / 4) ↔ a = 1 / 4 := by
    constructor
    · intro h; have e := congrArg (eval 0) h; simpa [p] using e
    · rintro rfl; rfl
  have fin := r.trans eqv
  norm_num [p] at fin ⊢
  exact fin

-- x² is not extremal: its integral is strictly larger than the minimum.
example : 1 / 2 < ∫ t in (-1 : ℝ)..1, |t ^ 2| := by
  have r := (monic_integral_abs_minimum 2).2.2 ((X : ℝ[X]) ^ 2) (monic_X_pow 2) (by simp)
  have ne : (X : ℝ[X]) ^ 2 ≠ ((2 : ℝ) ^ 2)⁻¹ • U ℝ 2 := by
    intro h; have e := congrArg (eval 0) h; norm_num [eval_smul, U_two] at e
  have fin := lt_of_le_of_ne r.1 (Ne.symm (mt r.2.mp ne))
  norm_num at fin ⊢
  exact fin

end ChebyshevL1MinimumTest
