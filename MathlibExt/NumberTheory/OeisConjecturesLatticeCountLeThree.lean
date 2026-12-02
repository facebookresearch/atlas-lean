/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OeisConjecturesLatticeCountEqGenFun

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Counting bounded lattice points in three dimensions

Summing the exact-norm counts multiplies their generating function by `1 / (1 - X)`.
The four ranges in Fried's formula correspond to the four shifts in the numerator.
-/

set_option autoImplicit false

open Finset PowerSeries

namespace MathlibExt.NumberTheory.OeisConjecturesWanted

/-- `a_{n,k}^{(m)}`: the number of integer points
`(x_1, …, x_m)` with `max |x_i| ≤ k` and
`∑ |x_i| ≤ n`.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Section 2. -/
@[expose] public def latticeCountLe (m k n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin m => Finset.Icc (-(k : ℤ)) k).filter
    (fun x => ∑ i, |x i| ≤ (n : ℤ))).card

private theorem latticeCountLe_eq_sum (m k n : ℕ) :
    latticeCountLe m k n = ∑ j ∈ range (n + 1), latticeCountEq m k j := by
  let cube := Fintype.piFinset fun _ : Fin m => Finset.Icc (-(k : ℤ)) k
  let w (x : Fin m → ℤ) := ∑ i, (x i).natAbs
  have hw (x : Fin m → ℤ) : (∑ i, |x i|) = (w x : ℤ) := by
    simp only [w, Nat.cast_sum, Int.natCast_natAbs]
  calc
    latticeCountLe m k n = (cube.filter (fun x => w x ∈ range (n + 1))).card := by
      unfold latticeCountLe
      apply congrArg Finset.card
      refine Finset.filter_congr fun x _ => ?_
      rw [hw, mem_range]
      omega
    _ = ∑ j ∈ range (n + 1), (cube.filter (fun x => w x = j)).card :=
      (Finset.sum_card_fiberwise_eq_card_filter cube (range (n + 1)) w).symm
    _ = ∑ j ∈ range (n + 1), latticeCountEq m k j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold latticeCountEq
      apply congrArg Finset.card
      refine Finset.filter_congr fun x _ => ?_
      rw [hw, Nat.cast_inj]

private theorem latticeCountLeSeries (k : ℕ) :
    PowerSeries.mk (fun n => (latticeCountLe 3 k n : ℚ)) =
      (1 + X - 2 * X ^ (k + 1)) ^ 3 * (PowerSeries.mk 1 : PowerSeries ℚ) ^ 4 := by
  let S : PowerSeries ℚ := PowerSeries.mk 1
  have hS : (1 - X : PowerSeries ℚ) * S = 1 := by
    rw [mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℚ
  have hc : (1 - X : PowerSeries ℚ) * (1 - X)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp
  have hInv : (1 - X : PowerSeries ℚ)⁻¹ = S := by
    calc
      (1 - X : PowerSeries ℚ)⁻¹ = (1 - X)⁻¹ * ((1 - X) * S) := by rw [hS, mul_one]
      _ = S := by rw [← mul_assoc, mul_comm (1 - X)⁻¹ (1 - X), hc, one_mul]
  have hfactor : (1 : PowerSeries ℚ) + 2 * X * (1 - X ^ k) * S =
      (1 + X - 2 * X ^ (k + 1)) * S := by
    rw [pow_succ]
    linear_combination -hS
  calc
    PowerSeries.mk (fun n => (latticeCountLe 3 k n : ℚ)) =
        PowerSeries.mk (fun n => (latticeCountEq 3 k n : ℚ)) * S := by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (PowerSeries.mk fun t => (latticeCountEq 3 k t : ℚ)) * coeff j S)]
      simp [S, latticeCountLe_eq_sum, Nat.cast_sum]
    _ = _ := by
      rw [latticeCountEq_genFun, hInv, hfactor, mul_pow, pow_succ S 3, mul_assoc]

private def chooseThreePolynomial (x : ℚ) : ℚ := (x + 1) * (x + 2) * (x + 3) / 6

private theorem choose_three_cast (n : ℕ) :
    ((n + 3).choose 3 : ℚ) = chooseThreePolynomial n := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
  rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ,
    Nat.descFactorial_zero, Nat.mul_one] at h
  norm_num [Nat.factorial] at h
  have hq : ((n : ℚ) + 3) * (((n : ℚ) + 2) * ((n : ℚ) + 1)) =
      6 * ((n + 3).choose 3 : ℚ) := by exact_mod_cast h
  unfold chooseThreePolynomial
  linear_combination -hq / 6

-- A shift by up to three more powers does not change the branch cutoff: at
-- the first three negative arguments the coefficient polynomial vanishes.
private theorem coeff_shift (b d n : ℕ) (hd : d ≤ 3) :
    coeff n (X ^ (b + d) * (PowerSeries.mk 1 : PowerSeries ℚ) ^ 4) =
      if b ≤ n then chooseThreePolynomial ((n : ℚ) - b - d) else 0 := by
  rw [coeff_X_pow_mul']
  by_cases h : b + d ≤ n
  · rw [ite_eq_left h, ite_eq_left (show b ≤ n by omega)]
    have h4 : (PowerSeries.mk 1 : PowerSeries ℚ) ^ 4 =
        PowerSeries.mk (fun t => ((3 + t).choose 3 : ℚ)) :=
      PowerSeries.mk_one_pow_eq_mk_choose_add ℚ 3
    rw [h4, coeff_mk, Nat.add_comm 3 (n - (b + d)), choose_three_cast, Nat.cast_sub h]
    push_cast
    rw [sub_add_eq_sub_sub]
  · rw [ite_eq_right h]
    by_cases hn : b ≤ n
    · rw [ite_eq_left hn]
      have hsmall : b + d = n + 1 ∨ b + d = n + 2 ∨ b + d = n + 3 := by omega
      rcases hsmall with e | e | e
      · have e' : (b : ℚ) + d = n + 1 := by exact_mod_cast e
        rw [show (n : ℚ) - b - d = -1 by linarith]
        norm_num [chooseThreePolynomial]
      · have e' : (b : ℚ) + d = n + 2 := by exact_mod_cast e
        rw [show (n : ℚ) - b - d = -2 by linarith]
        norm_num [chooseThreePolynomial]
      · have e' : (b : ℚ) + d = n + 3 := by exact_mod_cast e
        rw [show (n : ℚ) - b - d = -3 by linarith]
        norm_num [chooseThreePolynomial]
    · rw [ite_eq_right hn]

/-- **Corollary 2**: `3 a_{n,k}^{(3)}` equals
`4n^3 + 6n^2 + 8n + 3` for `0 ≤ n < k`;
`12k^3 - 36k^2n + 36kn^2 - 8n^3 + 6n^2 + 6k + 2n + 3`
for `k ≤ n < 2k`;
`-84k^3 + 108k^2n - 36kn^2 + 4n^3 - 72k^2 + 72nk
  - 12n^2 - 6k + 8n + 3` for `2k ≤ n < 3k`; and
`24k^3 + 36k^2 + 18k + 3` otherwise.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Corollary 2. -/
public theorem latticeCountLe_three (k n : ℕ) :
    3 * (latticeCountLe 3 k n : ℤ) =
      if n < k then 4 * (n : ℤ) ^ 3 + 6 * n ^ 2 + 8 * n + 3
      else if n < 2 * k then
        12 * (k : ℤ) ^ 3 - 36 * k ^ 2 * n + 36 * k * n ^ 2 - 8 * n ^ 3 +
          6 * n ^ 2 + 6 * k + 2 * n + 3
      else if n < 3 * k then
        -84 * (k : ℤ) ^ 3 + 108 * k ^ 2 * n - 36 * k * n ^ 2 + 4 * n ^ 3 -
          72 * k ^ 2 + 72 * n * k - 12 * n ^ 2 - 6 * k + 8 * n + 3
      else 24 * (k : ℤ) ^ 3 + 36 * k ^ 2 + 18 * k + 3 := by
  let S : PowerSeries ℚ := (PowerSeries.mk 1 : PowerSeries ℚ) ^ 4
  have hexpand : (1 + X - 2 * X ^ (k + 1)) ^ 3 * S =
      (X ^ (0 + 0) * S + 3 * (X ^ (0 + 1) * S) + 3 * (X ^ (0 + 2) * S) + X ^ (0 + 3) * S) -
        (6 * (X ^ (k + 1) * S) + 12 * (X ^ (k + 2) * S) + 6 * (X ^ (k + 3) * S)) +
        (12 * (X ^ (k * 2 + 2) * S) + 12 * (X ^ (k * 2 + 3) * S)) -
        8 * (X ^ (k * 3 + 3) * S) := by
    simp only [pow_add, pow_mul]
    ring
  have h := congrArg (coeff n) (latticeCountLeSeries k)
  change coeff n (PowerSeries.mk (fun j => (latticeCountLe 3 k j : ℚ))) =
    coeff n ((1 + X - 2 * X ^ (k + 1)) ^ 3 * S) at h
  rw [coeff_mk, hexpand] at h
  simp only [S, map_add, map_sub, coeff_ofNat_mul] at h
  simp (disch := omega) only [coeff_shift] at h
  by_cases h₁ : n < k
  · rw [ite_eq_left h₁]
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp [show ¬ k ≤ n by omega, show ¬ k * 2 ≤ n by omega,
      show ¬ k * 3 ≤ n by omega, chooseThreePolynomial] at h
    linear_combination 3 * h
  · rw [ite_eq_right h₁]
    by_cases h₂ : n < 2 * k
    · rw [ite_eq_left h₂]
      apply Int.cast_injective (α := ℚ)
      push_cast
      simp [show k ≤ n by omega, show ¬ k * 2 ≤ n by omega,
        show ¬ k * 3 ≤ n by omega, chooseThreePolynomial] at h
      linear_combination 3 * h
    · rw [ite_eq_right h₂]
      by_cases h₃ : n < 3 * k
      · rw [ite_eq_left h₃]
        apply Int.cast_injective (α := ℚ)
        push_cast
        simp [show k ≤ n by omega, show k * 2 ≤ n by omega,
          show ¬ k * 3 ≤ n by omega, chooseThreePolynomial] at h
        linear_combination 3 * h
      · rw [ite_eq_right h₃]
        apply Int.cast_injective (α := ℚ)
        push_cast
        simp [show k ≤ n by omega, show k * 2 ≤ n by omega,
          show k * 3 ≤ n by omega, chooseThreePolynomial] at h
        linear_combination 3 * h

end MathlibExt.NumberTheory.OeisConjecturesWanted
