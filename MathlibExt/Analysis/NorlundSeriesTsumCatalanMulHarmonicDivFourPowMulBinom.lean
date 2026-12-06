/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import MathlibExt.Analysis.CatalanDigammaSeries
import MathlibExt.Analysis.CatalanDigammaNatSpecialization
import MathlibExt.Analysis.CatalanSeriesSpecialValues
import MathlibExt.Analysis.CentralBinomDigammaSeries
import MathlibExt.Analysis.CentralBinomSeriesSpecialValues
import MathlibExt.Analysis.HalfIntegerHarmonic
import MathlibExt.Analysis.OddWeightedCatalanSeries
import MathlibExt.Analysis.SpecialFunctions.Gamma.HalfIntegerShifts

/-!
# A Catalan series weighted by harmonic numbers of complex argument

Termwise differentiation on `Re z > 0` multiplies each summand by `-(H_{n+z} - H_z)`.
The derivative of the closed form `-2 * z * (ψ z - ψ (z + 1 / 2))` is
`-2 * (ψ z - ψ (z + 1 / 2))` minus `2 * z` times the trigamma gap series. Adding `H_z`
times the unweighted sum then isolates the harmonic-weighted series.

## References

* Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of Nörlund*,
  INTEGERS 25 (2025), Article A18, pp. 1–12, Theorem 4, identity (10).
  <https://math.colgate.edu/~integers/z18/z18.pdf>
-/

open Filter Finset Topology

namespace MetaMathlibExt

namespace tsum_catalan_mul_harmonic_div_four_pow_mul_binom

-- Squared central binomial bound for the Catalan majorant.
private lemma centralBinom_sq_mul_succ_le (n : ℕ) :
    (n.centralBinom : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ 16 ^ n := by
  induction n with
  | zero =>
    rw [show Nat.centralBinom 0 = 1 from by decide]
    norm_num
  | succ n ih =>
    have h : ((n : ℝ) + 1) * (((n + 1).centralBinom : ℝ))
        = 2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hsq : ((((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ))) ^ 2
        = (2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ)) ^ 2 := by rw [h]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    have key : (0 : ℝ) ≤ 16 ^ n * 16 * (((n : ℝ) + 1)) ^ 2
        - (((n + 1).centralBinom : ℝ)) ^ 2 * ((((n : ℝ) + 1)) + 1)
          * (((n : ℝ) + 1)) ^ 2 := by
      have e1 : (((n + 1).centralBinom : ℝ)) ^ 2 * ((((n : ℝ) + 1)) + 1)
          * (((n : ℝ) + 1)) ^ 2 = 4 * (2 * (n : ℝ) + 1) ^ 2
          * ((((n : ℝ) + 1)) + 1) * (n.centralBinom : ℝ) ^ 2 := by
        linear_combination ((((n : ℝ) + 1)) + 1) * hsq
      rw [e1]
      have e3 : (16 : ℝ) * (((n : ℝ) + 1)) ^ 3
          - 4 * (2 * (n : ℝ) + 1) ^ 2 * ((((n : ℝ) + 1)) + 1)
          = 4 * (3 * (n : ℝ) + 2) := by ring
      have g1 : (0 : ℝ) ≤ 16 * (((n : ℝ) + 1)) ^ 2
          * ((16 : ℝ) ^ n - (n.centralBinom : ℝ) ^ 2 * ((n : ℝ) + 1)) :=
        mul_nonneg (by positivity) (by linarith [ih])
      have g2 : (0 : ℝ) ≤ (n.centralBinom : ℝ) ^ 2 * (4 * (3 * (n : ℝ) + 2)) :=
        mul_nonneg (sq_nonneg _) (by linarith [hn])
      have gsum : (16 : ℝ) ^ n * 16 * (((n : ℝ) + 1)) ^ 2
          - 4 * (2 * (n : ℝ) + 1) ^ 2 * ((((n : ℝ) + 1)) + 1)
            * (n.centralBinom : ℝ) ^ 2
          = 16 * (((n : ℝ) + 1)) ^ 2
            * ((16 : ℝ) ^ n - (n.centralBinom : ℝ) ^ 2 * ((n : ℝ) + 1))
          + (n.centralBinom : ℝ) ^ 2 * (4 * (3 * (n : ℝ) + 2)) := by
        linear_combination (n.centralBinom : ℝ) ^ 2 * e3
      rw [gsum]
      exact add_nonneg g1 g2
    have hm2 : (0 : ℝ) < (((n : ℝ) + 1)) ^ 2 := by positivity
    have hle : (((n + 1).centralBinom : ℝ)) ^ 2 * ((((n : ℝ) + 1)) + 1)
        * (((n : ℝ) + 1)) ^ 2 ≤ 16 ^ n * 16 * (((n : ℝ) + 1)) ^ 2 := by
      linarith [key]
    exact le_of_mul_le_mul_right hle hm2

-- Catalan numbers scaled by `4 ^ n` decay like `(n + 1) ^ (-3 / 2)`.
private lemma catalan_div_four_pow_le (n : ℕ) :
    (catalan n : ℝ) / 4 ^ n ≤ 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
  have hB := centralBinom_sq_mul_succ_le n
  have hc : ((n : ℝ) + 1) * (catalan n : ℝ) = (n.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnonneg : (0 : ℝ) ≤ (catalan n : ℝ) / 4 ^ n := by positivity
  have hnonneg2 : (0 : ℝ) ≤ 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by positivity
  have h16 : ((4 : ℝ) ^ n) ^ 2 = 16 ^ n := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul, ← pow_mul, show n * 2 = 2 * n by ring]
  have hsq : ((catalan n : ℝ) / 4 ^ n) ^ 2
      ≤ (1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))) ^ 2 := by
    rw [div_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hm.le, h16]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 16 ^ n)
      (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1))]
    have hc2 : ((((n : ℝ) + 1) * (catalan n : ℝ))) ^ 2 = (n.centralBinom : ℝ) ^ 2 := by rw [hc]
    have heq : (catalan n : ℝ) ^ 2 * (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1))
        = (n.centralBinom : ℝ) ^ 2 * ((n : ℝ) + 1) := by
      linear_combination ((n : ℝ) + 1) * hc2
    rw [heq]
    linarith [hB]
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hnonneg, Real.sqrt_sq hnonneg2] at h
  exact h

-- The fourth power of the iterated square root.
private lemma sqrt_sqrt_pow_four (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
  have e1 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  calc (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt x) ^ 2 := by rw [e1]
    _ = x := Real.sq_sqrt hx

-- Each harmonic step is bounded by a telescoping fourth-root difference.
private lemma inv_succ_le_sqrt_sub (n : ℕ) :
    1 / ((n : ℝ) + 1)
      ≤ 4 * (Real.sqrt (Real.sqrt ((n : ℝ) + 1)) - Real.sqrt (Real.sqrt (n : ℝ))) := by
  set A : ℝ := Real.sqrt (Real.sqrt ((n : ℝ) + 1)) with hA
  set B : ℝ := Real.sqrt (Real.sqrt (n : ℝ)) with hB
  have hA0 : (0 : ℝ) ≤ A := Real.sqrt_nonneg _
  have hB0 : (0 : ℝ) ≤ B := Real.sqrt_nonneg _
  have hA4 : A ^ 4 = (n : ℝ) + 1 := sqrt_sqrt_pow_four _ (by positivity)
  have hB4 : B ^ 4 = (n : ℝ) := sqrt_sqrt_pow_four _ (Nat.cast_nonneg n)
  have hAle : (1 : ℝ) ≤ A := by
    by_contra hlt
    have hlt' : A < 1 := not_le.mp hlt
    have hlt4 : A ^ 4 < 1 := pow_lt_one₀ hA0 hlt' (by norm_num)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    linarith [hA4]
  have hBA : B ≤ A := by
    rw [hA, hB]
    refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have t1 : A ^ 2 * B ≤ A ^ 3 := by
    calc A ^ 2 * B ≤ A ^ 2 * A := mul_le_mul_of_nonneg_left hBA (sq_nonneg A)
      _ = A ^ 3 := by ring
  have t2 : A * B ^ 2 ≤ A ^ 3 := by
    calc A * B ^ 2 ≤ A * A ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hBA 2) hA0
      _ = A ^ 3 := by ring
  have t3 : B ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hB0 hBA 3
  have hsum : A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3 ≤ 4 * A ^ 3 := by
    linarith [t1, t2, t3]
  have hfactor : (A - B) * (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3)
      = A ^ 4 - B ^ 4 := by ring
  have hApos : (0 : ℝ) < A := by linarith [hAle]
  have hA3 : (0 : ℝ) < A ^ 3 := by positivity
  have hrest : (0 : ℝ) ≤ A ^ 2 * B + A * B ^ 2 + B ^ 3 := by positivity
  have hpos : (0 : ℝ) < A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3 := by
    linarith [hA3, hrest]
  have h1 : (A - B) * (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3) = 1 := by
    rw [hfactor, hA4, hB4]
    ring
  have hS : A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3 ≠ 0 := ne_of_gt hpos
  have hdiff : A - B = 1 / (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3) := by
    calc A - B = ((A - B) * (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3))
        / (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3) := (mul_div_cancel_right₀ _ hS).symm
      _ = 1 / (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3) := by rw [h1]
  have hA3le : A ^ 3 ≤ (n : ℝ) + 1 := by
    calc A ^ 3 = A ^ 3 * 1 := by ring
      _ ≤ A ^ 3 * A := mul_le_mul_of_nonneg_left hAle (by positivity)
      _ = A ^ 4 := by ring
      _ = (n : ℝ) + 1 := hA4
  calc (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / (A ^ 3) :=
        one_div_le_one_div_of_le (by positivity) hA3le
    _ = 4 * (1 / (4 * A ^ 3)) := by ring
    _ ≤ 4 * (1 / (A ^ 3 + A ^ 2 * B + A * B ^ 2 + B ^ 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact one_div_le_one_div_of_le (by positivity) hsum
    _ = 4 * (A - B) := by rw [hdiff]

-- Harmonic partial sums grow at most like a fourth root.
private lemma sum_Icc_inv_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 / (j : ℝ)) ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hstep := inv_succ_le_sqrt_sub n
    push_cast at hstep ⊢
    linarith [ih, hstep]

-- Iterated square roots as real powers.
private lemma sqrt_sqrt_eq_rpow (n : ℕ) :
    Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ ((1 / 4 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  norm_num

private lemma succ_mul_sqrt_eq_rpow (n : ℕ) :
    ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ ((3 / 2 : ℝ)) := by
  have e : ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)
      = ((n : ℝ) + 1) ^ ((1 : ℝ)) * ((n : ℝ) + 1) ^ ((1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_one]
  rw [e, ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  congr 1
  norm_num

private lemma inv_succ_sqrt_eq_rpow (n : ℕ) :
    (1 : ℝ) / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))
      = 1 / |(n : ℝ) + 1| ^ ((3 / 2 : ℝ)) := by
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), succ_mul_sqrt_eq_rpow]

-- Uniform majorant for the derivatives of the summands.
private noncomputable def u (n : ℕ) : ℝ :=
  4 * Real.sqrt (Real.sqrt (n : ℝ)) / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))

private lemma u_le_rpow (n : ℕ) : u n ≤ 4 / |(n : ℝ) + 1| ^ ((5 / 4 : ℝ)) := by
  have hX := sqrt_sqrt_eq_rpow n
  have hY := succ_mul_sqrt_eq_rpow n
  have hmono : (n : ℝ) ^ ((1 / 4 : ℝ)) ≤ ((n : ℝ) + 1) ^ ((1 / 4 : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith) (by norm_num)
  have hYpos : (0 : ℝ) < ((n : ℝ) + 1) ^ ((3 / 2 : ℝ)) := by positivity
  have hCpos : (0 : ℝ) < ((n : ℝ) + 1) ^ ((5 / 4 : ℝ)) := by positivity
  have hAC : ((n : ℝ) + 1) ^ ((1 / 4 : ℝ)) * ((n : ℝ) + 1) ^ ((5 / 4 : ℝ))
      = ((n : ℝ) + 1) ^ ((3 / 2 : ℝ)) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    congr 1
    norm_num
  have heq : 4 * ((n : ℝ) + 1) ^ ((1 / 4 : ℝ)) / ((n : ℝ) + 1) ^ ((3 / 2 : ℝ))
      = 4 / ((n : ℝ) + 1) ^ ((5 / 4 : ℝ)) := by
    rw [div_eq_div_iff (ne_of_gt hYpos) (ne_of_gt hCpos)]
    linear_combination 4 * hAC
  unfold u
  rw [hX, hY, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), ← heq]
  exact div_le_div_of_nonneg_right (by linarith [hmono]) hYpos.le

private lemma summable_u : Summable u := by
  have h54 : Summable (fun n : ℕ ↦ (4 : ℝ) / |(n : ℝ) + 1| ^ ((5 / 4 : ℝ))) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (5 / 4)).mpr (by norm_num)
    have heq : (fun n : ℕ ↦ (4 : ℝ) / |(n : ℝ) + 1| ^ ((5 / 4 : ℝ)))
        = (fun n : ℕ ↦ 4 * (1 / |(n : ℝ) + 1| ^ ((5 / 4 : ℝ)))) := by
      funext n
      ring
    rw [heq]
    exact h.mul_left 4
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ u_le_rpow n) h54
  unfold u
  positivity

-- The unweighted summand, its derivative data, and the half-plane.
private noncomputable def P (n : ℕ) (z : ℂ) : ℂ := ∏ j ∈ Finset.Icc 1 n, ((j : ℂ) / (z + j))
private noncomputable def F (n : ℕ) (z : ℂ) : ℂ := (catalan n : ℂ) / 4 ^ n * P n z
private noncomputable def D (n : ℕ) (z : ℂ) : ℂ :=
  -(F n z) * (∑ j ∈ Finset.Icc 1 n, 1 / (z + (j : ℂ)))
private def halfPlane : Set ℂ := {z : ℂ | 0 < z.re}

private lemma F_eq_div (n : ℕ) (z : ℂ) (hz : ∀ j ∈ Finset.Icc 1 n, z + (j : ℂ) ≠ 0) :
    F n z = (catalan n : ℂ) / (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (z + j) / j) := by
  simp only [F, P, Finset.prod_div_distrib]
  have hj : (∏ j ∈ Finset.Icc 1 n, (j : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hmem
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hmem).1
    exact_mod_cast (by omega : j ≠ 0)
  have hzj : (∏ j ∈ Finset.Icc 1 n, (z + (j : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact hz
  have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hdiv : (∏ j ∈ Finset.Icc 1 n, (z + (j : ℂ))) / (∏ j ∈ Finset.Icc 1 n, (j : ℂ)) ≠ 0 :=
    div_ne_zero hzj hj
  field_simp

private lemma hasDerivAt_factor (j : ℕ) (z : ℂ) (hj : z + (j : ℂ) ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ (j : ℂ) / (w + j)) (-(j : ℂ) / (z + j) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w + (j : ℂ)) 1 z := (hasDerivAt_id' z).add_const (j : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ ((w + (j : ℂ))⁻¹)) (-1 / (z + j) ^ 2) z := h1.inv hj
  have h3 := h2.const_mul (j : ℂ)
  have heq : (fun w : ℂ ↦ (j : ℂ) / (w + j)) = (fun y : ℂ ↦ (j : ℂ) * ((y + j)⁻¹)) := by
    funext w
    rw [div_eq_mul_inv]
  have hval : (j : ℂ) * (-1 / (z + j) ^ 2) = -(j : ℂ) / (z + j) ^ 2 := by ring
  rw [heq]
  have h3' := h3
  rw [hval] at h3'
  exact h3'

private lemma hasDerivAt_P (n : ℕ) (z : ℂ) (hz : ∀ j ∈ Finset.Icc 1 n, z + (j : ℂ) ≠ 0) :
    HasDerivAt (P n) (-(P n z) * (∑ j ∈ Finset.Icc 1 n, 1 / (z + j))) z := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.Icc 1 n) (f := fun j w ↦ (j : ℂ) / (w + j))
    (f' := fun j ↦ -(j : ℂ) / (z + j) ^ 2) (x := z)
    (fun j hj ↦ hasDerivAt_factor j z (hz j hj))
  have hval : (∑ i ∈ Finset.Icc 1 n,
        (∏ j ∈ (Finset.Icc 1 n).erase i, (j : ℂ) / (z + j)) • (-(i : ℂ) / (z + i) ^ 2))
      = -(P n z) * (∑ j ∈ Finset.Icc 1 n, 1 / (z + j)) := by
    simp only [smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hP : P n z
        = ((j : ℂ) / (z + j)) * (∏ i ∈ (Finset.Icc 1 n).erase j, (i : ℂ) / (z + i)) := by
      unfold P
      rw [← Finset.mul_prod_erase _ _ hj]
    rw [hP]
    have hne := hz j hj
    field_simp
  rw [← hval]
  unfold P
  simpa only [smul_eq_mul] using h

private lemma hasDerivAt_F (n : ℕ) (z : ℂ) (hz : ∀ j ∈ Finset.Icc 1 n, z + (j : ℂ) ≠ 0) :
    HasDerivAt (F n) (D n z) z := by
  have hP := hasDerivAt_P n z hz
  have h := hP.const_mul ((catalan n : ℂ) / 4 ^ n)
  have hval : ((catalan n : ℂ) / 4 ^ n) * (-(P n z) * (∑ j ∈ Finset.Icc 1 n, 1 / (z + j)))
      = D n z := by
    simp only [D, F]
    ring
  rw [← hval]
  exact h

-- A digamma difference is the harmonic sum over the same range.
private lemma harmonic_gap (n : ℕ) (z : ℂ) (hz : z ∈ halfPlane) :
    Complex.digamma ((n : ℂ) + z + 1) - Complex.digamma (z + 1)
      = ∑ j ∈ Finset.Icc 1 n, 1 / (z + j) := by
  have hne : ∀ m : ℕ, ∀ k : ℕ, ((k : ℂ) + z + 1) ≠ -(m : ℂ) := by
    intro m k hcon
    have hre := congrArg Complex.re hcon
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.neg_re] at hre
    have hz' : (0 : ℝ) < z.re := hz
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
    simp only [Nat.cast_zero, zero_add, sub_self]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hrec := Complex.digamma_apply_add_one ((n : ℂ) + z + 1) (hne · n)
    have halign : ((n + 1 : ℕ) : ℂ) + z + 1 = ((n : ℂ) + z + 1) + 1 := by
      push_cast
      ring
    have hinv : ((n : ℂ) + z + 1)⁻¹ = 1 / (z + ((n + 1 : ℕ) : ℂ)) := by
      rw [inv_eq_one_div]
      congr 1
      push_cast
      ring
    rw [halign, hrec, hinv]
    linear_combination ih

private lemma isOpen_halfPlane : IsOpen halfPlane := by
  have heq : halfPlane = Complex.re ⁻¹' Set.Ioi 0 := rfl
  rw [heq]
  exact isOpen_Ioi.preimage Complex.continuous_re

private lemma convex_halfPlane : Convex ℝ halfPlane :=
  convex_halfSpace_gt (LinearMap.isLinearMap_of_compatibleSMul ℝ Complex.reLm) 0

private lemma isPreconnected_halfPlane : IsPreconnected halfPlane :=
  convex_halfPlane.isPreconnected

private lemma add_nat_ne_of_mem {z : ℂ} (hz : z ∈ halfPlane) (j : ℕ) : z + (j : ℂ) ≠ 0 := by
  intro hcon
  have hre := congrArg Complex.re hcon
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  have hz' : (0 : ℝ) < z.re := hz
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

private lemma norm_P_le_one (n : ℕ) (z : ℂ) (hz : z ∈ halfPlane) : ‖P n z‖ ≤ 1 := by
  unfold P
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun j hj ↦ norm_nonneg _) (fun j hj ↦ ?_)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hle : (j : ℝ) ≤ ‖z + (j : ℂ)‖ := by
    have hre : (j : ℝ) ≤ (z + (j : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]
      have hz' : (0 : ℝ) < z.re := hz
      linarith
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hne : z + (j : ℂ) ≠ 0 := add_nat_ne_of_mem hz j
  have hpos : (0 : ℝ) < ‖z + (j : ℂ)‖ := norm_pos_iff.mpr hne
  rw [norm_div, Complex.norm_natCast, div_le_one hpos]
  exact hle

private lemma norm_F_le (n : ℕ) (z : ℂ) (hz : z ∈ halfPlane) :
    ‖F n z‖ ≤ (catalan n : ℝ) / 4 ^ n := by
  have hP := norm_P_le_one n z hz
  have hcn : ‖((catalan n : ℂ) / 4 ^ n)‖ = (catalan n : ℝ) / 4 ^ n := by
    have e4 : ((4 : ℂ) ^ n) = (((4 ^ n : ℕ)) : ℂ) := by norm_cast
    rw [e4, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    norm_cast
  unfold F
  rw [norm_mul, hcn]
  have hnonneg : (0 : ℝ) ≤ (catalan n : ℝ) / 4 ^ n := by positivity
  calc ((catalan n : ℝ) / 4 ^ n) * ‖P n z‖ ≤ ((catalan n : ℝ) / 4 ^ n) * 1 :=
        mul_le_mul_of_nonneg_left hP hnonneg
    _ = (catalan n : ℝ) / 4 ^ n := by ring

private lemma norm_harmonic_sum_le (n : ℕ) (z : ℂ) (hz : z ∈ halfPlane) :
    ‖(∑ j ∈ Finset.Icc 1 n, (1 / (z + (j : ℂ)) : ℂ))‖
      ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by
  have hterm : ∀ j ∈ Finset.Icc 1 n, ‖(1 / (z + (j : ℂ)) : ℂ)‖ ≤ 1 / (j : ℝ) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hle : (j : ℝ) ≤ ‖z + (j : ℂ)‖ := by
      have hre : (j : ℝ) ≤ (z + (j : ℂ)).re := by
        rw [Complex.add_re, Complex.natCast_re]
        have hz' : (0 : ℝ) < z.re := hz
        linarith
      exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by linarith) hle
  calc ‖(∑ j ∈ Finset.Icc 1 n, (1 / (z + (j : ℂ)) : ℂ))‖
      ≤ ∑ j ∈ Finset.Icc 1 n, ‖(1 / (z + (j : ℂ)) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 n, (1 / (j : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := sum_Icc_inv_le n

private lemma norm_D_le (n : ℕ) (z : ℂ) (hz : z ∈ halfPlane) : ‖D n z‖ ≤ u n := by
  have hF := norm_F_le n z hz
  have hH := norm_harmonic_sum_le n z hz
  have hC := catalan_div_four_pow_le n
  have hD : ‖D n z‖
      = ‖F n z‖ * ‖(∑ j ∈ Finset.Icc 1 n, (1 / (z + (j : ℂ)) : ℂ))‖ := by
    unfold D
    rw [norm_mul, norm_neg]
  rw [hD]
  have hub : ‖F n z‖ * ‖(∑ j ∈ Finset.Icc 1 n, (1 / (z + (j : ℂ)) : ℂ))‖
      ≤ ((catalan n : ℝ) / 4 ^ n) * (4 * Real.sqrt (Real.sqrt (n : ℝ))) :=
    mul_le_mul hF hH (norm_nonneg _) (by positivity)
  refine hub.trans ?_
  unfold u
  have h4X : (0 : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by positivity
  calc ((catalan n : ℝ) / 4 ^ n) * (4 * Real.sqrt (Real.sqrt (n : ℝ)))
      ≤ (1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)))
        * (4 * Real.sqrt (Real.sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hC h4X
    _ = 4 * Real.sqrt (Real.sqrt (n : ℝ))
        / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by ring

private lemma summable_F (z : ℂ) (hz : z ∈ halfPlane) : Summable (fun n : ℕ ↦ F n z) := by
  have h32 : Summable (fun n : ℕ ↦ (1 : ℝ) / |(n : ℝ) + 1| ^ ((3 / 2 : ℝ))) :=
    (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)
  refine Summable.of_norm_bounded h32 (fun n ↦ ?_)
  have h1 := (norm_F_le n z hz).trans (catalan_div_four_pow_le n)
  have hbridge := inv_succ_sqrt_eq_rpow n
  rw [hbridge] at h1
  exact h1

private noncomputable def S (z : ℂ) : ℂ := ∑' n : ℕ, F n z

private lemma hasDerivAt_S (z : ℂ) (hz : z ∈ halfPlane) :
    HasDerivAt S (∑' n : ℕ, D n z) z := by
  have h1 : (1 : ℂ) ∈ halfPlane := by
    change (0 : ℝ) < (1 : ℂ).re
    rw [Complex.one_re]
    norm_num
  have hS := hasDerivAt_tsum_of_isPreconnected (u := u) (g := fun n z ↦ F n z)
    (g' := fun n z ↦ D n z) (t := halfPlane) summable_u
    isOpen_halfPlane isPreconnected_halfPlane
    (fun n y hy ↦ hasDerivAt_F n y (fun j hj ↦ add_nat_ne_of_mem hy j))
    (fun n y hy ↦ norm_D_le n y hy) h1 (summable_F 1 h1) hz
  exact hS

-- The half-plane where the complex digamma series converges.
private def halfPlaneOne : Set ℂ := {z : ℂ | 1 < z.re}

private lemma isOpen_halfPlaneOne : IsOpen halfPlaneOne := by
  have heq : halfPlaneOne = Complex.re ⁻¹' Set.Ioi 1 := rfl
  rw [heq]
  exact isOpen_Ioi.preimage Complex.continuous_re

private lemma convex_halfPlaneOne : Convex ℝ halfPlaneOne :=
  convex_halfSpace_gt (LinearMap.isLinearMap_of_compatibleSMul ℝ Complex.reLm) 1

private lemma isPreconnected_halfPlaneOne : IsPreconnected halfPlaneOne :=
  convex_halfPlaneOne.isPreconnected

-- The trigamma series is summable on the half-plane.
private lemma summable_trigamma (w : ℂ) :
    Summable (fun j : ℕ ↦ (1 / ((j : ℂ) + w) ^ 2 : ℂ)) := by
  have h := Complex.summable_norm_one_div_add_nat_succ_sq (w - 1)
  have hfun : ∀ k : ℕ, ((w : ℂ) - 1) + (((k + 1 : ℕ)) : ℂ) = (k : ℂ) + w := by
    intro k
    push_cast
    ring
  have h2 : Summable (fun j : ℕ ↦ ‖(1 / ((j : ℂ) + w) ^ 2 : ℂ)‖) := by
    simpa only [hfun] using h
  exact h2.of_norm

-- Termwise differentiation of the complex digamma series.
private lemma hasDerivAt_digammaSeriesFun (w : ℂ) (hw : w ∈ halfPlaneOne) :
    HasDerivAt Complex.digammaSeriesFun (∑' j : ℕ, 1 / ((j : ℂ) + w) ^ 2) w := by
  have hterm : ∀ j : ℕ, ∀ y ∈ halfPlaneOne,
      HasDerivAt (fun s : ℂ ↦ Complex.digammaSeriesTerm j s) (1 / ((j : ℂ) + y) ^ 2) y := by
    intro j y hy
    have hy' : (1 : ℝ) < y.re := hy
    have hne : (j : ℂ) + y ≠ 0 := by
      intro hcon
      have hre := congrArg Complex.re hcon
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have h1 : HasDerivAt (fun s : ℂ ↦ (j : ℂ) + s) 1 y :=
      (hasDerivAt_id' y).const_add (j : ℂ)
    have h2 := h1.inv hne
    have h3 := (hasDerivAt_const y (1 / ((j : ℂ) + 1))).sub h2
    have hval : (0 : ℂ) - -1 / ((j : ℂ) + y) ^ 2 = 1 / ((j : ℂ) + y) ^ 2 := by ring
    rw [hval] at h3
    have heq : (fun s : ℂ ↦ Complex.digammaSeriesTerm j s) =ᶠ[nhds y]
        (fun s : ℂ ↦ 1 / ((j : ℂ) + 1) - ((j : ℂ) + s)⁻¹) := by
      filter_upwards with s
      change 1 / ((j : ℂ) + 1) - 1 / ((j : ℂ) + s)
        = 1 / ((j : ℂ) + 1) - ((j : ℂ) + s)⁻¹
      simp only [one_div]
    exact h3.congr_of_eventuallyEq heq
  have hmaj : ∀ j : ℕ, ∀ y ∈ halfPlaneOne,
      ‖(1 / ((j : ℂ) + y) ^ 2 : ℂ)‖ ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
    intro j y hy
    have hy' : (1 : ℝ) < y.re := hy
    have hle : ((j : ℝ) + 1) ≤ ‖(j : ℂ) + y‖ := by
      have hre : ((j : ℝ) + 1) ≤ ((j : ℂ) + y).re := by
        rw [Complex.add_re, Complex.natCast_re]
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [norm_div, norm_one, norm_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)
  have hy0 : ((2 : ℝ) : ℂ) ∈ halfPlaneOne := by
    change (1 : ℝ) < (((2 : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    norm_num
  have hbase : Summable (fun j : ℕ ↦ Complex.digammaSeriesTerm j ((2 : ℝ) : ℂ)) :=
    Complex.summable_digammaSeriesTerm _ hy0
  have hvmaj : Summable (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    have heq : (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ 2)
        = (fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (2 : ℝ)) := by
      funext n
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
    rw [heq]
    exact h
  have hS := hasDerivAt_tsum_of_isPreconnected
    (u := fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ 2)
    (g := fun j s ↦ Complex.digammaSeriesTerm j s)
    (g' := fun j s ↦ 1 / ((j : ℂ) + s) ^ 2) (t := halfPlaneOne) hvmaj
    isOpen_halfPlaneOne isPreconnected_halfPlaneOne hterm hmaj hy0 hbase hw
  exact hS

-- The derivative of digamma is the trigamma series above `Re = 1`.
private lemma hasDerivAt_digamma_of_one_lt (w : ℂ) (hw : w ∈ halfPlaneOne) :
    HasDerivAt Complex.digamma (∑' j : ℕ, 1 / ((j : ℂ) + w) ^ 2) w := by
  have hS := hasDerivAt_digammaSeriesFun w hw
  have hS' : HasDerivAt (fun s ↦ Complex.digammaSeriesFun s - Real.eulerMascheroniConstant)
      (∑' j : ℕ, 1 / ((j : ℂ) + w) ^ 2) w :=
    hS.sub_const _
  have heq : Complex.digamma =ᶠ[nhds w]
      (fun s ↦ Complex.digammaSeriesFun s - Real.eulerMascheroniConstant) := by
    filter_upwards [isOpen_halfPlaneOne.mem_nhds hw] with s hs
    have hsum := (Complex.hasSum_digamma_series s hs).tsum_eq
    change Complex.digamma s
      = (∑' j : ℕ, Complex.digammaSeriesTerm j s) - Real.eulerMascheroniConstant
    rw [hsum]
    ring
  exact hS'.congr_of_eventuallyEq heq

-- Peeling the first trigamma term shifts the parameter down by one.
private lemma trigamma_shift (z : ℂ) :
    (∑' j : ℕ, 1 / ((j : ℂ) + z + 1) ^ 2) + 1 / z ^ 2
      = ∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2 := by
  have hsum : Summable (fun j : ℕ ↦ (1 / ((j : ℂ) + z) ^ 2 : ℂ)) :=
    summable_trigamma z
  have hmain := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
  have htsum := hmain.tsum_eq
  rw [Finset.sum_range_one] at htsum
  have hcongr : (∑' n : ℕ, (1 / ((n : ℂ) + z + 1) ^ 2 : ℂ))
      = ∑' n : ℕ, (1 / (((n + 1 : ℕ) : ℂ) + z) ^ 2 : ℂ) := by
    apply tsum_congr
    intro n
    congr 1
    congr 1
    push_cast
    ring
  simp only [Nat.cast_zero, zero_add] at htsum
  rw [hcongr]
  linear_combination htsum

private lemma add_half_mem (z : ℂ) (hz : z ∈ halfPlane) : z + 1 / 2 ∈ halfPlane := by
  have e : ((1 / 2 : ℂ)).re = 1 / 2 := by
    have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [hcast, Complex.ofReal_re]
  change (0 : ℝ) < (z + 1 / 2).re
  rw [Complex.add_re, e]
  have hz' : (0 : ℝ) < z.re := hz
  linarith

-- The derivative of digamma is the trigamma series on the half-plane.
private lemma hasDerivAt_digamma_of_pos (z : ℂ) (hz : z ∈ halfPlane) :
    HasDerivAt Complex.digamma (∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2) z := by
  have hz1 : z + 1 ∈ halfPlaneOne := by
    change (1 : ℝ) < (z + 1).re
    rw [Complex.add_re, Complex.one_re]
    have hz' : (0 : ℝ) < z.re := hz
    linarith
  have hbase := hasDerivAt_digamma_of_one_lt (z + 1) hz1
  have hcomp : HasDerivAt (fun s : ℂ ↦ Complex.digamma (s + 1))
      (∑' j : ℕ, 1 / ((j : ℂ) + z + 1) ^ 2) z := by
    have hc := hbase.comp z ((hasDerivAt_id' z).add_const 1)
    have hT : (∑' j : ℕ, (1 / ((j : ℂ) + (z + 1)) ^ 2 : ℂ))
        = ∑' j : ℕ, (1 / ((j : ℂ) + z + 1) ^ 2 : ℂ) := by
      apply tsum_congr
      intro j
      congr 1
      congr 1
      ring
    rw [mul_one, hT] at hc
    exact hc
  have hne : z ≠ 0 := by
    have h0 := add_nat_ne_of_mem hz 0
    simpa using h0
  have hinv : HasDerivAt (fun s : ℂ ↦ s⁻¹) (-1 / z ^ 2) z :=
    (hasDerivAt_id' z).inv hne
  have hsub := hcomp.sub hinv
  have hshift := trigamma_shift z
  have hval : (∑' j : ℕ, 1 / ((j : ℂ) + z + 1) ^ 2) - -1 / z ^ 2
      = ∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2 := by
    linear_combination hshift
  rw [hval] at hsub
  have heq : Complex.digamma =ᶠ[nhds z] (fun s : ℂ ↦ Complex.digamma (s + 1) - s⁻¹) := by
    filter_upwards [isOpen_halfPlane.mem_nhds hz] with s hs
    have hns : ∀ m : ℕ, s ≠ -(m : ℂ) := by
      intro m hcon
      have hre := congrArg Complex.re hcon
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have hs' : (0 : ℝ) < s.re := hs
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hrec := Complex.digamma_apply_add_one s hns
    have hrec2 : Complex.digamma s = Complex.digamma (s + 1) - s⁻¹ := by
      linear_combination -hrec
    exact hrec2
  exact hsub.congr_of_eventuallyEq heq

-- The unweighted sum in closed form.
private lemma S_eq (z : ℂ) (hz : z ∈ halfPlane) :
    S z = -2 * z * (Complex.digamma z - Complex.digamma (z + 1 / 2)) := by
  have h7 := tsum_catalan_div_four_pow_mul_binom (show (0 : ℝ) < z.re from hz)
  have hcongr : (∑' n : ℕ, F n z)
      = ∑' n : ℕ, ((catalan n : ℂ) / (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (z + j) / j)) := by
    apply tsum_congr
    intro n
    exact F_eq_div n z (fun j hj ↦ add_nat_ne_of_mem hz j)
  change (∑' n : ℕ, F n z) = _
  rw [hcongr]
  exact h7

-- The derivative of the closed form.
private lemma hasDerivAt_R (z : ℂ) (hz : z ∈ halfPlane) :
    HasDerivAt (fun w : ℂ ↦ -2 * w * (Complex.digamma w - Complex.digamma (w + 1 / 2)))
      (-2 * (Complex.digamma z - Complex.digamma (z + 1 / 2))
        + (-2 * z) * ((∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2)
          - (∑' j : ℕ, 1 / ((j : ℂ) + z + 1 / 2) ^ 2))) z := by
  have hz2 := add_half_mem z hz
  have hψ1 := hasDerivAt_digamma_of_pos z hz
  have hψ2 := (hasDerivAt_digamma_of_pos (z + 1 / 2) hz2).comp z
    ((hasDerivAt_id' z).add_const (1 / 2 : ℂ))
  have hT2 : (∑' j : ℕ, (1 / ((j : ℂ) + (z + 1 / 2)) ^ 2 : ℂ))
      = ∑' j : ℕ, (1 / ((j : ℂ) + z + 1 / 2) ^ 2 : ℂ) := by
    apply tsum_congr
    intro j
    congr 1
    congr 1
    ring
  rw [mul_one, hT2] at hψ2
  have hsub := hψ1.sub hψ2
  have hlin : HasDerivAt (fun w : ℂ ↦ -2 * w) (-2) z := by
    have h := (hasDerivAt_id' z).const_mul (-2 : ℂ)
    rw [mul_one] at h
    exact h
  have hmul := hlin.mul hsub
  exact hmul

-- Uniqueness of the derivative gives the differentiated identity.
private lemma deriv_eq (z : ℂ) (hz : z ∈ halfPlane) :
    (∑' n : ℕ, D n z) = -2 * (Complex.digamma z - Complex.digamma (z + 1 / 2))
        + (-2 * z) * ((∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2)
          - (∑' j : ℕ, 1 / ((j : ℂ) + z + 1 / 2) ^ 2)) := by
  have hS := hasDerivAt_S z hz
  have hR := hasDerivAt_R z hz
  have heq : (fun w : ℂ ↦ -2 * w * (Complex.digamma w - Complex.digamma (w + 1 / 2))) =ᶠ[nhds z]
      S := by
    filter_upwards [isOpen_halfPlane.mem_nhds hz] with w hw
    exact (S_eq w hw).symm
  have hS' := hS.congr_of_eventuallyEq heq
  exact hS'.unique hR

-- Each derivative is the summand times the harmonic gap.
private lemma D_eq (n : ℕ) (z : ℂ) (hz : z ∈ halfPlane) :
    D n z = F n z * ((Complex.digamma (z + 1) + Real.eulerMascheroniConstant)
      - (Complex.digamma ((n : ℂ) + z + 1) + Real.eulerMascheroniConstant)) := by
  have hgap := harmonic_gap n z hz
  have hval : ((Complex.digamma (z + 1) + Real.eulerMascheroniConstant)
      - (Complex.digamma ((n : ℂ) + z + 1) + Real.eulerMascheroniConstant))
      = -(∑ j ∈ Finset.Icc 1 n, 1 / (z + (j : ℂ))) := by
    linear_combination -hgap
  unfold D
  rw [hval]
  ring

private lemma summable_F_mul_const (z : ℂ) (hz : z ∈ halfPlane) (c : ℂ) :
    Summable (fun n : ℕ ↦ F n z * c) := (summable_F z hz).mul_right c

private lemma norm_H_le (n : ℕ) (z : ℂ) (hz : z ∈ halfPlane) :
    ‖(Complex.digamma ((n : ℂ) + z + 1) + Real.eulerMascheroniConstant : ℂ)‖
      ≤ ‖(Complex.digamma (z + 1) + Real.eulerMascheroniConstant : ℂ)‖
        + 4 * Real.sqrt (Real.sqrt (n : ℝ)) := by
  have hgap := harmonic_gap n z hz
  have hH : (Complex.digamma ((n : ℂ) + z + 1) + Real.eulerMascheroniConstant : ℂ)
      = (Complex.digamma (z + 1) + Real.eulerMascheroniConstant)
        + (∑ j ∈ Finset.Icc 1 n, 1 / (z + (j : ℂ))) := by
    linear_combination hgap
  rw [hH]
  exact (norm_add_le _ _).trans
    (add_le_add_right (norm_harmonic_sum_le n z hz) _)

private lemma summable_F_mul_H (z : ℂ) (hz : z ∈ halfPlane) :
    Summable (fun n : ℕ ↦ F n z
      * (Complex.digamma ((n : ℂ) + z + 1) + Real.eulerMascheroniConstant)) := by
  have h32 : Summable (fun n : ℕ ↦ ‖(Complex.digamma (z + 1)
      + Real.eulerMascheroniConstant : ℂ)‖ / |(n : ℝ) + 1| ^ ((3 / 2 : ℝ))) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)
    have heq : (fun n : ℕ ↦ ‖(Complex.digamma (z + 1)
        + Real.eulerMascheroniConstant : ℂ)‖ / |(n : ℝ) + 1| ^ ((3 / 2 : ℝ)))
        = (fun n : ℕ ↦ ‖(Complex.digamma (z + 1) + Real.eulerMascheroniConstant : ℂ)‖
          * (1 / |(n : ℝ) + 1| ^ ((3 / 2 : ℝ)))) := by
      funext n
      ring
    rw [heq]
    exact h.mul_left _
  have h54 : Summable (fun n : ℕ ↦ (4 : ℝ) / |(n : ℝ) + 1| ^ ((5 / 4 : ℝ))) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (5 / 4)).mpr (by norm_num)
    have heq : (fun n : ℕ ↦ (4 : ℝ) / |(n : ℝ) + 1| ^ ((5 / 4 : ℝ)))
        = (fun n : ℕ ↦ 4 * (1 / |(n : ℝ) + 1| ^ ((5 / 4 : ℝ)))) := by
      funext n
      ring
    rw [heq]
    exact h.mul_left _
  have hB := h32.add h54
  refine Summable.of_norm_bounded hB (fun n ↦ ?_)
  have hF := (norm_F_le n z hz).trans (catalan_div_four_pow_le n)
  have hH := norm_H_le n z hz
  have hbridge := inv_succ_sqrt_eq_rpow n
  have e1 : (1 : ℝ) / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))
      * ‖(Complex.digamma (z + 1) + Real.eulerMascheroniConstant : ℂ)‖
      = ‖(Complex.digamma (z + 1) + Real.eulerMascheroniConstant : ℂ)‖
        / |(n : ℝ) + 1| ^ ((3 / 2 : ℝ)) := by
    rw [hbridge]
    ring
  have e2 : (1 : ℝ) / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))
      * (4 * Real.sqrt (Real.sqrt (n : ℝ))) ≤ 4 / |(n : ℝ) + 1| ^ ((5 / 4 : ℝ)) := by
    have hu := u_le_rpow n
    have hueq : (1 : ℝ) / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))
        * (4 * Real.sqrt (Real.sqrt (n : ℝ))) = u n := by
      unfold u
      ring
    rw [hueq]
    exact hu
  calc ‖F n z * (Complex.digamma ((n : ℂ) + z + 1) + Real.eulerMascheroniConstant)‖
      = ‖F n z‖ * ‖(Complex.digamma ((n : ℂ) + z + 1)
        + Real.eulerMascheroniConstant : ℂ)‖ := norm_mul _ _
    _ ≤ (1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)))
        * (‖(Complex.digamma (z + 1) + Real.eulerMascheroniConstant : ℂ)‖
          + 4 * Real.sqrt (Real.sqrt (n : ℝ))) :=
        mul_le_mul hF hH (norm_nonneg _) (by positivity)
    _ = (1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)))
        * ‖(Complex.digamma (z + 1) + Real.eulerMascheroniConstant : ℂ)‖
        + (1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)))
          * (4 * Real.sqrt (Real.sqrt (n : ℝ))) := by ring
    _ ≤ (‖(Complex.digamma (z + 1) + Real.eulerMascheroniConstant : ℂ)‖
        / |(n : ℝ) + 1| ^ ((3 / 2 : ℝ))) + (4 / |(n : ℝ) + 1| ^ ((5 / 4 : ℝ))) := by
        rw [e1]
        exact add_le_add_right e2 _

-- Splitting the differentiated identity isolates the harmonic-weighted sum.
private lemma key_identity (z : ℂ) (hz : z ∈ halfPlane) :
    (∑' n : ℕ, F n z * (Complex.digamma ((n : ℂ) + z + 1) + Real.eulerMascheroniConstant))
      = (Complex.digamma (z + 1) + Real.eulerMascheroniConstant) * S z
        - (-2 * (Complex.digamma z - Complex.digamma (z + 1 / 2))
          + (-2 * z) * ((∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2)
            - (∑' j : ℕ, 1 / ((j : ℂ) + z + 1 / 2) ^ 2))) := by
  have hD := deriv_eq z hz
  have hsplit : (∑' n : ℕ, D n z)
      = (∑' n : ℕ, F n z * (Complex.digamma (z + 1) + Real.eulerMascheroniConstant))
        - (∑' n : ℕ, F n z * (Complex.digamma ((n : ℂ) + z + 1)
          + Real.eulerMascheroniConstant)) := by
    have h1 : ∀ n : ℕ, D n z
        = F n z * (Complex.digamma (z + 1) + Real.eulerMascheroniConstant)
        - F n z * (Complex.digamma ((n : ℂ) + z + 1) + Real.eulerMascheroniConstant) := by
      intro n
      rw [D_eq n z hz]
      ring
    have h2 := (summable_F_mul_const z hz
      (Complex.digamma (z + 1) + Real.eulerMascheroniConstant)).tsum_sub
      (summable_F_mul_H z hz)
    exact (tsum_congr h1).trans h2
  have hmul : (∑' n : ℕ, F n z * (Complex.digamma (z + 1) + Real.eulerMascheroniConstant))
      = (∑' n : ℕ, F n z) * (Complex.digamma (z + 1) + Real.eulerMascheroniConstant) :=
    tsum_mul_right
  have hSdef : (∑' n : ℕ, F n z) = S z := rfl
  rw [hsplit, hmul, hSdef] at hD
  linear_combination -hD

end tsum_catalan_mul_harmonic_div_four_pow_mul_binom

open tsum_catalan_mul_harmonic_div_four_pow_mul_binom

/-- **A Catalan series weighted by harmonic numbers of complex argument.** Let $z$ be a complex
number with $\operatorname{Re} z > 0$, let $\binom{n+z}{n} = \prod_{j=1}^{n} \frac{z + j}{j}$, let
$C_n$ be the $n$th Catalan number, $\psi$ the digamma function and $\gamma$ the Euler–Mascheroni
constant. Then
$$\sum_{n=0}^{\infty} \frac{C_n \bigl(\psi(n + z + 1) + \gamma\bigr)}{4^n \binom{n+z}{n}} =
2 \bigl(\psi(z) - \psi(z + \tfrac12)\bigr) \bigl(1 - z (\psi(z + 1) + \gamma)\bigr) +
2z \sum_{j=0}^{\infty} \Bigl(\frac{1}{(j + z)^2} - \frac{1}{(j + z + \frac12)^2}\Bigr).$$

In terms of $H_\alpha = \psi(\alpha + 1) + \gamma$, the summand is
$C_n H_{n+z} / (4^n \binom{n+z}{n})$.

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 4, identity (10)
(`integers-2025-A18-thm-4`). -/
public theorem tsum_catalan_mul_harmonic_div_four_pow_mul_binom {z : ℂ} (hz : 0 < z.re) :
    ∑' n : ℕ, (catalan n : ℂ) * (Complex.digamma (n + z + 1) + Real.eulerMascheroniConstant) /
        (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (z + j) / j) =
      2 * (Complex.digamma z - Complex.digamma (z + 1 / 2)) *
          (1 - z * (Complex.digamma (z + 1) + Real.eulerMascheroniConstant)) +
        2 * z * ∑' j : ℕ, (1 / ((j : ℂ) + z) ^ 2 - 1 / ((j : ℂ) + z + 1 / 2) ^ 2) := by
  have hz' : z ∈ halfPlane := hz
  have hkey := key_identity z hz'
  have hS := S_eq z hz'
  have hgap : (∑' j : ℕ, 1 / ((j : ℂ) + z) ^ 2) - (∑' j : ℕ, 1 / ((j : ℂ) + z + 1 / 2) ^ 2)
      = ∑' j : ℕ, (1 / ((j : ℂ) + z) ^ 2 - 1 / ((j : ℂ) + z + 1 / 2) ^ 2) := by
    have s1 : Summable (fun j : ℕ ↦ (1 / ((j : ℂ) + z) ^ 2 : ℂ)) := summable_trigamma z
    have heq : (fun j : ℕ ↦ (1 / ((j : ℂ) + z + 1 / 2) ^ 2 : ℂ))
        = (fun j : ℕ ↦ (1 / ((j : ℂ) + (z + 1 / 2)) ^ 2 : ℂ)) := by
      funext j
      congr 1
      congr 1
      ring
    have s2 : Summable (fun j : ℕ ↦ (1 / ((j : ℂ) + z + 1 / 2) ^ 2 : ℂ)) := by
      rw [heq]
      exact summable_trigamma _
    exact (s1.tsum_sub s2).symm
  have hLHS : (∑' n : ℕ, (catalan n : ℂ)
      * (Complex.digamma (n + z + 1) + Real.eulerMascheroniConstant)
        / (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (z + j) / j))
      = ∑' n : ℕ, F n z * (Complex.digamma ((n : ℂ) + z + 1)
        + Real.eulerMascheroniConstant) := by
    apply tsum_congr
    intro n
    have hF := F_eq_div n z (fun j hj ↦ add_nat_ne_of_mem hz' j)
    rw [hF]
    ring
  rw [hLHS, hkey, hS, hgap]
  ring

end MetaMathlibExt
