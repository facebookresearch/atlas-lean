/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Zero-free Taylor sections of the normalized square root of a trinomial

Multiplication by the square root of $1-z$ produces a series with nonpositive nonconstant
coefficients. Strict negativity of the tail also rules out zeros on the unit circle.
-/

public noncomputable section
namespace Complex.Kovalev
open Finset PowerSeries Filter
open scoped PowerSeries Polynomial Topology

private def bin (a : ℝ) : PowerSeries ℝ := rescale (-1 : ℝ) (PowerSeries.binomialSeries ℝ a)
private def Cser := bin (1 / 2)
private def Bser := expand 3 (by decide) Cser * bin (-1 / 2)
private def c (k : ℕ) := coeff k Cser
private def b (k : ℕ) := coeff k Bser
private lemma bin_add (u v : ℝ) : bin (u + v) = bin u * bin v := by simp [bin]
private lemma bin_const (a : ℝ) : constantCoeff (bin a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, bin, coeff_rescale]; simp
private lemma c_sq : Cser ^ 2 = 1 - X := by
  rw [Cser, pow_two, ← bin_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, bin]
  have h := PowerSeries.binomialSeries_nat (R := ℝ) (A := ℝ) 1
  norm_num at h; rw [h, map_add, map_one, rescale_X]; simp; ring
private lemma b_times_c : Bser * Cser = expand 3 (by decide) Cser := by
  rw [Bser, mul_assoc, Cser, ← bin_add]; norm_num [bin]
private lemma b_sq : Bser ^ 2 = 1 + X + X ^ 2 := by
  have nz : (1 - X : PowerSeries ℝ) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; simp at this
  apply mul_right_cancel₀ nz
  calc
    _ = (Bser * Cser) ^ 2 := by rw [mul_pow, c_sq]
    _ = 1 - X ^ 3 := by rw [b_times_c, ← map_pow, c_sq, map_sub, map_one, expand_X]
    _ = _ := by ring
private lemma b_zero : b 0 = 1 := by simp [b, Bser, Cser, coeff_zero_eq_constantCoeff_apply,
  constantCoeff_expand, bin_const]
private lemma c_zero : c 0 = 1 := by simp [c, Cser, coeff_zero_eq_constantCoeff_apply, bin_const]

private lemma ode_b : (1 + X + X ^ 2) * derivative Bser + (1 + X + X ^ 2) * derivative Bser =
    Bser + Bser * X + Bser * X := by
  have h := congrArg (derivative (R := ℝ)) b_sq
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, map_add, derivative_one, derivative_X,
    mul_one, zero_add] at h
  rw [← b_sq]; linear_combination Bser * h
private lemma b_one : b 1 = 1 / 2 := by
  have h := congrArg (coeff 0) ode_b
  simp only [add_mul, one_mul, coeff_zero_eq_constantCoeff_apply, map_add, map_mul, constantCoeff_X,
    map_pow, zero_mul, add_zero, mul_zero] at h
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative,
    ← coeff_zero_eq_constantCoeff_apply] at h
  have e : coeff 0 Bser = 1 := b_zero; norm_num [e] at h; dsimp [b]; linarith
private lemma b_rec (k : ℕ) : 2 * ((k : ℝ) + 2) * b (k + 2) =
    -(2 * k + 1) * b (k + 1) - (2 * k - 2) * b k := by
  have h := congrArg (coeff (k + 1)) ode_b
  simp only [add_mul, map_add, one_mul, coeff_succ_X_mul, coeff_succ_mul_X, coeff_derivative] at h
  have x2 : coeff (k + 1) (X ^ 2 * derivative Bser) = (k : ℝ) * b k := by
    cases k with
    | zero => simp [pow_two, mul_assoc, coeff_succ_X_mul]
    | succ k => simp [pow_two, mul_assoc, coeff_succ_X_mul, coeff_derivative, b]; ring
  rw [x2] at h; dsimp only [b] at h ⊢; push_cast at h; linear_combination h

-- The three recurrence steps (2.2)–(2.4), expressed in the positive variables A and B.
private lemma positive_block {k : ℕ} (hk : 1 ≤ k) (hA : 0 < b k) (hB : b k < b (k + 1)) :
    b (k + 2) < 0 ∧ 0 < b (k + 3) ∧ b (k + 3) < b (k + 4) := by
  let x : ℝ := k; let A := b k; let B := b (k + 1) - b k
  have xb : 1 ≤ x := by dsimp [x]; exact_mod_cast hk
  have ap : 0 < A := hA; have bp : 0 < B := sub_pos.mpr hB
  have r := b_rec k; have s := b_rec (k + 1); have t := b_rec (k + 2)
  push_cast at s t
  have e2 : (2 * x + 4) * b (k + 2) = -((4 * x - 1) * A + (2 * x + 1) * B) := by
    dsimp [x, A, B]; linear_combination r
  have e3 : ((2 * x + 4) * (2 * x + 6)) * b (k + 3) = (4 * x ^ 2 + 2 * x - 3) * A + 3 * B := by
    dsimp [x, A, B]; linear_combination (2 * (k : ℝ) + 4) * s - (2 * (k : ℝ) + 3) * r
  have e4 : ((2 * x + 4) * (2 * x + 6) * (2 * x + 8)) * (b (k + 4) - b (k + 3)) =
      9 * (2 * x + 3) * A + (8 * x ^ 3 + 36 * x ^ 2 + 28 * x - 27) * B := by
    dsimp [x, A, B]; linear_combination (2 * (k : ℝ) + 4) * (2 * k + 6) * t -
      (4 * k + 13) * (2 * k + 4) * s + ((4 * k + 13) * (2 * k + 3) - (2 * k + 2) * (2 * k + 6)) * r
  have xp : 0 < x := by linarith
  have ec : 0 < 4 * x ^ 2 + 2 * x - 3 := by nlinarith [sq_nonneg (x - 1)]
  have ed : 0 < 8 * x ^ 3 + 36 * x ^ 2 + 28 * x - 27 := by nlinarith [sq_nonneg x, pow_pos xp 3]
  refine ⟨?_, ?_, ?_⟩
  · have ne : 0 < (4 * x - 1) * A + (2 * x + 1) * B :=
      add_pos (mul_pos (by linarith) ap) (by positivity)
    by_contra! bad; have := mul_nonneg (by positivity : 0 ≤ 2 * x + 4) bad
    linarith only [this, e2, ne]
  · apply (mul_pos_iff_of_pos_left (by positivity : 0 < (2 * x + 4) * (2 * x + 6))).mp
    rw [e3]; positivity
  · apply sub_pos.mp
    apply (mul_pos_iff_of_pos_left (by positivity : 0 < (2*x+4)*(2*x+6)*(2*x+8))).mp
    rw [e4]; positivity
private lemma first_coeffs : b 2 = 3 / 8 ∧ b 3= -3 / 16 ∧ b 4 = 3 / 128 ∧ b 5 = 15 / 256 := by
  have h := b_rec 0; have i := b_rec 1; have j := b_rec 2; have k := b_rec 3
  norm_num [b_zero, b_one] at h i j k; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
private lemma block_sign (j : ℕ) :
    b (3 * j + 3) < 0 ∧ 0 < b (3 * j + 4) ∧ b (3 * j + 4) < b (3 * j + 5) := by
  induction j with
  | zero => norm_num [first_coeffs]
  | succ j ih =>
    convert positive_block (k := 3 * j + 4) (by omega) ih.2.1 ih.2.2 using 1
private lemma b_pos_mod {k : ℕ} (hk : ¬ 3 ∣ k) : 0 < b k := by
  by_cases small : k < 3
  · interval_cases k <;> norm_num [b_zero, b_one, first_coeffs]
  have e := block_sign ((k - 3) / 3)
  rcases (show k = 3 * ((k - 3) / 3) + 4 ∨ k = 3 * ((k - 3) / 3) + 5 by omega) with h|h
  · simpa only [← h] using e.2.1
  · simpa only [← h] using e.2.1.trans e.2.2

private lemma c_rec (k : ℕ) : (k + 1 : ℝ) * c (k + 1) = ((k : ℝ) - 1 / 2) * c k := by
  have eq := congrArg (derivative (R := ℝ)) c_sq
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, map_sub, derivative_one, derivative_X,
    zero_sub] at eq
  have e : derivative Cser * (1 - X) + derivative Cser * (1 - X) = -Cser := by
    rw [← c_sq]; linear_combination Cser * eq
  have z := congrArg (coeff k) e
  simp only [mul_sub, mul_one, map_add, map_sub, map_neg, coeff_derivative] at z
  have d : coeff k (derivative Cser * X) = (k : ℝ) * c k := by
    cases k with
    | zero => simp
    | succ k => simp [coeff_succ_mul_X, coeff_derivative, c]; ring
  rw [d] at z; dsimp [c] at z ⊢; linear_combination z / 2
private lemma c_neg (k : ℕ) : c (k + 1) < 0 := by
  induction k with
  | zero => have e := c_rec 0; norm_num [c_zero] at e; linarith
  | succ k ih =>
    have e := c_rec (k + 1); push_cast at e
    by_contra! h; have bad := mul_nonneg (by positivity : 0 ≤ (k : ℝ) + 1 + 1) h
    have positive : 0 < (k : ℝ) + 1 - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have good := mul_neg_of_pos_of_neg positive ih
    linarith only [e, bad, good]

-- The partial sums of the coefficients of the square root of 1−z decay to zero.
private def D (k : ℕ) := ∑ i ∈ range (k + 1), c i
private lemma mass_rec (k : ℕ) : D k = -(2 * ((k : ℝ) + 1)) * c (k + 1) := by
  induction k with
  | zero => have := c_rec 0; norm_num [D, c_zero] at *; linarith
  | succ k ih =>
    have e := c_rec (k + 1); push_cast at e
    rw [D, sum_range_succ]; change D k + c (k + 1) = _; rw [ih]; push_cast; linarith only [e]
private lemma c_mass : HasSum c 0 := by
  have dpos (k) : 0 < D k := by
    rw [mass_rec]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) (c_neg _)
  have step (k : ℕ) : 2 * ((k : ℝ) + 1) * D (k + 1) = (2 * k + 1) * D k := by
    have e := mass_rec k; rw [D, sum_range_succ]
    change 2 * ((k : ℝ) + 1) * (D k + c (k + 1)) = _; linear_combination e
  have bound (k : ℕ) : ((k : ℝ) + 1) * (D k) ^ 2 ≤ 1 := by
    induction k with
    | zero => norm_num [D, c_zero]
    | succ k ih =>
      have e := congrArg (fun v : ℝ ↦ v ^ 2) (step k); change (_ * _) ^ 2 = (_ * _) ^ 2 at e
      push_cast; apply (le_of_mul_le_mul_left (a := (2 * ((k : ℝ) + 1)) ^ 2) _ (by positivity))
      nlinarith only [e, mul_nonneg (show 0 ≤ 3 * (k : ℝ) + 2 by positivity) (sq_nonneg (D k)),
        mul_nonneg (sq_nonneg (2 * ((k : ℝ) + 1))) (sub_nonneg.mpr ih),
        congrArg (fun v : ℝ ↦ ((k : ℝ) + 2) * v) e]
  have lim : Tendsto D atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε he
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε ^ 2); refine ⟨K, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (dpos n)]
    have kε := (div_lt_iff₀ (sq_pos_of_pos he)).mp hK
    by_contra! bad; have b := bound n; have e := (sq_le_sq₀ he.le (dpos n).le).mpr bad
    have le : (K : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [b, kε, mul_nonneg (sub_nonneg.mpr le) (sq_nonneg ε),
      mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) (sub_nonneg.mpr e), sq_nonneg ε]
  have posSum : HasSum (fun k ↦ -c (k + 1)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (neg_pos.mpr (c_neg k)).le)]
    convert tendsto_const_nhds.sub lim (a := (1 : ℝ)) using 1
    · ext n; have e := sum_range_succ' c n
      simp only [sum_neg_distrib, D]; rw [e, c_zero]; ring
    · simp
  have s := posSum.neg; simp only [neg_neg] at s
  rw [← hasSum_nat_add_iff' 1]; simpa [c_zero] using s

private def fall (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fall x n * (x - n)
private def factors (a : ℝ) (n : ℕ) : ℝ[X] :=
  ∏ i ∈ range n, (Polynomial.X - Polynomial.C (a + i))
private lemma eval_factors (a x : ℝ) (n : ℕ) : (factors a n).eval x = fall (x - a) n := by
  induction n with
  | zero => simp [factors, fall]
  | succ n ih => simp only [factors, prod_range_succ, Polynomial.eval_mul] at ih ⊢
                 rw [ih, fall, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
private lemma factors_deg (a : ℝ) (n : ℕ) : (factors a n).IsMonicOfDegree n := by
  induction n with
  | zero => simp [factors]
  | succ n ih =>
    rw [factors, prod_range_succ]
    exact ih.mul ⟨Polynomial.natDegree_X_sub_C _, Polynomial.monic_X_sub_C _⟩
private def shifted (k s : ℕ) := if s ≤ k then c (k - s) else 0
private lemma shift_step (k s : ℕ) :
    shifted k (s + 1) * ((k : ℝ) - 3 / 2 - s) = shifted k s * ((k : ℝ) - s) := by
  rcases lt_trichotomy s k with h|rfl|h
  · have e := c_rec (k - (s + 1)); have a : k - (s + 1) + 1 = k - s := by omega
    rw [a, Nat.cast_sub (by omega : s + 1 ≤ k)] at e; push_cast at e
    simp only [shifted, ite_eq_left h.le, ite_eq_left (by omega : s + 1 ≤ k)]; linear_combination -e
  · simp [shifted]
  · simp [shifted, not_le.mpr h, show ¬s + 1 ≤ k by omega]
private lemma ratio (k s : ℕ) : shifted k s * fall ((k : ℝ) - 3 / 2) s = c k * fall k s := by
  induction s with
  | zero => simp [shifted, fall]
  | succ s ih =>
    simp only [fall]
    linear_combination fall ((k : ℝ) - 3 / 2) s * shift_step k s + ((k : ℝ) - s) * ih

private def gamma (n k : ℕ) := ∑ i ∈ range (n + 1), b i * shifted k i
-- Build the numerator in (3.3) by adjoining one term of the Taylor polynomial.
private def aux : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
    aux n * (Polynomial.X - Polynomial.C ((n : ℝ) + 3 / 2)) +
      Polynomial.C (b (n + 1)) * factors 0 (n + 1)
private lemma link (n k : ℕ) :
    gamma n k * fall ((k : ℝ) - 3 / 2) n = c k * (aux n).eval (k : ℝ) := by
  induction n with
  | zero => simp [gamma, b_zero, aux, fall, shifted]
  | succ n ih =>
    rw [gamma, sum_range_succ]; change (gamma n k + b (n + 1) * shifted k (n + 1)) * _ = _
    simp only [fall, aux, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, eval_factors, sub_zero]
    have r := ratio k (n + 1); rw [fall, fall] at r
    linear_combination ((k : ℝ) - 3 / 2 - n) * ih + b (n + 1) * r
private lemma gamma_low (n k : ℕ) (hk : k ≤ n) :
    gamma n k = coeff k (expand 3 (by decide) Cser) := by
  rw [← b_times_c, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold gamma
  calc
    _ = ∑ i ∈ range (k + 1), b i * shifted k i := by
      symm; apply sum_subset (range_mono (Nat.succ_le_succ hk)); intro i _ notin
      simp only [mem_range] at notin; simp [shifted, show ¬i ≤ k by omega]
    _ = _ := sum_congr rfl fun i hi ↦ by simp [shifted, Nat.le_of_lt_succ (mem_range.mp hi), b, c]
private lemma aux_size (n : ℕ) :
    (aux n).natDegree ≤ n ∧ (aux n).coeff n = ∑ i ∈ range (n + 1), b i := by
  induction n with
  | zero => simp [aux, b_zero]
  | succ n ih =>
    let q := aux n; let t := factors 0 (n + 1); have ht := factors_deg 0 (n + 1)
    have ld : (q * (Polynomial.X - Polynomial.C ((n : ℝ) + 3 / 2))).natDegree ≤ n + 1 := by
      apply (Polynomial.natDegree_mul_le).trans; rw [Polynomial.natDegree_X_sub_C]
      exact Nat.add_le_add_right ih.1 1
    constructor
    · rw [aux]; apply (Polynomial.natDegree_add_le ..).trans (max_le ld ?_)
      exact (Polynomial.natDegree_C_mul_le ..).trans ht.natDegree_eq.le
    · have one := ((Polynomial.isMonicOfDegree_iff ..).mp ht).2
      rw [aux, Polynomial.coeff_add, Polynomial.coeff_C_mul, one, mul_one, mul_sub,
        Polynomial.coeff_sub, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, Polynomial.coeff_eq_zero_of_natDegree_lt
          (by omega : (aux n).natDegree < n + 1),
        zero_mul, sub_zero, ih.2, sum_range_succ b (n + 1)]

private lemma gamma_low_nonpos (n k : ℕ) (kp : 0 < k) (kn : k ≤ n) : gamma n k ≤ 0 := by
  rw [gamma_low n k kn]; by_cases div : 3 ∣ k
  · obtain ⟨m, rfl⟩ := div; rw [coeff_expand_mul]; cases m with
    | zero => omega
    | succ m => exact (c_neg m).le
  · rw [coeff_expand_of_not_dvd _ _ _ div]

private lemma fall_positive (x : ℝ) (n : ℕ) (hx : ∀ j < n, 0 < x - j) : 0 < fall x n := by
  induction n with
  | zero => simp [fall]
  | succ n ih => exact mul_pos (ih (fun j hj ↦ hx j (by omega))) (hx n (by omega))
private lemma signed_product {s : Finset ℕ} {f : ℕ → ℝ}
    (hn : ∀ j ∈ s, f j ≠ 0) : 0 < (-1 : ℝ) ^ (s.filter (fun j ↦ f j < 0)).card * ∏ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have z := hn j (mem_insert_self ..); have pos := ih (fun i hi ↦ hn i (mem_insert_of_mem hi))
    rcases z.lt_or_gt with h|h
    · simp [filter_insert, h, hj, prod_insert, pow_succ]
      nlinarith only [mul_neg_of_neg_of_pos h pos]
    · simp [filter_insert, h.not_gt, hj, prod_insert]; nlinarith only [mul_pos h pos]

private lemma low_sample {i n : ℕ} (h : i < n) :
    0 ≤ (-1 : ℝ) ^ (n - i) * (aux n).eval ((i : ℝ) + 1) := by
  have nz (j : ℕ) (_ : j ∈ range n) : ((i : ℝ) + 1 - 3 / 2 - j) ≠ 0 := by
    rcases le_or_gt i j with le|gt
    · have cast : (i : ℝ) ≤ j := by exact_mod_cast le
      linarith
    · have cast : (j : ℝ) + 1 ≤ i := by exact_mod_cast gt
      linarith
  have filt : (range n).filter (fun j : ℕ ↦ (i : ℝ) + 1 - 3 / 2 - j < 0) = Ico i n := by
    ext j; simp only [mem_filter, mem_range, mem_Ico]; constructor
    · intro ⟨jn, small⟩; refine ⟨?_, jn⟩; by_contra! jj
      have : (j : ℝ) + 1 ≤ i := by exact_mod_cast jj
      linarith
    · intro ⟨ij, jn⟩; refine ⟨jn, ?_⟩; have : (i : ℝ) ≤ j := by exact_mod_cast ij
      linarith
  have prod := signed_product nz; rw [filt, Nat.card_Ico] at prod
  have fp (x : ℝ) (l : ℕ) : fall x l = ∏ j ∈ range l, (x - j) := by
    induction l with
    | zero => simp [fall]
    | succ k ih => rw [fall, prod_range_succ, ih]
  rw [← fp] at prod
  have eq := link n (i + 1); push_cast at eq
  have ne := c_neg i; have nn := gamma_low_nonpos n (i + 1) (by omega) h
  apply nonneg_of_mul_nonpos_right _ ne
  calc
    c (i + 1) * ((-1 : ℝ) ^ (n - i) * (aux n).eval ((i : ℝ) + 1)) =
        gamma n (i + 1) * ((-1 : ℝ) ^ (n - i) * fall ((i : ℝ) + 1 - 3 / 2) n) := by
      linear_combination -((-1 : ℝ) ^ (n - i)) * eq
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg nn prod.le

private lemma last_sample (n : ℕ) : ∃ x : ℝ, n < x ∧ x ≤ n + 1 ∧ 0 < (aux n).eval x := by
  by_cases div : 3 ∣ n
  · refine ⟨n + 1, by linarith, le_rfl, ?_⟩
    have h : ¬3 ∣ n + 1 := by omega
    have zero := gamma_low (n + 1) (n + 1) le_rfl
    rw [coeff_expand_of_not_dvd _ _ _ h] at zero
    have e : gamma (n + 1) (n + 1) = gamma n (n + 1) + b (n + 1) := by
      rw [gamma, sum_range_succ]; change gamma n (n + 1) + b (n + 1) * shifted (n + 1) (n + 1) = _
      simp [shifted, c_zero]
    have neg : gamma n (n + 1) < 0 := by linarith only [b_pos_mod h, e, zero]
    have eq := link n (n + 1); push_cast at eq
    have fs : 0 < fall ((n : ℝ) + 1 - 3 / 2) n := fall_positive _ _ (fun j hj ↦ by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      linarith)
    by_contra! bad; have nn := mul_nonneg_of_nonpos_of_nonpos (c_neg n).le bad
    linarith only [nn, eq, mul_neg_of_neg_of_pos neg fs]
  · refine ⟨n + 1 / 2, by linarith, by linarith, ?_⟩
    cases n with
    | zero => simp at div
    | succ n =>
      rw [aux, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, eval_factors, sub_zero]
      push_cast; rw [show (n : ℝ) + 1 + 1 / 2 - (n + 3 / 2) = 0 by ring, mul_zero, zero_add]
      apply mul_pos (b_pos_mod div) (fall_positive _ _ ?_); intro j hj
      have : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
      linarith

/-- Extrapolate alternating data at increasing nodes by the Lagrange formula. Each nonzero
summand has positive sign to the right, including the last term. -/
private lemma extrapolate {n : ℕ} (p : ℝ[X]) (d : p.natDegree ≤ n) (u : ℕ → ℝ)
    (inc : ∀ i j, i < j → j ≤ n → u i < u j) (sign : ∀ i ≤ n, 0 ≤ (-1 : ℝ) ^ (n - i) * p.eval (u i))
    (last : 0 < p.eval (u n)) : 0 < p.coeff n ∧ ∀ y≥u n, 0 < p.eval y := by
  classical
  let S := range (n + 1); let den (i : ℕ) := ∏ j ∈ S.erase i, (u i - u j)
  have inj : Set.InjOn u S := by
    intro i hi j hj e; change i ∈ range (n + 1) at hi; change j ∈ range (n + 1) at hj
    rcases lt_trichotomy i j with h|h|h
    · exact ((inc i j h (Nat.le_of_lt_succ (mem_range.mp hj))).ne e).elim
    · exact h
    · exact ((inc j i h (Nat.le_of_lt_succ (mem_range.mp hi))).ne e.symm).elim
  let v (i : ℕ) := p.eval (u i) / den i
  have dn (i) (hi : i ∈ S) : 0 < (-1 : ℝ) ^ (n - i) * den i := by
    have ne (j) (hj : j ∈ S.erase i) : u i - u j ≠ 0 := sub_ne_zero.mpr
      (inj.ne hi (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1))
    have pos := signed_product ne
    have filt : (S.erase i).filter (fun j ↦ u i - u j < 0) = Ico (i + 1) (n + 1) := by
      ext j; simp only [S, mem_filter, mem_erase, mem_range, sub_neg, mem_Ico]
      constructor
      · rintro ⟨⟨ne, hn⟩, lt⟩; refine ⟨?_, hn⟩; by_contra! bad
        have ji : j < i := by omega
        exact (inc _ _ ji (Nat.le_of_lt_succ (mem_range.mp hi))).asymm lt
      · rintro ⟨ij, jn⟩; exact ⟨⟨by omega, jn⟩, inc _ _ ij (by omega)⟩
    simpa only [filt, Nat.card_Ico, Nat.add_sub_add_right, den] using pos
  have vn (i) (hi : i ∈ S) : 0 ≤ v i := by
    have sg : (-1 : ℝ) ^ (n - i) ≠ 0 := by positivity
    have eq : v i = ((-1 : ℝ) ^ (n - i) * p.eval (u i)) / ((-1 : ℝ) ^ (n - i) * den i) := by
      dsimp [v]; rw [mul_div_mul_left _ _ sg]
    rw [eq]; exact div_nonneg (sign i (Nat.le_of_lt_succ (mem_range.mp hi))) (dn i hi).le
  have hn : n ∈ S := mem_range.mpr (Nat.lt_succ_self n)
  have vl : 0 < v n := div_pos last (by simpa using dn n hn)
  have pn : p≠0 := by intro e; simp [e] at last
  have interp := Lagrange.eq_interpolate (f := p) inj (by
    rw [Polynomial.degree_eq_natDegree pn]
    exact_mod_cast (show p.natDegree < S.card by dsimp [S]; simp; omega))
  rw [Lagrange.interpolate_apply] at interp
  constructor
  · have cf := congrArg (fun f : ℝ[X] ↦ f.coeff n) interp
    have vals (i) (hi : i ∈ S) :
        (Polynomial.C (p.eval (u i)) * Lagrange.basis S u i).coeff n = v i := by
      rw [Polynomial.coeff_C_mul]; have size := Lagrange.natDegree_basis inj hi
      have de : (Lagrange.basis S u i).natDegree = n := by simpa [S] using size
      rw [← de, Polynomial.coeff_natDegree, Lagrange.leadingCoeff_basis inj hi]; rfl
    rw [Polynomial.finsetSum_coeff, sum_congr rfl vals] at cf
    rw [cf]; exact sum_pos' vn ⟨n, hn, vl⟩
  · intro y hy; have ev := congrArg (Polynomial.eval y) interp
    let num (i : ℕ) := ∏ j ∈ S.erase i, (y - u j)
    have vals (i) (_ : i ∈ S) :
        (Polynomial.C (p.eval (u i)) * Lagrange.basis S u i).eval y = v i * num i := by
      simp only [v, num, den, div_eq_mul_inv, Lagrange.basis, Lagrange.basisDivisor,
        Polynomial.eval_prod,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        prod_mul_distrib, prod_inv_distrib]; ring
    rw [Polynomial.eval_finsetSum, sum_congr rfl vals] at ev; rw [ev]
    apply sum_pos' _ ⟨n, hn, mul_pos vl (prod_pos fun j hj ↦ sub_pos.mpr ((inc j n
      (by have := mem_range.mp (mem_erase.mp hj).2; have := (mem_erase.mp hj).1; omega)
      le_rfl).trans_le hy))⟩
    intro i hi; apply mul_nonneg (vn _ hi) (prod_nonneg ?_); intro j hj
    have jl : j ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)
    rcases jl.eq_or_lt with rfl|lt
    · exact sub_nonneg.mpr hy
    · exact sub_nonneg.mpr ((inc j n lt le_rfl).le.trans hy)

-- Use the n integer samples and one strictly positive sample just beyond the last integer.
private lemma positive_tail (n : ℕ) : 0 < (∑ i ∈ range (n + 1), b i) ∧ ∀ k > n, gamma n k < 0 := by
  obtain ⟨t, nt, tn, top⟩ := last_sample n
  let u (i : ℕ) := if i = n then t else (i : ℝ) + 1
  have inc (i j : ℕ) (ij : i < j) (jn : j ≤ n) : u i < u j := by
    dsimp [u]; rw [ite_eq_right (by omega : i ≠ n)]; split_ifs with e
    · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i + 1 ≤ n)
      linarith
    · exact_mod_cast (by omega : i + 1 < j + 1)
  have sign (i : ℕ) (hi : i ≤ n) : 0 ≤ (-1 : ℝ) ^ (n - i) * (aux n).eval (u i) := by
    rcases hi.eq_or_lt with rfl|lt
    · simpa [u] using top.le
    · simpa [u, lt.ne] using low_sample lt
  have e := extrapolate (aux n) (aux_size n).1 u inc sign (by simpa [u] using top)
  refine ⟨(aux_size n).2 ▸ e.1, fun k hk ↦ ?_⟩
  have pos := e.2 (k : ℝ) (by simp only [u, ite_true]; exact tn.trans (by exact_mod_cast hk))
  have cf : c k < 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); exact c_neg j
  have fs : 0 < fall ((k : ℝ) - 3 / 2) n := fall_positive _ _ (fun j hj ↦ by
    have : (j : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : j + 2 ≤ k)
    linarith)
  by_contra! bad; have := mul_nonneg bad fs.le
  linarith only [this, link n k, mul_neg_of_neg_of_pos cf pos]

private lemma shift_hasSum {z v : ℂ} (hz : HasSum (fun k ↦ (c k : ℂ) * z ^ k) v) (s : ℕ) :
    HasSum (fun k ↦ (shifted k s : ℂ) * z ^ k) (v * z ^ s) := by
  apply (hasSum_nat_add_iff' s).mp
  have head : ∑ i ∈ range s, (shifted i s : ℂ) * z ^ i = 0 := sum_eq_zero fun i hi ↦ by
    simp [shifted, not_le.mpr (mem_range.mp hi)]
  rw [head, sub_zero]
  simpa only [shifted, Nat.le_add_left, ite_true, Nat.add_sub_cancel, pow_add, mul_assoc]
    using hz.mul_right (z ^ s)

private lemma product_hasSum {z v : ℂ} (hz : HasSum (fun k ↦ (c k : ℂ) * z ^ k) v) (n : ℕ) :
    HasSum (fun k ↦ (gamma n k : ℂ) * z ^ k) ((∑ i ∈ range (n + 1), (b i : ℂ) * z ^ i) * v) := by
  have e := hasSum_sum (s := range (n + 1)) (fun i _ ↦ (shift_hasSum hz i).mul_left (b i : ℂ))
  rw [sum_mul]; convert e using 1
  · funext k; simp [gamma, sum_mul, mul_assoc]
  · apply sum_congr rfl; intro i _; ring

private lemma section_ne_zero (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∑ i ∈ range (n + 1), (b i : ℂ) * z ^ i) ≠ 0 := by
  intro root
  obtain ⟨atOne, tail⟩ := positive_tail n
  have not1 : z≠1 := by
    intro h; subst z; simp only [one_pow, mul_one, ← ofReal_sum, ofReal_eq_zero] at root
    exact atOne.ne' root
  have summ := c_mass.summable.abs.of_norm_bounded (f := fun k : ℕ ↦ (c k : ℂ) * z ^ k) (fun k ↦ by
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz))
  have h := product_hasSum summ.hasSum n; rw [root, zero_mul] at h
  have one : HasSum (fun k ↦ (c k : ℂ) * (1 : ℂ) ^ k) 0 := by
    simpa using (Complex.hasSum_ofReal.mpr c_mass)
  have h1 := product_hasSum one n
  have sum0 : HasSum (fun k ↦ gamma n k) 0 := by simpa using Complex.hasSum_re h1
  have diff : HasSum (fun k ↦ gamma n k * ((z ^ k).re - 1)) 0 := by
    simpa [mul_sub, Complex.mul_re] using (Complex.hasSum_re h).sub sum0
  have non (k) : 0 ≤ gamma n k * ((z ^ k).re - 1) := by
    rcases k with _|k
    · simp
    · apply mul_nonneg_of_nonpos_of_nonpos
      · rcases le_or_gt (k + 1) n with le|gt
        · exact gamma_low_nonpos _ _ (by omega) le
        · exact (tail _ gt).le
      · apply sub_nonpos.mpr; apply (re_le_norm _).trans
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have powers (k : ℕ) (hn : n < k) : z ^ k = 1 := by
    have le := diff.summable.le_tsum k (fun j _ ↦ non j)
    rw [diff.tsum_eq] at le
    have eq := (non k).antisymm' le
    have re : (z ^ k).re = 1 := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (tail _ hn).ne)
    have nb : ‖z ^ k‖≤1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    have ns := normSq_eq_norm_sq (z ^ k); rw [normSq_apply, re] at ns
    apply Complex.ext re; change (z ^ k).im = 0
    nlinarith only [ns, mul_nonneg (sub_nonneg.mpr nb)
      (add_nonneg (by norm_num : 0 ≤ (1 : ℝ)) (norm_nonneg (z ^ k)))]
  have p1 := powers (n + 1) (by omega); have p2 := powers (n + 1 + 1) (by omega)
  rw [pow_succ, p1, one_mul] at p2; exact not1 p2

private def jet (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial
private lemma jet_poly (p : ℂ[X]) : jet p.eval = (p : PowerSeries ℂ) := by
  ext k; rw [jet, coeff_mk, Polynomial.coeff_coe]
  have h (n : ℕ) : iteratedDeriv n p.eval = (Polynomial.derivative^[n] p).eval := by
    induction n with
    | zero => simp
    | succ j ih =>
      funext w; rw [iteratedDeriv_succ, ih, Polynomial.deriv, Function.iterate_succ_apply']
  rw [h]; change (Polynomial.derivative^[k] p).eval 0 / _ = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul, Nat.factorial_ne_zero]
private lemma jet_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun z ↦ f z * g z) = jet f * jet g := by
  ext n; rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [jet, coeff_mk, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, sum_div]
  apply sum_congr rfl; intro k hk
  have fac : (n.choose k : ℂ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  have nz (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [nz]; linear_combination (iteratedDeriv k f 0 * iteratedDeriv (n - k) g 0) * fac
private lemma jet_germ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (one : f 0 = 1)
    (sq : ∀ᶠ z in 𝓝 (0 : ℂ), f z ^ 2 = 1 + z + z ^ 2) : jet f = PowerSeries.map ofRealHom Bser := by
  let q : ℂ[X] := 1 + Polynomial.X + Polynomial.X ^ 2
  have e : jet (fun z ↦ f z * f z) = jet q.eval := by
    ext k; simp only [jet, coeff_mk]; congr 1; apply Filter.EventuallyEq.iteratedDeriv_eq
    exact sq.mono fun z hz ↦ by simpa [q, pow_two] using hz
  rw [jet_mul hf hf, jet_poly] at e
  have same : (jet f) ^ 2 = (PowerSeries.map ofRealHom Bser) ^ 2 := by
    rw [pow_two, e, ← map_pow, b_sq]; simp [q, map_X]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with a|neg
  · exact a
  · have u := congrArg (coeff 0) neg
    have b0 : coeff 0 Bser = 1 := b_zero
    change coeff 0 (jet f) = coeff 0 (-(PowerSeries.map ofRealHom Bser)) at u
    rw [map_neg, coeff_map, b0, map_one, jet, coeff_mk] at u; norm_num [one] at u

end Complex.Kovalev

namespace Complex
open Finset Filter Kovalev
open scoped Topology

/-- **Coefficients of the normalized trinomial square root.** With $b_0=1$ and $b_1=1/2$,
set $2(k+2)b_{k+2}=-(2k+1)b_{k+1}-(2k-2)b_k$. This is the coefficient recurrence for the
Taylor series at zero of the branch of $\sqrt{1+z+z^2}$ equal to one there.

Source: L. V. Kovalev, *Sharp bounds for some segments of bounded power series*, Arkiv för
Matematik 64 (2026), no. 2, 273–282, [DOI](https://doi.org/10.4310/ARKIV.2026.v64.n2.a4),
read in [arXiv:2507.04544v1](https://arxiv.org/pdf/2507.04544v1), Lemma 2.1, (2.1), pp. 4–5. -/
@[expose] noncomputable def trinomialSqrtCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | k + 2 => (-(2 * (k : ℝ) + 1) * trinomialSqrtCoeff (k + 1) -
      (2 * k - 2) * trinomialSqrtCoeff k) / (2 * (k + 2))

private lemma trinomialSqrtCoeff_eq (n : ℕ) : trinomialSqrtCoeff n = b n := by
  induction n using Nat.twoStepInduction with
  | zero => exact b_zero.symm
  | one => exact b_one.symm
  | more k ih ih' =>
    rw [trinomialSqrtCoeff, ih, ih', div_eq_iff (by positivity)]; linear_combination -(b_rec k)

/-- **Kovalev's zero-free Taylor sections.** Let $f$ be holomorphic near zero, with $f(0)=1$
and $f(z)^2=1+z+z^2$ near zero. Its Taylor coefficients are the real numbers $b_k$ defined
by `trinomialSqrtCoeff`. For every $n\ge0$ the Taylor polynomial $\sum_{k=0}^n b_k z^k$
has no zeros anywhere on the closed unit disk, including its boundary.

Source: L. V. Kovalev, *Sharp bounds for some segments of bounded power series*, Arkiv för
Matematik 64 (2026), no. 2, 273–282, [DOI](https://doi.org/10.4310/ARKIV.2026.v64.n2.a4),
read in [arXiv:2507.04544v1](https://arxiv.org/pdf/2507.04544v1), Theorem 1.1, p. 1,
Lemmas 2.1–2.3, pp. 4–6, and Lemma 3.1, Proposition 3.2 and the proof, pp. 7–9. -/
theorem kovalev_trinomial_sections {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (one : f 0 = 1)
    (sq : ∀ᶠ z in 𝓝 (0 : ℂ), f z ^ 2 = 1 + z + z ^ 2) :
    (∀ k, iteratedDeriv k f 0 / (k.factorial : ℂ) = (trinomialSqrtCoeff k : ℂ)) ∧
    ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ 1 →
      (∑ k ∈ range (n + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) * z ^ k) ≠ 0 := by
  have co (k : ℕ) := congrArg (PowerSeries.coeff k) (jet_germ hf one sq)
  simp only [jet, PowerSeries.coeff_mk, PowerSeries.coeff_map, ofRealHom_eq_coe] at co
  constructor
  · intro k; rw [trinomialSqrtCoeff_eq]; exact co k
  · intro n z hz; simpa only [co,b] using section_ne_zero n hz

end Complex
