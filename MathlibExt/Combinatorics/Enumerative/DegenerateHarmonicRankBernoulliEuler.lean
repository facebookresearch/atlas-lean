/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DegenerateHarmonicRiordan
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Degenerate Bernoulli and Euler rank-harmonic sums

Substitution of the degenerate logarithm into the Bernoulli and Euler generating series reduces
both weighted rank sums to partial sums of coefficients.

## References

* Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and Their
  Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, Theorem 8 (pp. 9–10).
  https://math.colgate.edu/~integers/y41/y41.pdf
-/

namespace MetaMathlibExt

open PowerSeries

private noncomputable abbrev logSeries (lam α : ℝ) := mk (degenerateHarmonicTerm lam α)

private noncomputable abbrev bernoulliDenom (lam : ℝ) : PowerSeries ℝ :=
  mk fun k => generalizedFallingFactorial 1 lam (k + 1) / (k + 1).factorial

private noncomputable abbrev eulerSeries (lam : ℝ) : PowerSeries ℝ :=
  C 2 * (degenerateExpSeries lam + 1)⁻¹

private noncomputable def partialCoeffs (n : ℕ) (f : PowerSeries ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), coeff j f

private lemma partialCoeffs_ext {f g : PowerSeries ℝ}
    (h : ∀ n, partialCoeffs n f = partialCoeffs n g) : f = g := by
  ext n
  cases n with
  | zero => simpa [partialCoeffs] using h 0
  | succ n =>
    have hs := h (n + 1)
    simp only [partialCoeffs, Finset.sum_range_succ _ (n + 1)] at hs
    change partialCoeffs n f + coeff (n + 1) f = partialCoeffs n g + coeff (n + 1) g at hs
    rw [h n] at hs
    exact add_left_cancel hs

-- Equation (18): the zero constant term bounds the ranks visible in each coefficient.
private lemma rankSum_subst_negLog (lam α : ℝ) (n : ℕ) (f : PowerSeries ℝ) :
    partialCoeffs n (subst (-logSeries lam α) f) =
      (∑ k ∈ Finset.Icc 1 n,
        coeff k f * ((-1 : ℝ) ^ k * degenerateHarmonicRank lam α n (k - 1))) + coeff 0 f := by
  let L := logSeries lam α
  have h₀ : constantCoeff (-L) = 0 := by simp [L, degenerateHarmonicTerm_zero]
  have hb := HasSubst.of_constantCoeff_zero' h₀
  have h : partialCoeffs n (subst (-L) f) =
      ∑ k ∈ Finset.range (n + 1), coeff k f * partialCoeffs n ((-L) ^ k) := by
    unfold partialCoeffs
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [coeff_subst' hb]
    simp only [smul_eq_mul]
    apply finsum_eq_sum_of_support_subset
    intro k hk
    by_contra hk'
    have hjn := Finset.mem_range.mp hj
    have hkn : ¬ k < n + 1 := fun h => hk' (Finset.mem_range.mpr h)
    have hz := nat_le_order_iff.mp (le_order_pow_of_constantCoeff_eq_zero k h₀) j (by omega)
    exact hk (by simp [hz])
  rw [h, Finset.sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [pow_zero, partialCoeffs, coeff_one, Finset.sum_ite_eq', Finset.mem_range,
    Nat.zero_lt_succ, ite_true, mul_one, Nat.add_comm 1]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [degenerateHarmonicRank, Nat.add_sub_cancel]
  have hp : (-L) ^ (k + 1) = C ((-1 : ℝ) ^ (k + 1)) * L ^ (k + 1) := by
    rw [map_pow, ← mul_pow]
    simp
  simp only [hp, coeff_C_mul, ← Finset.mul_sum]
  rfl

private lemma exp_sub_one_subst_negLog {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    subst (-logSeries lam α) (degenerateExpSeries lam - 1) = C (-(1 / α)) * X := by
  have h₀ : coeff 0 (degenerateExpSeries lam - 1) = 0 := by
    simp [coeff_zero_eq_constantCoeff, constantCoeff_degenerateExpSeries]
  apply partialCoeffs_ext
  intro n
  rw [rankSum_subst_negLog, h₀, add_zero]
  cases n with
  | zero => simp [partialCoeffs, coeff_C_mul]
  | succ n =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [Nat.add_comm 1, Nat.add_sub_cancel]
    have hpartial : partialCoeffs (n + 1) (C (-(1 / α)) * X) = -(1 / α) := by
      simp [partialCoeffs, coeff_C_mul, coeff_X, show 1 < n + 1 + 1 by omega]
    rw [hpartial, ← degenerateHarmonicRank_shifted_exp_weighted_sum hlam hα n,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_sub, coeff_one, Nat.add_one_ne_zero, ite_false, sub_zero,
      degenerateExpSeries, coeff_mk, pow_succ (-1 : ℝ) k]
    ring

private lemma bernoulliSeries_mul_exp_sub_one (lam : ℝ) :
    (bernoulliDenom lam)⁻¹ * (degenerateExpSeries lam - 1) = X := by
  have hfactor : degenerateExpSeries lam - 1 = bernoulliDenom lam * X := by
    ext (_ | n)
    · simp [coeff_zero_eq_constantCoeff, constantCoeff_degenerateExpSeries]
    · simp [degenerateExpSeries, bernoulliDenom, coeff_one]
  have h₀ : constantCoeff (bernoulliDenom lam) ≠ 0 := by
    simp [bernoulliDenom, generalizedFallingFactorial]
  rw [hfactor, ← mul_assoc, PowerSeries.inv_mul_cancel _ h₀, one_mul]

private lemma bernoulliSeries_subst_coeff {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (j : ℕ) :
    coeff j (subst (-logSeries lam α) (bernoulliDenom lam)⁻¹) =
      α * coeff (j + 1) (logSeries lam α) := by
  have hb : HasSubst (-logSeries lam α) :=
    HasSubst.of_constantCoeff_zero' (by simp [degenerateHarmonicTerm_zero])
  have h := congrArg (subst (-logSeries lam α)) (bernoulliSeries_mul_exp_sub_one lam)
  rw [subst_mul hb, exp_sub_one_subst_negLog hlam hα, subst_X hb] at h
  have hj := congrArg (coeff (j + 1)) h
  rw [← mul_assoc, coeff_succ_mul_X, coeff_mul_C, map_neg] at hj
  field_simp [hα.ne'] at hj
  linarith only [hj]

private lemma eulerSeries_subst_coeff {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (j : ℕ) :
    coeff j (subst (-logSeries lam α) (eulerSeries lam)) = (2 * α)⁻¹ ^ j := by
  let L := logSeries lam α
  let E := degenerateExpSeries lam
  let S := subst (-L) (eulerSeries lam)
  have hb : HasSubst (-L) :=
    HasSubst.of_constantCoeff_zero' (by simp [L, degenerateHarmonicTerm_zero])
  have h₀ : constantCoeff (E + 1) ≠ 0 := by
    norm_num [E, constantCoeff_degenerateExpSeries]
  have hp : eulerSeries lam * (E + 1) = C 2 := by
    rw [eulerSeries, mul_assoc, PowerSeries.inv_mul_cancel _ h₀, mul_one]
  have hd : subst (-L) (E + 1) = C 2 - C (1 / α) * X := by
    have he : E + 1 = (E - 1) + C 2 := by rw [map_ofNat]; ring
    rw [he, subst_add hb, exp_sub_one_subst_negLog hlam hα, subst_C, map_neg, neg_mul,
      neg_add_eq_sub]
    rfl
  have hs : S * (C 2 - C (1 / α) * X) = C 2 := by
    rw [← hd]
    change subst (-L) (eulerSeries lam) * subst (-L) (E + 1) = C 2
    rw [← subst_mul hb, hp, subst_C]
    rfl
  change coeff j S = _
  induction j with
  | zero =>
    have h := congrArg (coeff 0) hs
    simp only [mul_sub, ← mul_assoc, map_sub, coeff_mul_C, coeff_zero_mul_X, sub_zero,
      coeff_zero_eq_constantCoeff, constantCoeff_C] at h
    simp only [pow_zero, coeff_zero_eq_constantCoeff]
    linarith only [h]
  | succ j ih =>
    have h := congrArg (coeff (j + 1)) hs
    simp only [mul_sub, ← mul_assoc, map_sub, coeff_mul_C, coeff_succ_mul_X, coeff_C,
      Nat.add_one_ne_zero, ite_false, ih] at h
    rw [pow_succ, mul_inv_rev]
    rw [one_div] at h
    ring_nf at h ⊢
    linarith only [h]

private lemma neg_sum_inv_pow_Icc {α : ℝ} (hα : 0 < α) (hne : α ≠ 1 / 2) (n : ℕ) :
    -(∑ k ∈ Finset.Icc 1 n, (2 * α)⁻¹ ^ k) = (((2 * α) ^ n)⁻¹ - 1) / (2 * α - 1) := by
  let a := 2 * α
  have ha₀ : a ≠ 0 := by positivity
  have ha₁ : a - 1 ≠ 0 := by
    dsimp [a]
    exact sub_ne_zero.mpr (fun h => hne (by linarith only [h]))
  change -(∑ k ∈ Finset.Icc 1 n, a⁻¹ ^ k) = ((a ^ n)⁻¹ - 1) / (a - 1)
  apply (eq_div_iff ha₁).2
  rw [neg_mul, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  have hsum : (∑ k ∈ Finset.range n, a⁻¹ ^ (1 + k)) =
      (∑ k ∈ Finset.range n, a⁻¹ ^ k) * a⁻¹ := by
    simp only [pow_add, pow_one, Finset.sum_mul, mul_comm (a⁻¹)]
  rw [hsum, mul_assoc, show a⁻¹ * (a - 1) = -(a⁻¹ - 1) by
    rw [mul_sub, inv_mul_cancel₀ ha₀, mul_one, neg_sub], mul_neg, neg_neg,
    geom_sum_mul, inv_pow]

-- The coefficient calculation also covers `n = 0`; keep the source's positive-index statement.
set_option linter.unusedVariables false in
/-- **Degenerate Bernoulli and Euler sums of higher-rank degenerate harmonic numbers.** Let
$\lambda > 0$ and $\alpha > 0$ be real and let $n \ge 1$ be an integer. Write $\beta_{k,\lambda}$
and $\varepsilon_{k,\lambda}$ for the degenerate Bernoulli and Euler numbers,
$H_{m,\lambda}(\alpha)$ for the generalized degenerate harmonic numbers, and
$H_\lambda(m, r, \alpha)$ for the generalized degenerate harmonic numbers of rank $r$. Then
$\sum_{k=1}^{n} (-1)^k \beta_{k,\lambda} H_\lambda(n, k - 1, \alpha) / k! =
\alpha H_{n+1,\lambda}(\alpha) - 1$, and if moreover $\alpha \ne 1/2$, then
$\sum_{k=1}^{n} (-1)^{k+1} \varepsilon_{k,\lambda} H_\lambda(n, k - 1, \alpha) / k! =
((2\alpha)^{-n} - 1) / (2\alpha - 1)$.

Source: Ömer Duran, Neşe Ömür and Sibel Koparal, *Generalized Degenerate Harmonic Numbers and
Their Applications with Riordan Arrays*, INTEGERS 24 (2024), Article A41, Theorem 8
(`integers-2024-A41-thm-8`). -/
public theorem degenerateHarmonicRank_bernoulli_euler_sums {lam α : ℝ} (hlam : 0 < lam)
    (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ k * degenerateBernoulli lam k * degenerateHarmonicRank lam α n (k - 1) /
          k.factorial =
      α * generalizedDegenerateHarmonic lam α (n + 1) - 1 ∧
    (α ≠ 1 / 2 →
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k + 1) * degenerateEuler lam k / k.factorial *
            degenerateHarmonicRank lam α n (k - 1) =
        (((2 * α) ^ n)⁻¹ - 1) / (2 * α - 1)) := by
  constructor
  · let B := (bernoulliDenom lam)⁻¹
    have h₀ : coeff 0 B = 1 := by simpa [B, degenerateBernoulli] using degenerateBernoulli_zero lam
    have hshift : partialCoeffs n (subst (-logSeries lam α) B) =
        α * generalizedDegenerateHarmonic lam α (n + 1) := by
      simp only [partialCoeffs, B, bernoulliSeries_subst_coeff hlam hα, ← Finset.mul_sum]
      rw [← degenerateHarmonicRank_zero_right, degenerateHarmonicRank, Nat.zero_add, pow_one,
        Finset.sum_range_succ' _ (n + 1)]
      simp [degenerateHarmonicTerm_zero]
    calc
      _ = (∑ k ∈ Finset.Icc 1 n,
          coeff k B * ((-1 : ℝ) ^ k * degenerateHarmonicRank lam α n (k - 1))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [degenerateBernoulli, B]
        field_simp
      _ = _ := by
        have h := rankSum_subst_negLog lam α n B
        rw [h₀, hshift] at h
        exact eq_sub_of_add_eq h.symm
  · intro hne
    let D := eulerSeries lam
    have h₀ : coeff 0 D = 1 := by
      simpa [D, eulerSeries, degenerateEuler] using degenerateEuler_zero lam
    have hpartial : partialCoeffs n (subst (-logSeries lam α) D) =
        (∑ k ∈ Finset.Icc 1 n, (2 * α)⁻¹ ^ k) + 1 := by
      simp only [partialCoeffs, D, eulerSeries_subst_coeff hlam hα,
        Finset.sum_range_succ', pow_zero]
      congr 1
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simp only [Nat.add_comm 1]
    have hsum : (∑ k ∈ Finset.Icc 1 n,
        coeff k D * ((-1 : ℝ) ^ k * degenerateHarmonicRank lam α n (k - 1))) =
        ∑ k ∈ Finset.Icc 1 n, (2 * α)⁻¹ ^ k := by
      rw [← add_left_inj (a := (1 : ℝ)), ← hpartial, rankSum_subst_negLog, h₀]
    calc
      _ = -(∑ k ∈ Finset.Icc 1 n,
          coeff k D * ((-1 : ℝ) ^ k * degenerateHarmonicRank lam α n (k - 1))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [degenerateEuler, D, eulerSeries, pow_succ (-1 : ℝ) k]
        field_simp
      _ = _ := by rw [hsum, neg_sum_inv_pow_Icc hα hne]

end MetaMathlibExt
