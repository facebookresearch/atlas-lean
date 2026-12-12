/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Probability.Statistics.EstimationRisk
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity of multilevel Monte Carlo

For geometric step sizes, a logarithmic cutoff bounds the bias and a ceiling allocation bounds
sampling variance. The cost is a squared geometric sum times the inverse squared tolerance, plus
the cost of rounding up all levels. The condition `α ≥ 1/2` absorbs that rounding term in all
three regimes. Only the cost, bias, and variance hypotheses of the multilevel theorem are used;
no error estimate for a particular time-stepping scheme is assumed or proved here.

## References

* M. B. Giles, *Multilevel Monte Carlo path simulation*, Operations Research 56 (2008),
  607–617, Theorem 3.1. https://doi.org/10.1287/opre.1070.0496
-/

public section

namespace MathlibExt.Analysis.Numerical.MultilevelMonteCarlo

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Statistics.EstimationRisk
  (meanSquaredError_eq_variance_add_sq_expectation_sub meanSquaredError_eq_integral)
open scoped BigOperators

/-- **Extra cost factor for multilevel Monte Carlo.** Under the hypotheses of the multilevel
allocation theorem, including `α ≥ 1/2`, `β > 0` and `0 < ε < exp (-1)`, its bound on the sum
of the specified level costs is a tolerance-independent constant times `ε⁻²` times this factor.
The factor is `1` if `β > 1`, `(log ε)²` if `β = 1`, and `ε^(-(1-β)/α)` if `0 < β < 1`. This
function specifies the multiplier, not the cost or running time of an algorithm. -/
@[expose] noncomputable def levelFactor (α β ε : ℝ) : ℝ :=
  if 1 < β then 1 else if β = 1 then (Real.log ε) ^ 2 else ε ^ (-(1 - β) / α)

private theorem pow_rpow' {R : ℝ} (hR : 0 < R) (l : ℕ) (s : ℝ) :
    (R ^ l) ^ s = (R ^ s) ^ l := by
  rw [Real.rpow_def_of_pos (pow_pos hR _), Real.log_pow, Real.rpow_def_of_pos hR,
    ← Real.exp_nat_mul]
  congr 1
  ring

private theorem geometric_tail (q : ℝ) (L : ℕ) :
    (∑ i : Fin (L + 1), q ^ (i : ℕ)) * (q - 1) = q ^ (L + 1) - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [add_mul, ih, pow_succ q (L + 1)]
      ring

-- Choose the first logarithmic cutoff, retaining an upper bound for the rounding cost.
private theorem choose_level {R α A ε : ℝ} (hR : 1 < R) (hα : 0 < α) (hA : 1 ≤ A)
    (he : 0 < ε) (he' : ε < Real.exp (-1)) :
    ∃ L : ℕ, A / ε ≤ (R ^ L) ^ α ∧ R ^ L ≤ (R * A ^ α⁻¹) * ε ^ (-α⁻¹) ∧
      (L : ℝ) + 1 ≤ (2 + (Real.log A + 1) / (α * Real.log R)) * (-Real.log ε) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hx : 1 < -Real.log ε := by
    have h := Real.log_lt_log he he'
    rw [Real.log_exp] at h
    linarith
  let a := α * Real.log R
  have ha : 0 < a := mul_pos hα (Real.log_pos hR)
  let r := Real.log (A / ε) / a
  have hlog : Real.log (A / ε) = Real.log A + (-Real.log ε) := by
    rw [Real.log_div hA0.ne' he.ne']
    ring
  have hla : 0 ≤ Real.log A := Real.log_nonneg hA
  have hr : 0 ≤ r := by
    dsimp [r]
    rw [hlog]
    exact div_nonneg (by linarith) ha.le
  let L := ⌈r⌉₊
  have hlow : r ≤ (L : ℝ) := Nat.le_ceil _
  have hhi : (L : ℝ) < r + 1 := Nat.ceil_lt_add_one hr
  have hlow' : Real.log (A / ε) ≤ (L : ℝ) * a := (div_le_iff₀ ha).mp hlow
  have hhi' : (L : ℝ) * Real.log R ≤ Real.log R + Real.log (A / ε) * α⁻¹ := by
    have hL : (L : ℝ) ≤ r + 1 := hhi.le
    have hmul := mul_le_mul_of_nonneg_right hL (Real.log_pos hR).le
    have heq : r * Real.log R = Real.log (A / ε) * α⁻¹ := by
      dsimp [r, a]
      field_simp [hα.ne', (Real.log_pos hR).ne'] <;> ring
    rw [add_mul, heq, one_mul] at hmul
    linarith
  refine ⟨L, ?_, ?_, ?_⟩
  · have heq : (R ^ L) ^ α = Real.exp ((L : ℝ) * a) := by
      rw [Real.rpow_def_of_pos (pow_pos hR0 _), Real.log_pow]
      congr 1
      dsimp [a]
      ring
    rw [heq, ← Real.exp_log (div_pos hA0 he)]
    exact Real.exp_le_exp.mpr hlow'
  · have heq : Real.exp (Real.log R + Real.log (A / ε) * α⁻¹) =
        (R * A ^ α⁻¹) * ε ^ (-α⁻¹) := by
      rw [hlog, add_mul, Real.exp_add, Real.exp_add, Real.exp_log hR0,
        Real.rpow_def_of_pos hA0, Real.rpow_def_of_pos he]
      simp only [neg_mul, mul_neg, mul_assoc]
    have hpow : R ^ L = Real.exp ((L : ℝ) * Real.log R) := by
      rw [Real.exp_nat_mul, Real.exp_log hR0]
    rw [hpow, ← heq]
    exact Real.exp_le_exp.mpr hhi'
  · have hmul := mul_le_mul_of_nonneg_left hx.le hla
    have hr' : r ≤ ((Real.log A + 1) / a) * (-Real.log ε) := by
      dsimp [r]
      rw [hlog, div_mul_eq_mul_div]
      apply (div_le_div_iff_of_pos_right ha).mpr
      nlinarith only [hmul]
    change (L : ℝ) + 1 ≤ (2 + (Real.log A + 1) / a) * (-Real.log ε)
    nlinarith only [hhi, hr', hx]

private theorem factor_ge_one {α β ε : ℝ} (hα : 0 < α) (he : 0 < ε)
    (he' : ε < Real.exp (-1)) : 1 ≤ levelFactor α β ε := by
  have hl : Real.log ε < -1 := by
    have h := Real.log_lt_log he he'
    rwa [Real.log_exp] at h
  by_cases hgt : 1 < β
  · simp [levelFactor, hgt]
  by_cases heq : β = 1
  · simp only [levelFactor, if_neg hgt, if_pos heq]
    nlinarith [sq_nonneg (Real.log ε + 1)]
  · simp only [levelFactor, if_neg hgt, if_neg heq]
    rw [Real.rpow_def_of_pos he]
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (div_nonpos_of_nonpos_of_nonneg (by linarith [le_of_not_gt hgt]) hα.le))

private theorem geometric_factor {R α β A : ℝ} (hR : 1 < R) (hα : 0 < α) (hA : 1 ≤ A) :
    ∃ K > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ∀ L : ℕ,
      R ^ L ≤ (R * A ^ α⁻¹) * ε ^ (-α⁻¹) →
      (L : ℝ) + 1 ≤ (2 + (Real.log A + 1) / (α * Real.log R)) * (-Real.log ε) →
      (∑ i : Fin (L + 1), (R ^ ((1 - β) / 2)) ^ (i : ℕ)) ^ 2 ≤ K * levelFactor α β ε := by
  let q := R ^ ((1 - β) / 2)
  let B := R * A ^ α⁻¹
  let C := 2 + (Real.log A + 1) / (α * Real.log R)
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hq : 0 < q := Real.rpow_pos_of_pos hR0 _
  have hB : 0 < B := mul_pos hR0 (Real.rpow_pos_of_pos hA0 _)
  let K := 1 + ((1 - q)⁻¹) ^ 2 + C ^ 2 + (q / (q - 1)) ^ 2 * B ^ (1 - β)
  have hBn : 0 ≤ B ^ (1 - β) := (Real.rpow_pos_of_pos hB _).le
  have hKn : 0 ≤ (q / (q - 1)) ^ 2 * B ^ (1 - β) := mul_nonneg (sq_nonneg _) hBn
  refine ⟨K, by dsimp [K]; linarith [sq_nonneg ((1 - q)⁻¹), sq_nonneg C], ?_⟩
  intro ε he L hsize hcount
  let S := ∑ i : Fin (L + 1), q ^ (i : ℕ)
  change S ^ 2 ≤ K * levelFactor α β ε
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => pow_nonneg hq.le _
  have hgeom : S * (q - 1) = q ^ (L + 1) - 1 := geometric_tail q L
  rcases lt_trichotomy β 1 with hlt | heq | hgt
  · have hδ : 0 < 1 - β := sub_pos.mpr hlt
    have hq1 : 1 < q := by
      dsimp [q]
      rw [Real.rpow_def_of_pos hR0]
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ < _ := Real.exp_lt_exp.mpr (mul_pos (Real.log_pos hR) (by linarith))
    have hs : S ≤ q / (q - 1) * q ^ L := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
      rw [hgeom, pow_succ, mul_comm (q ^ L) q]
      exact sub_le_self _ zero_le_one
    have hs2 := pow_le_pow_left₀ hS hs 2
    have hq2 : q ^ 2 = R ^ (1 - β) := by
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
      congr 1
      push_cast
      ring
    have hqp : (q ^ L) ^ 2 = (R ^ L) ^ (1 - β) := by
      rw [pow_right_comm, hq2, pow_rpow' hR0]
    have hp := Real.rpow_le_rpow (pow_nonneg hR0.le L) hsize hδ.le
    change (R ^ L) ^ (1 - β) ≤ (B * ε ^ (-α⁻¹)) ^ (1 - β) at hp
    rw [Real.mul_rpow hB.le (Real.rpow_pos_of_pos he _).le, ← Real.rpow_mul he.le] at hp
    have hexp : -α⁻¹ * (1 - β) = -(1 - β) / α := by rw [div_eq_mul_inv]; ring
    rw [hexp] at hp
    have hk : (q / (q - 1)) ^ 2 * B ^ (1 - β) ≤ K := by
      dsimp [K]
      linarith [sq_nonneg ((1 - q)⁻¹), sq_nonneg C]
    have hf : levelFactor α β ε = ε ^ (-(1 - β) / α) := by
      simp [levelFactor, hlt.not_gt, hlt.ne]
    rw [hf]
    calc
      S ^ 2 ≤ (q / (q - 1) * q ^ L) ^ 2 := hs2
      _ = (q / (q - 1)) ^ 2 * (R ^ L) ^ (1 - β) := by rw [mul_pow, hqp]
      _ ≤ (q / (q - 1)) ^ 2 * (B ^ (1 - β) * ε ^ (-(1 - β) / α)) :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ ≤ K * ε ^ (-(1 - β) / α) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hk (Real.rpow_pos_of_pos he _).le
  · have hq1 : q = 1 := by simp [q, heq]
    have hs : S = (L : ℝ) + 1 := by simp [S, hq1, Nat.cast_add]
    have hc : C ^ 2 ≤ K := by dsimp [K]; linarith [sq_nonneg ((1 - q)⁻¹)]
    have hlog := mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log ε))
    have hf : levelFactor α β ε = (Real.log ε) ^ 2 := by simp [levelFactor, heq]
    rw [hf]
    calc
      S ^ 2 = ((L : ℝ) + 1) ^ 2 := by rw [hs]
      _ ≤ (C * (-Real.log ε)) ^ 2 := pow_le_pow_left₀ (by positivity) hcount 2
      _ = C ^ 2 * (Real.log ε) ^ 2 := by ring
      _ ≤ K * (Real.log ε) ^ 2 := hlog
  · have hq1 : q < 1 := by
      dsimp [q]
      rw [Real.rpow_def_of_pos hR0]
      calc
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (mul_neg_of_pos_of_neg (Real.log_pos hR) (by linarith))
        _ = 1 := Real.exp_zero
    have hs : S ≤ (1 - q)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ (sub_pos.mpr hq1)).mpr (by
        nlinarith only [hgeom, pow_nonneg hq.le (L + 1)])
    have hk : ((1 - q)⁻¹) ^ 2 ≤ K := by dsimp [K]; linarith [sq_nonneg C]
    simpa only [levelFactor, if_pos hgt, mul_one] using (pow_le_pow_left₀ hS hs 2).trans hk

-- The geometric sum of inverse normalized steps is at most twice its final term.
private theorem sum_inverse_steps {R : ℝ} (hR : 2 ≤ R) (L : ℕ) :
    ∑ i : Fin (L + 1), R ^ (i : ℕ) ≤ 2 * R ^ L := by
  have hR0 : 0 ≤ R := by linarith
  have hs := geometric_tail R L
  rw [pow_succ] at hs
  have h₃ := mul_le_mul_of_nonneg_left (show R ≤ 2 * (R - 1) by linarith) (pow_nonneg hR0 L)
  apply (mul_le_mul_right₀ (show 0 < R - 1 by linarith)).mp
  nlinarith only [hs, h₃]

private theorem choose_allocation {R α β a b : ℝ} (hR : 2 ≤ R) (hα : 1 / 2 ≤ α)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ K > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < Real.exp (-1) →
      ∃ (L : ℕ) (N : Fin (L + 1) → ℕ), (∀ i, 0 < N i) ∧
        a / ((R ^ L) ^ α) ≤ ε / 4 ∧
        (∑ i, (b / (N i : ℝ)) * (R ^ (i : ℕ)) ^ (-β)) ≤ ε ^ 2 / 4 ∧
        (∑ i, (N i : ℝ) * R ^ (i : ℕ)) ≤ K * (ε ^ 2)⁻¹ * levelFactor α β ε := by
  have hRp : 1 < R := by linarith
  have hR0 : 0 < R := by linarith
  have hα0 : 0 < α := by linarith
  let A := max 1 (4 * a)
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  let B := R * A ^ α⁻¹
  have hB : 0 < B := mul_pos hR0 (Real.rpow_pos_of_pos hA0 _)
  let q := R ^ ((1 - β) / 2)
  have hq : 0 < q := Real.rpow_pos_of_pos hR0 _
  have hq2 : q ^ 2 / R = R ^ (-β) := by
    calc
      q ^ 2 / R = R ^ (((1 - β) / 2) * 2 - 1) := by
        rw [Real.rpow_sub hR0, Real.rpow_one, Real.rpow_mul hR0.le, Real.rpow_natCast] <;> rfl
      _ = R ^ (-β) := by congr 1; ring
  obtain ⟨K, hK, hKbound⟩ := geometric_factor (β := β) hRp hα0 hA
  refine ⟨4 * b * K + 2 * B, by positivity, ?_⟩
  intro ε he he'
  obtain ⟨L, hL, hsize, hcount⟩ := choose_level hRp hα0 hA he he'
  let S := ∑ i : Fin (L + 1), q ^ (i : ℕ)
  have hS : 0 < S := Finset.sum_pos (fun _ _ => pow_pos hq _) Finset.univ_nonempty
  let D := 4 * b * S / ε ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  let N (i : Fin (L + 1)) := ⌈D * (q / R) ^ (i : ℕ)⌉₊
  have hNlower (i : Fin (L + 1)) : D * (q / R) ^ (i : ℕ) ≤ (N i : ℝ) := Nat.le_ceil _
  have hNupper (i : Fin (L + 1)) : (N i : ℝ) ≤ D * (q / R) ^ (i : ℕ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hNr (i : Fin (L + 1)) : 0 < (N i : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < D * (q / R) ^ (i : ℕ)) (hNlower i)
  have hN (i : Fin (L + 1)) : 0 < N i := by exact_mod_cast hNr i
  refine ⟨L, N, hN, ?_, ?_, ?_⟩
  · have hprod := (div_le_iff₀ he).mp hL
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (pow_pos hR0 _) _)).mpr
    nlinarith only [hprod, (le_max_right 1 (4 * a) : 4 * a ≤ A)]
  · have hvar (i : Fin (L + 1)) :
        (b / (N i : ℝ)) * (R ^ (i : ℕ)) ^ (-β) ≤ (b / D) * q ^ (i : ℕ) := by
      have hi : (q / R) ^ (i : ℕ) / (N i : ℝ) ≤ D⁻¹ := by
        apply (div_le_iff₀ (hNr i)).mpr
        have hx : (q / R) ^ (i : ℕ) ≤ (N i : ℝ) / D := by
          apply (le_div_iff₀ hD).mpr
          simpa only [mul_comm D] using hNlower i
        simpa only [div_eq_mul_inv, mul_comm D⁻¹] using hx
      have hp : (R ^ (i : ℕ)) ^ (-β) = (q / R) ^ (i : ℕ) * q ^ (i : ℕ) := by
        rw [pow_rpow' hR0, ← hq2, ← mul_pow]
        congr 1
        rw [pow_two, div_mul_eq_mul_div]
      calc
        (b / (N i : ℝ)) * (R ^ (i : ℕ)) ^ (-β) =
            (b * q ^ (i : ℕ)) * ((q / R) ^ (i : ℕ) / (N i : ℝ)) := by rw [hp]; ring
        _ ≤ (b * q ^ (i : ℕ)) * D⁻¹ := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = (b / D) * q ^ (i : ℕ) := by ring
    calc
      (∑ i, (b / (N i : ℝ)) * (R ^ (i : ℕ)) ^ (-β)) ≤
          ∑ i : Fin (L + 1), (b / D) * q ^ (i : ℕ) := Finset.sum_le_sum fun i _ => hvar i
      _ = ε ^ 2 / 4 := by
        rw [← Finset.mul_sum]
        change (b / D) * S = ε ^ 2 / 4
        dsimp [D]
        field_simp [hb.ne', hS.ne', he.ne'] <;> ring
  · have hterm (i : Fin (L + 1)) : (N i : ℝ) * R ^ (i : ℕ) ≤
        D * q ^ (i : ℕ) + R ^ (i : ℕ) := by
      calc
        (N i : ℝ) * R ^ (i : ℕ) ≤ (D * (q / R) ^ (i : ℕ) + 1) * R ^ (i : ℕ) :=
          mul_le_mul_of_nonneg_right (hNupper i) (pow_nonneg hR0.le _)
        _ = _ := by
          rw [add_mul, one_mul, mul_assoc, ← mul_pow, div_mul_cancel₀ _ hR0.ne']
    have hsum : (∑ i, (N i : ℝ) * R ^ (i : ℕ)) ≤ D * S +
        ∑ i : Fin (L + 1), R ^ (i : ℕ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hterm i
    have hround : (∑ i : Fin (L + 1), R ^ (i : ℕ)) ≤ 2 * B * (ε ^ 2)⁻¹ := by
      have hsize' : R ^ L ≤ B * ε ^ (-α⁻¹) := hsize
      have hal : α⁻¹ ≤ 2 := by
        rw [← one_div]
        exact (div_le_iff₀ hα0).mpr (by linarith)
      have hpow : ε ^ (-α⁻¹) ≤ (ε ^ 2)⁻¹ := by
        have hlog : Real.log ε ≤ 0 := by
          have h := Real.log_lt_log he he'
          rw [Real.log_exp] at h
          linarith
        have hmul := mul_le_mul_of_nonpos_left (show (-2 : ℝ) ≤ -α⁻¹ by linarith) hlog
        have hneg : (ε ^ 2)⁻¹ = ε ^ (-2 : ℝ) := by
          rw [Real.rpow_neg he.le, Real.rpow_natCast ε 2]
        rw [hneg, Real.rpow_def_of_pos he, Real.rpow_def_of_pos he]
        exact Real.exp_le_exp.mpr hmul
      calc
        (∑ i : Fin (L + 1), R ^ (i : ℕ)) ≤ 2 * R ^ L := sum_inverse_steps hR L
        _ ≤ 2 * (B * ε ^ (-α⁻¹)) := mul_le_mul_of_nonneg_left hsize' (by norm_num)
        _ ≤ 2 * B * (ε ^ 2)⁻¹ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hsquare : S ^ 2 ≤ K * levelFactor α β ε := hKbound he L hsize hcount
    have hf := factor_ge_one (β := β) hα0 he he'
    calc
      (∑ i, (N i : ℝ) * R ^ (i : ℕ)) ≤ D * S + ∑ i : Fin (L + 1), R ^ (i : ℕ) := hsum
      _ ≤ D * S + 2 * B * (ε ^ 2)⁻¹ := add_le_add_left hround _
      _ = (4 * b * (ε ^ 2)⁻¹) * (S ^ 2) + (2 * B * (ε ^ 2)⁻¹) * 1 := by dsimp [D]; ring
      _ ≤ (4 * b * (ε ^ 2)⁻¹) * (K * levelFactor α β ε) +
          (2 * B * (ε ^ 2)⁻¹) * levelFactor α β ε :=
        add_le_add (mul_le_mul_of_nonneg_left hsquare (by positivity))
          (mul_le_mul_of_nonneg_left hf (by positivity))
      _ = _ := by ring

private theorem sum_level_differences (m : ℕ → ℝ) (L : ℕ) :
    (∑ i : Fin (L + 1), (m i - if (i : ℕ) = 0 then 0 else m ((i : ℕ) - 1))) = m L := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
      rw [ih]
      ring

/-- **Three-regime complexity of multilevel Monte Carlo** (the allocation and cost bounds of
Giles, Theorem 3.1). Let `P` and `approx l` be square-integrable on a common probability space.
Write `h_l = T / M^l`, with `T > 0` and integer `M ≥ 2`. For every finest level `L` and every
allocation of positive integer sample counts `N`, the hypotheses supply a family `Y L N` of
jointly independent, square-integrable level estimators on that same space. Their means are the
successive differences of the approximation means, starting with the level-zero mean. The bias
`|E[approx l] - E[P]|` is at most `c₁ h_l^α`; the variance of the supplied estimator at level `l`
is at most `c₂ h_l^β / N_l`, and its specified cost is at most `c₃ N_l / h_l`. The exponents satisfy
`α ≥ 1/2` and `β > 0`, and `c₁`, `c₂`, and `c₃` are positive.

For every `0 < ε < exp (-1)` there exist `L` and positive integer counts `N` so that the mean
squared error of the summed estimator against `E[P]` is strictly less than `ε²`. Under these
hypotheses, the sum of the specified level costs is bounded by a constant independent of `ε`
times `ε⁻²` times `levelFactor α β ε`: the multiplier is `1` if `β > 1`, `(log ε)²` if `β = 1`,
and `ε^(-(1-β)/α)` if `0 < β < 1`. The theorem chooses the counts; it does not construct the
level estimators, prove rates for a time integrator, or give a runtime guarantee. -/
theorem exists_allocation_mse_lt_cost_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Ω → ℝ) (approx : ℕ → Ω → ℝ) (hP : MemLp P 2 μ)
    (hApprox : ∀ l, MemLp (approx l) 2 μ)
    {M : ℕ} (hM : 2 ≤ M) {T α β c₁ c₂ c₃ : ℝ} (hT : 0 < T) (hα : 1 / 2 ≤ α)
    (_hβ : 0 < β) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hBias : ∀ l : ℕ, |(∫ ω, approx l ω - P ω ∂μ)| ≤ c₁ * (T / (M : ℝ) ^ l) ^ α)
    (Y : (L : ℕ) → (Fin (L + 1) → ℕ) → Fin (L + 1) → Ω → ℝ)
    (cost : (L : ℕ) → (Fin (L + 1) → ℕ) → Fin (L + 1) → ℝ)
    (hLevel : ∀ L N, (∀ i, 0 < N i) → iIndepFun (Y L N) μ ∧
      ∀ i : Fin (L + 1), MemLp (Y L N i) 2 μ ∧
        (∫ ω, Y L N i ω ∂μ) = (∫ ω, approx i ω ∂μ) -
          (if (i : ℕ) = 0 then 0 else ∫ ω, approx ((i : ℕ) - 1) ω ∂μ) ∧
        variance (Y L N i) μ ≤ c₂ * (T / (M : ℝ) ^ (i : ℕ)) ^ β / (N i : ℝ) ∧
        cost L N i ≤ c₃ * (N i : ℝ) / (T / (M : ℝ) ^ (i : ℕ))) :
    ∃ K > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < Real.exp (-1) →
      ∃ (L : ℕ) (N : Fin (L + 1) → ℕ), (∀ i, 0 < N i) ∧
        (∫ ω, ((∑ i, Y L N i ω) - (∫ z, P z ∂μ)) ^ 2 ∂μ) < ε ^ 2 ∧
        (∑ i, cost L N i) ≤ K * (ε ^ 2)⁻¹ * levelFactor α β ε := by
  classical
  have hR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hR0 : (0 : ℝ) < M := by linarith
  let a := c₁ * T ^ α
  let b := c₂ * T ^ β
  have ha : 0 < a := mul_pos hc₁ (Real.rpow_pos_of_pos hT _)
  have hb : 0 < b := mul_pos hc₂ (Real.rpow_pos_of_pos hT _)
  obtain ⟨K, hK, halloc⟩ := choose_allocation (β := β) hR hα ha hb
  refine ⟨(c₃ / T) * K, by positivity, ?_⟩
  intro ε he he'
  obtain ⟨L, N, hN, hbias, hvariance, hbudget⟩ := halloc ε he he'
  obtain ⟨hindep, hlev⟩ := hLevel L N hN
  let S : Ω → ℝ := fun ω => ∑ i, Y L N i ω
  have hsimp : (∑ i, Y L N i) = S := by ext ω; simp [S, Finset.sum_apply]
  have hSq : MemLp S 2 μ := by
    rw [← hsimp]
    exact memLp_finsetSum Finset.univ (fun i _ => (hlev i).1)
  have hlevel_mean (i : Fin (L + 1)) := (hlev i).2.1
  have hmean : (∫ ω, S ω ∂μ) = ∫ ω, approx L ω ∂μ := by
    dsimp only [S]
    rw [integral_finsetSum Finset.univ (fun i _ => (hlev i).1.integrable one_le_two)]
    simp only [hlevel_mean]
    exact sum_level_differences (fun l => ∫ ω, approx l ω ∂μ) L
  have hBiasS : |(∫ ω, S ω ∂μ) - (∫ ω, P ω ∂μ)| ≤ ε / 4 := by
    rw [hmean, ← integral_sub ((hApprox L).integrable one_le_two) (hP.integrable one_le_two)]
    refine (hBias L).trans ?_
    rw [Real.div_rpow hT.le (pow_nonneg hR0.le _), ← mul_div_assoc]
    exact hbias
  have hVarS : variance S μ ≤ ε ^ 2 / 4 := by
    rw [← hsimp, IndepFun.variance_sum (fun i _ => (hlev i).1)
      (fun _ _ _ _ hij => hindep.indepFun hij)]
    refine (Finset.sum_le_sum (fun i _ => (hlev i).2.2.1)).trans ?_
    have heq (i : Fin (L + 1)) : c₂ * (T / (M : ℝ) ^ (i : ℕ)) ^ β / (N i : ℝ) =
        (b / (N i : ℝ)) * ((M : ℝ) ^ (i : ℕ)) ^ (-β) := by
      rw [Real.div_rpow hT.le (pow_nonneg hR0.le _), Real.rpow_neg (pow_nonneg hR0.le _)]
      dsimp [b]
      simp only [div_eq_mul_inv]
      ring
    simpa only [heq] using hvariance
  refine ⟨L, N, hN, ?_, ?_⟩
  · change (∫ ω, (S ω - (∫ z, P z ∂μ)) ^ 2 ∂μ) < ε ^ 2
    let μp : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
    have hMSE := meanSquaredError_eq_variance_add_sq_expectation_sub
      (W := S) (μ := μp) (θ := (∫ z, P z ∂μ)) hSq
    rw [meanSquaredError_eq_integral] at hMSE
    change (∫ ω, (S ω - (∫ z, P z ∂μ)) ^ 2 ∂μ) =
      variance S μ + ((∫ ω, S ω ∂μ) - (∫ z, P z ∂μ)) ^ 2 at hMSE
    rw [hMSE]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hBiasS 2
    rw [sq_abs] at hsq
    nlinarith only [hVarS, hsq, (by positivity : 0 < ε ^ 2)]
  · have hcost (i : Fin (L + 1)) : cost L N i ≤ (c₃ / T) * ((N i : ℝ) * (M : ℝ) ^ (i : ℕ)) := by
      refine ((hlev i).2.2.2).trans (le_of_eq ?_)
      field_simp [hT.ne', (pow_pos hR0 (i : ℕ)).ne'] <;> ring
    calc
      (∑ i, cost L N i) ≤ ∑ i, (c₃ / T) * ((N i : ℝ) * (M : ℝ) ^ (i : ℕ)) :=
        Finset.sum_le_sum fun i _ => hcost i
      _ = (c₃ / T) * ∑ i, (N i : ℝ) * (M : ℝ) ^ (i : ℕ) := by rw [Finset.mul_sum]
      _ ≤ (c₃ / T) * (K * (ε ^ 2)⁻¹ * levelFactor α β ε) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring

end MathlibExt.Analysis.Numerical.MultilevelMonteCarlo
