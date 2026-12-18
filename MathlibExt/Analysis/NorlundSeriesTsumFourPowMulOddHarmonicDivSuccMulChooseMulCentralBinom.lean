/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.Analysis.CentralBinomDigammaSeries
import MathlibExt.Analysis.HalfIntegerHarmonic

/-!
# An odd harmonic series with binomial and central binomial denominators

`MetaMathlibExt.tsum_four_pow_mul_odd_harmonic_div_succ_mul_choose_mul_centralBinom`
evaluates the series for every positive natural parameter. A nonnegative double series
reduces the additional odd-harmonic weight to a reciprocal-cube tail; the existing
unweighted evaluation supplies the reciprocal-square contribution.

The private functions `MetaMathlibExt.factorialRatio`, `MetaMathlibExt.reciprocalSum`,
`MetaMathlibExt.weightedRemainder`, `MetaMathlibExt.weightedRow`,
`MetaMathlibExt.columnRemainder`, and `MetaMathlibExt.binomialTerm` organize the coefficients.
`MetaMathlibExt.factorialRatio_step`, `MetaMathlibExt.factorialRatio_tendsto_zero`,
`MetaMathlibExt.weightedRatio_bound`, and `MetaMathlibExt.weightedRemainder_tendsto_zero`
control the remainder. `MetaMathlibExt.weightedRow_step`, `MetaMathlibExt.weightedRow_hasSum`,
`MetaMathlibExt.weightedColumn_step`, `MetaMathlibExt.weightedColumn_hasSum`, and
`MetaMathlibExt.weightedSeries` evaluate the double series.
`MetaMathlibExt.halfPower_summable` and `MetaMathlibExt.cubicTail_hasSum` evaluate its tail.
`MetaMathlibExt.normalized_binomial`, `MetaMathlibExt.binomial_weighted_term`, and
`MetaMathlibExt.binomial_summable` connect the coefficients to the binomial series.

## Main results

* `MetaMathlibExt.tsum_four_pow_mul_odd_harmonic_div_succ_mul_choose_mul_centralBinom`

## References

Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18 (primary text: arXiv:2410.22343).
-/

open Filter Finset Topology

namespace MetaMathlibExt

private noncomputable def factorialRatio (x : ℝ) (n : ℕ) : ℝ :=
  n.factorial / ∏ j ∈ range (n + 1), (x + j)

private noncomputable def reciprocalSum (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, 1 / (x + j)

private lemma factorialRatio_step {x : ℝ} (hx : 0 < x) (n : ℕ) :
    factorialRatio x (n + 1) = factorialRatio x n * ((n : ℝ) + 1) / (x + n + 1) := by
  have hp : (∏ j ∈ range (n + 1), (x + (j : ℝ))) ≠ 0 :=
    (prod_pos fun j _ ↦ by positivity).ne'
  have hn : x + (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [factorialRatio, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    prod_range_succ]
  field_simp [hp, hn]
  ring

private lemma factorialRatio_tendsto_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (factorialRatio x) atTop (𝓝 0) := by
  have h := (Real.GammaSeq_tendsto_Gamma x).mul
    ((tendsto_rpow_neg_atTop hx).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : (∏ j ∈ range (n + 1), (x + (j : ℝ))) ≠ 0 :=
    (prod_pos fun j _ ↦ by positivity).ne'
  dsimp [factorialRatio, Real.GammaSeq]
  rw [Real.rpow_neg hn'.le]
  field_simp [hp, (Real.rpow_pos_of_pos hn' x).ne']

private lemma weightedRatio_bound {x : ℝ} (hx : 0 < x) (n : ℕ) :
    factorialRatio x n * (reciprocalSum x (n + 1) + 1 / x) ≤
      2 / x * factorialRatio (x / 2) n := by
  have hpos (y : ℝ) (hy : 0 < y) (k : ℕ) : 0 ≤ factorialRatio y k := by
    exact div_nonneg (by positivity) (prod_pos fun j _ ↦ by positivity).le
  have hle (k : ℕ) : factorialRatio x k ≤ factorialRatio (x / 2) k := by
    apply div_le_div_of_nonneg_left (by positivity) (prod_pos fun j _ ↦ by positivity)
    exact prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ by linarith
  induction n with
  | zero => simp [factorialRatio, reciprocalSum]; field_simp; nlinarith
  | succ n ih =>
    have hA : 0 < x + (n : ℝ) + 1 := by positivity
    have hB : 0 < x / 2 + (n : ℝ) + 1 := by positivity
    have hN : 0 ≤ (n : ℝ) + 1 := by positivity
    have hstep : reciprocalSum x (n + 1 + 1) =
        reciprocalSum x (n + 1) + 1 / (x + n + 1) := by
      simp [reciprocalSum, sum_range_succ, Nat.cast_add, add_assoc]
    rw [factorialRatio_step hx, factorialRatio_step (by positivity), hstep]
    calc
      _ = ((n : ℝ) + 1) / (x + n + 1) *
          (factorialRatio x n * (reciprocalSum x (n + 1) + 1 / x) +
            factorialRatio x n / (x + n + 1)) := by ring
      _ ≤ ((n : ℝ) + 1) / (x + n + 1) *
          (2 / x * factorialRatio (x / 2) n + factorialRatio (x / 2) n / (x + n + 1)) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add ih (div_le_div_of_nonneg_right (hle n) hA.le))
          (div_nonneg hN hA.le)
      _ ≤ _ := by
        have hineq : 2 / x + 1 / (x + n + 1) ≤
            (2 / x) * (x + n + 1) / (x / 2 + n + 1) := by
          field_simp
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have := mul_le_mul_of_nonneg_left hineq (hpos (x / 2) (by positivity) n)
        have := mul_le_mul_of_nonneg_left this (div_nonneg hN hA.le)
        convert this using 1 <;> field_simp

private noncomputable def weightedRemainder (x : ℝ) (n : ℕ) : ℝ :=
  factorialRatio x n / x * (reciprocalSum x (n + 1) + 1 / x)

private lemma weightedRemainder_tendsto_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (weightedRemainder x) atTop (𝓝 0) := by
  apply squeeze_zero (fun n ↦ by
    dsimp [weightedRemainder, factorialRatio, reciprocalSum]
    positivity) (fun n ↦ ?_)
    (by simpa using
      (((factorialRatio_tendsto_zero (x := x / 2) (by positivity)).const_mul (2 / x)).div_const x))
  simpa only [weightedRemainder, div_mul_eq_mul_div] using
    div_le_div_of_nonneg_right (weightedRatio_bound hx n) hx.le

private noncomputable def weightedRow (x : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / (∏ j ∈ range (n + 2), (x + j)) * reciprocalSum x (n + 2)

private lemma weightedRow_step {x : ℝ} (hx : 0 < x) (n : ℕ) :
    weightedRow x n = weightedRemainder x n - weightedRemainder x (n + 1) := by
  have hp : (∏ j ∈ range (n + 1), (x + (j : ℝ))) ≠ 0 :=
    (prod_pos fun j _ ↦ by positivity).ne'
  have hn : x + (n : ℝ) + 1 ≠ 0 := by positivity
  have hh : reciprocalSum x (n + 2) = reciprocalSum x (n + 1) + 1 / (x + n + 1) := by
    simp [reciprocalSum, sum_range_succ, Nat.cast_add, add_assoc]
  dsimp only [weightedRemainder, weightedRow, factorialRatio]
  rw [Nat.factorial_succ]
  simp only [prod_range_succ _ (n + 1), hh, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hp, hn, hx.ne']
  ring

private lemma weightedRow_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (weightedRow x) (2 / x ^ 3) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by
    dsimp [weightedRow, reciprocalSum]
    positivity) _).mpr
  simp_rw [weightedRow_step hx, sum_range_sub']
  have h : weightedRemainder x 0 = 2 / x ^ 3 := by
    simp [weightedRemainder, factorialRatio, reciprocalSum]
    ring
  simpa [h] using (tendsto_const_nhds (x := weightedRemainder x 0)).sub
    (weightedRemainder_tendsto_zero hx)

private noncomputable def columnRemainder (x : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / ((n : ℝ) + 1) / (∏ j ∈ range (n + 1), (x + j)) *
    reciprocalSum x (n + 1)

private lemma weightedColumn_step {x : ℝ} (hx : 0 < x) (n : ℕ) :
    weightedRow x n = columnRemainder x n - columnRemainder (x + 1) n := by
  have hp : (∏ j ∈ range (n + 1), (x + (j : ℝ))) ≠ 0 :=
    (prod_pos fun j _ ↦ by positivity).ne'
  have hq : (∏ j ∈ range (n + 1), (x + 1 + (j : ℝ))) ≠ 0 :=
    (prod_pos fun j _ ↦ by positivity).ne'
  have hn : x + (n : ℝ) + 1 ≠ 0 := by positivity
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hprod : (∏ j ∈ range (n + 1), (x + 1 + (j : ℝ))) * x =
      (∏ j ∈ range (n + 1), (x + (j : ℝ))) * (x + n + 1) := by
    have h := prod_range_succ' (fun j : ℕ ↦ x + (j : ℝ)) (n + 1)
    rw [prod_range_succ] at h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc, add_comm,
      add_left_comm] using h.symm
  have hsum : reciprocalSum (x + 1) (n + 1) + 1 / x =
      reciprocalSum x (n + 1) + 1 / (x + n + 1) := by
    unfold reciprocalSum
    have h := sum_range_succ' (fun j : ℕ ↦ 1 / (x + (j : ℝ))) (n + 1)
    rw [sum_range_succ] at h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc, add_comm,
      add_left_comm] using h.symm
  dsimp only [weightedRow, columnRemainder]
  rw [prod_range_succ _ (n + 1)]
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
  have hsum2 : reciprocalSum x (n + 2) = reciprocalSum x (n + 1) + 1 / (x + n + 1) := by
    simp [reciprocalSum, sum_range_succ, Nat.cast_add, add_assoc]
  rw [hsum2]
  generalize hP : (∏ j ∈ range (n + 1), (x + (j : ℝ))) = P at *
  generalize hQ : (∏ j ∈ range (n + 1), (x + 1 + (j : ℝ))) = Q at *
  have hQeq : Q = P * (x + n + 1) / x := (eq_div_iff hx.ne').mpr hprod
  have hHeq : reciprocalSum (x + 1) (n + 1) =
      reciprocalSum x (n + 1) + 1 / (x + n + 1) - 1 / x := by linarith only [hsum]
  rw [hQeq, hHeq]
  field_simp [hp, hn, hN, hx.ne']
  ring

private lemma weightedColumn_hasSum {x : ℝ} (hx : 0 < x) (n : ℕ) :
    HasSum (fun k : ℕ ↦ weightedRow (x + k) n) (columnRemainder x n) := by
  have hzero : Tendsto (fun k : ℕ ↦ columnRemainder (x + k) n) atTop (𝓝 0) := by
    have h (j : ℕ) : Tendsto (fun k : ℕ ↦ (x + k + j)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp <|
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    have ht := ((tendsto_finsetProd (range (n + 1)) (fun j _ ↦ h j)).const_mul
      ((n.factorial : ℝ) / ((n : ℝ) + 1))).mul
      (tendsto_finsetSum (range (n + 1)) (fun j _ ↦ h j))
    simpa [columnRemainder, reciprocalSum, div_eq_mul_inv, prod_inv_distrib,
      sum_const_zero] using ht
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
    dsimp [weightedRow, reciprocalSum]
    positivity) _).mpr
  have hs (k : ℕ) : weightedRow (x + k) n =
      columnRemainder (x + k) n - columnRemainder (x + (k + 1 : ℕ)) n := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
      weightedColumn_step (x := x + k) (by positivity) n
  simp_rw [hs, sum_range_sub']
  simpa using (tendsto_const_nhds (x := columnRemainder x n)).sub hzero

private lemma weightedSeries {x : ℝ} (hx : 0 < x)
    (hs : Summable (fun k : ℕ ↦ 1 / (x + k) ^ 3)) :
    HasSum (columnRemainder x) (2 * ∑' k : ℕ, 1 / (x + k) ^ 3) := by
  let f (k n : ℕ) : ℝ := weightedRow (x + k) n
  have hrow (k : ℕ) : HasSum (f k) (2 / (x + k) ^ 3) :=
    weightedRow_hasSum (by positivity)
  have hcol (n : ℕ) : HasSum (fun k ↦ f k n) (columnRemainder x n) :=
    weightedColumn_hasSum hx n
  have hnonneg (p : ℕ × ℕ) : 0 ≤ f p.1 p.2 := by
    dsimp [f, weightedRow, reciprocalSum]
    positivity
  have hprod : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
    refine (summable_prod_of_nonneg hnonneg).2 ⟨fun k ↦ (hrow k).summable, ?_⟩
    simpa only [(hrow _).tsum_eq, div_eq_mul_inv, mul_one, one_mul] using hs.mul_left 2
  have h := Summable.tsum_comm (f := f) hprod
  simp_rw [(hrow _).tsum_eq, (hcol _).tsum_eq] at h
  have hc : Summable (columnRemainder x) := by
    simpa only [Prod.swap, (hcol _).tsum_eq] using hprod.prod_symm.prod
  apply hc.hasSum_iff.mpr
  rw [h, ← tsum_mul_left]
  congr 1
  funext k
  ring

private lemma halfPower_summable {s : ℕ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1 / 2) ^ s) := by
  have hnat : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) := by
    simpa using Complex.summable_ofReal.mpr (Real.summable_one_div_nat_pow.mpr hs)
  have hodd := hnat.comp_injective (i := fun n : ℕ ↦ 2 * n + 1)
    (by intro a b h; dsimp at h; omega)
  convert hodd.mul_left ((2 : ℂ) ^ s) using 1
  funext n
  dsimp only [Function.comp_def]
  rw [show (n : ℂ) + 1 / 2 = (2 * n + 1) / 2 by ring, div_pow, one_div_div]
  push_cast
  ring

private lemma cubicTail_hasSum (k : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + k + 1 / 2) ^ 3)
      (7 * riemannZeta 3 - 8 * ∑ j ∈ range k, 1 / (2 * (j : ℂ) + 1) ^ 3) := by
  have hnat : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ 3) := by
    simpa using Complex.summable_ofReal.mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  have hsucc : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ 3) := by
    simpa using (summable_nat_add_iff 1).mpr hnat
  have hhalf := halfPower_summable (s := 3) (by decide)
  have htail : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + k + 1 / 2) ^ 3) := by
    simpa [Nat.cast_add, add_assoc] using (summable_nat_add_iff k).mpr hhalf
  have hζ : (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ 3) = riemannZeta 3 := by
    have h := hnat.tsum_eq_zero_add
    rw [show (∑' n : ℕ, 1 / (n : ℂ) ^ 3) = riemannZeta 3 by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
        zeta_nat_eq_tsum_of_gt_one (by decide)]] at h
    simpa using h.symm
  have hbase := (harmonic_nat_sub_half_values 0).2.2.1
  rw [hsucc.tsum_sub hhalf, hζ] at hbase
  have hshift := (harmonic_nat_sub_half_values k).2.2.2 2
  rw [hhalf.tsum_sub htail] at hshift
  apply htail.hasSum_iff.mpr
  norm_num at hshift
  simp only [one_div] at hbase hshift ⊢
  linear_combination -hbase - hshift

private lemma normalized_binomial (m n : ℕ) :
    (4 : ℝ) ^ n / (((n : ℝ) + 1) * ((n + m).choose m : ℝ) * ((n + m).centralBinom : ℝ)) =
      1 / (m.centralBinom : ℝ) * (n.factorial : ℝ) /
        (((n : ℝ) + 1) * ∏ j ∈ range n, ((m : ℝ) + 1 / 2 + j)) := by
  have hc (l : ℕ) : (l.centralBinom : ℝ) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero l
  have hchoose (l : ℕ) : (0 : ℝ) < ((l + m).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left m l)
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : ((n + m).choose m : ℝ) * ((n : ℝ) + m + 1) =
        ((n + 1 + m).choose m : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Nat.choose_mul_succ_eq (n + m) m)
    have hcb : ((n : ℝ) + m + 1) * ((n + 1 + m).centralBinom : ℝ) =
        2 * (2 * ((n : ℝ) + m) + 1) * ((n + m).centralBinom : ℝ) := by
      exact_mod_cast (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Nat.succ_mul_centralBinom_succ (n + m))
    have hp : (∏ j ∈ range n, ((m : ℝ) + 1 / 2 + j)) ≠ 0 :=
      (prod_pos fun j _ ↦ by positivity).ne'
    have hN : (n : ℝ) + 1 ≠ 0 := by positivity
    have hM : (n : ℝ) + m + 1 ≠ 0 := by positivity
    have hP : (m : ℝ) + 1 / 2 + n ≠ 0 := by positivity
    have hNext : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hchEq : ((n + 1 + m).choose m : ℝ) =
        ((n + m).choose m : ℝ) * ((n : ℝ) + m + 1) / ((n : ℝ) + 1) := by
      exact (eq_div_iff hN).mpr hch.symm
    have hcbEq : ((n + 1 + m).centralBinom : ℝ) =
        2 * (2 * ((n : ℝ) + m) + 1) * ((n + m).centralBinom : ℝ) /
          ((n : ℝ) + m + 1) := by
      exact (eq_div_iff hM).mpr (by simpa [mul_comm] using hcb)
    rw [pow_succ, Nat.factorial_succ, prod_range_succ, hchEq, hcbEq]
    push_cast
    have ih' := ih
    field_simp [hc m, hc (n + m), (hchoose n).ne', hp, hN] at ih'
    field_simp [hc m, hc (n + m), (hchoose n).ne', hp, hN, hM, hP, hNext]
    nlinarith only [ih']

private noncomputable def binomialTerm (m n : ℕ) : ℝ :=
  4 ^ n / (((n : ℝ) + 1) * ((n + m).choose m : ℝ) * ((n + m).centralBinom : ℝ))

private lemma binomial_weighted_term (k n : ℕ) :
    binomialTerm (k + 1) n * (∑ j ∈ range (n + (k + 1)), 1 / (2 * (j : ℝ) + 1)) =
      (∑ j ∈ range k, 1 / (2 * (j : ℝ) + 1)) * binomialTerm (k + 1) n +
        (((k : ℝ) + 1) / 4 / (k.centralBinom : ℝ)) / 2 * columnRemainder ((k : ℝ) + 1 / 2) n := by
  have ho : (∑ j ∈ range (n + (k + 1)), 1 / (2 * (j : ℝ) + 1)) =
      (∑ j ∈ range k, 1 / (2 * (j : ℝ) + 1)) +
        1 / 2 * reciprocalSum ((k : ℝ) + 1 / 2) (n + 1) := by
    rw [show n + (k + 1) = k + (n + 1) by omega, sum_range_add]
    congr 1
    rw [reciprocalSum, mul_sum]
    apply sum_congr rfl
    intro j _
    push_cast
    have hj : (k : ℝ) + 1 / 2 + j ≠ 0 := by positivity
    field_simp [hj]
    ring
  have hc : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hp : (∏ j ∈ range (n + 1), ((k : ℝ) + 1 / 2 + j)) =
      (∏ j ∈ range n, (((k + 1 : ℕ) : ℝ) + 1 / 2 + j)) * ((k : ℝ) + 1 / 2) := by
    rw [prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
    congr 1
    apply prod_congr rfl
    intro j _
    ring
  have hP : (∏ j ∈ range n, (((k + 1 : ℕ) : ℝ) + 1 / 2 + j)) ≠ 0 :=
    (prod_pos fun j _ ↦ by positivity).ne'
  have hcentral (l : ℕ) : (l.centralBinom : ℝ) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero l
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hK : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
  rw [ho]
  simp only [binomialTerm, normalized_binomial, columnRemainder]
  rw [hp]
  field_simp [hP, hcentral, hN, hK]
  linear_combination -2 * reciprocalSum ((2 * (k : ℝ) + 1) / 2) (n + 1) * hc

private lemma binomial_summable (k : ℕ)
    (hc : Summable (columnRemainder ((k : ℝ) + 1 / 2))) :
    Summable (binomialTerm (k + 1)) := by
  let c : ℝ := ((k : ℝ) + 1) / 4 / (k.centralBinom : ℝ)
  apply ((hc.mul_left (c / 2)).mul_right (2 * (k : ℝ) + 1)).of_nonneg_of_le
    (fun n ↦ by dsimp [binomialTerm]; positivity)
  intro n
  have h := binomial_weighted_term k n
  have ho : (∑ j ∈ range k, 1 / (2 * (j : ℝ) + 1)) + 1 / (2 * (k : ℝ) + 1) ≤
      ∑ j ∈ range (n + (k + 1)), 1 / (2 * (j : ℝ) + 1) := by
    rw [show n + (k + 1) = k + (n + 1) by omega, sum_range_add, sum_range_succ']
    simp only [Nat.cast_add, add_zero]
    have hp : 0 ≤ ∑ j ∈ range n, 1 / (2 * ((k : ℝ) + (j + 1 : ℕ)) + 1) := by positivity
    simp only [Nat.cast_add, Nat.cast_one] at hp ⊢
    linarith only [hp]
  have hb : 0 ≤ binomialTerm (k + 1) n := by dsimp [binomialTerm]; positivity
  have hmul := mul_le_mul_of_nonneg_right ho hb
  have hdiv : binomialTerm (k + 1) n / (2 * (k : ℝ) + 1) ≤
      c / 2 * columnRemainder ((k : ℝ) + 1 / 2) n := by
    dsimp [c]
    simp only [div_eq_mul_inv] at h hmul ⊢
    nlinarith only [h, hmul]
  exact (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ) + 1)).mp hdiv

@[expose] public section

/-- **An odd harmonic series with binomial and central binomial denominators.** Let $\zeta$ be
the Riemann zeta function, let $O^{(r)}_k = \sum_{j=1}^{k} 1/(2j-1)^r$ be the $k$-th odd harmonic
number of order $r$, and write $O_k = O^{(1)}_k$. For every positive integer $m$,
$$\sum_{n=0}^{\infty} \frac{4^n O_{n+m}}{(n+1) \binom{n+m}{m} \binom{2(n+m)}{n+m}} =
\frac{m}{4 \binom{2(m-1)}{m-1}} \Bigl(7\zeta(3) - 8 O^{(3)}_{m-1} +
O_{m-1} \bigl(3\zeta(2) - 4 O^{(2)}_{m-1}\bigr)\Bigr).$$

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 11, identity (27)
(`integers-2025-A18-thm-11`). -/
public theorem tsum_four_pow_mul_odd_harmonic_div_succ_mul_choose_mul_centralBinom {m : ℕ}
    (hm : 0 < m) :
    ∑' n : ℕ, (4 : ℂ) ^ n * (∑ j ∈ Finset.range (n + m), 1 / (2 * (j : ℂ) + 1)) /
        (((n : ℂ) + 1) * ((n + m).choose m : ℂ) * ((n + m).centralBinom : ℂ)) =
      (m : ℂ) / 4 / ((m - 1).centralBinom : ℂ) *
        (7 * riemannZeta 3 - 8 * ∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℂ) + 1) ^ 3 +
          (∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℂ) + 1)) *
            (3 * riemannZeta 2 - 4 * ∑ j ∈ Finset.range (m - 1), 1 / (2 * (j : ℂ) + 1) ^ 2))
    := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  let x : ℝ := (k : ℝ) + 1 / 2
  let c : ℝ := ((k : ℝ) + 1) / 4 / (k.centralBinom : ℝ)
  let o : ℝ := ∑ j ∈ range k, 1 / (2 * (j : ℝ) + 1)
  have hx : 0 < x := by dsimp [x]; positivity
  have htail : HasSum (fun j : ℕ ↦ ((1 / (x + j) ^ 3 : ℝ) : ℂ))
      (7 * riemannZeta 3 - 8 * ∑ j ∈ range k, 1 / (2 * (j : ℂ) + 1) ^ 3) := by
    refine (cubicTail_hasSum k).congr_fun fun j ↦ ?_
    dsimp [x]
    push_cast
    congr 1
    ring
  have hs : Summable (fun j : ℕ ↦ 1 / (x + j) ^ 3) :=
    Complex.summable_ofReal.mp htail.summable
  have hweighted := weightedSeries hx hs
  have hb := binomial_summable k hweighted.summable
  have hsum : (∑' n : ℕ, binomialTerm (k + 1) n *
      (∑ j ∈ range (n + (k + 1)), 1 / (2 * (j : ℝ) + 1))) =
      o * (∑' n : ℕ, binomialTerm (k + 1) n) +
        c / 2 * (2 * ∑' j : ℕ, 1 / (x + j) ^ 3) := by
    simp_rw [binomial_weighted_term]
    rw [Summable.tsum_add (hb.mul_left o) (hweighted.summable.mul_left (c / 2)),
      tsum_mul_left, tsum_mul_left, hweighted.tsum_eq]
  have hbvalue : (∑' n : ℕ, binomialTerm (k + 1) n) =
      c * (3 * (Real.pi ^ 2 / 6) - 4 * ∑ j ∈ range k, 1 / (2 * (j : ℝ) + 1) ^ 2) := by
    simpa [binomialTerm, c, div_mul_eq_mul_div, mul_div_assoc] using
      tsum_four_pow_div_succ_mul_choose_mul_centralBinom (m := k + 1) (by omega)
  rw [hbvalue] at hsum
  have hζ : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by decide)]
    simpa using (Complex.hasSum_ofReal.mpr hasSum_zeta_two).tsum_eq
  have htailvalue : ((∑' j : ℕ, 1 / (x + j) ^ 3 : ℝ) : ℂ) =
      7 * riemannZeta 3 - 8 * ∑ j ∈ range k, 1 / (2 * (j : ℂ) + 1) ^ 3 := by
    rw [Complex.ofReal_tsum]
    exact htail.tsum_eq
  have hcomplex := congrArg Complex.ofReal hsum
  rw [Complex.ofReal_tsum] at hcomplex
  push_cast at hcomplex
  push_cast at htailvalue
  rw [htailvalue] at hcomplex
  rw [hζ]
  push_cast
  dsimp [binomialTerm, c, o] at hcomplex
  push_cast at hcomplex
  simp_rw [div_mul_eq_mul_div] at hcomplex
  linear_combination hcomplex

end

end MetaMathlibExt
