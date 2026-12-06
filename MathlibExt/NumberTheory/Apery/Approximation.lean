/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from the following developments:
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/Asymptotics.lean
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/ZetaBridge.lean
-/
module

public import MathlibExt.NumberTheory.Apery.Sequences
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import MathlibExt.NumberTheory.Apery.Recurrence
import Mathlib.Analysis.PSeriesComplex
import all MathlibExt.NumberTheory.Apery.Sequences

/-!
# Apéry approximants to ζ(3)

The Casoratian gives strict growth of the approximants and bounds their error.
-/

public section

namespace Apery

open Filter Topology Internal

local notation "ζ₃" => Complex.re (riemannZeta (3 : ℂ))

/-- `(riemannZeta 3).re` is the real series `∑' 1/(n+1)³`. -/
private theorem riemannZeta_three_re_eq_tsum :
    (riemannZeta (3 : ℂ)).re = ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 := by
  have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_cast
  rw [h3, zeta_nat_eq_tsum_of_gt_one (by norm_num : 1 < 3)]
  have hsum : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (3 : ℕ)) := by
    have h := (Complex.summable_one_div_nat_cpow
      (p := ((3 : ℕ) : ℂ))).mpr (by simp : 1 < Complex.re ((3 : ℕ) : ℂ))
    simpa only [Complex.cpow_natCast] using h
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, zero_add]
  have hsum' : Summable (fun n : ℕ => (1 : ℂ) / (((n + 1 : ℕ)) : ℂ) ^ (3 : ℕ)) := by
    have hi : Function.Injective (fun n : ℕ => n + 1) := fun a b h => by simpa using h
    have h2 := hsum.comp_injective hi
    have h3 : ((fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (3 : ℕ)) ∘ (fun n : ℕ => n + 1))
        = (fun n : ℕ => (1 : ℂ) / (((n + 1 : ℕ)) : ℂ) ^ (3 : ℕ)) := rfl
    rwa [h3] at h2
  rw [Complex.re_tsum hsum']
  refine tsum_congr fun n => ?_
  have hc : (((n + 1 : ℕ)) : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hc, ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.ofReal_re]


private theorem zeta3_summable :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ)) ^ 3) :=
    (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
  have h2 := (summable_nat_add_iff 1 (G := ℝ)).mpr h
  simpa only [Nat.cast_add, Nat.cast_one] using h2

private theorem z_eq_range_sum (n : ℕ) :
    cubicPartialSum n = ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 3 := by
  rw [cubicPartialSum_eq_sum]
  have eIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [eIcc, Finset.sum_Ico_eq_sum_range]
  have e : n + 1 - 1 = n := by omega
  rw [e]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  ring

private theorem z_tendsto : Tendsto cubicPartialSum atTop (𝓝 ζ₃) := by
  have h := zeta3_summable.hasSum.tendsto_sum_nat
  have heq : cubicPartialSum = (fun n : ℕ => ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 3) :=
    funext z_eq_range_sum
  rw [heq, riemannZeta_three_re_eq_tsum]
  exact h

/-- Casoratian `wₙ = aₙbₙ₊₁ − aₙ₊₁bₙ`. -/
private noncomputable def casoratianValue (n : ℕ) : ℝ := a n * b (n + 1) - a (n + 1) * b n

private theorem w_zero : casoratianValue 0 = 6 := by
  unfold casoratianValue
  rw [a_zero, b_one, a_one, b_zero]
  norm_num

private theorem casoratian_step (n : ℕ) :
    ((n : ℝ) + 2) ^ 3 * casoratianValue (n + 1) = ((n : ℝ) + 1) ^ 3 * casoratianValue n := by
  have hA := a_recurrence (by omega : 1 ≤ n + 1)
  have hB := b_recurrence (by omega : 1 ≤ n + 1)
  rw [show (n + 1) + 1 = n + 2 from rfl, Nat.add_sub_cancel] at hA hB
  push_cast at hA hB
  unfold casoratianValue
  linear_combination a (n + 1) * hB - b (n + 1) * hA

/-- The Casoratian of the two Apéry sequences at two consecutive indices:
`a n * b (n + 1) - a (n + 1) * b n = 6 / (n + 1) ^ 3`. -/
theorem casoratian (n : ℕ) :
    a n * b (n + 1) - a (n + 1) * b n = 6 / ((n : ℝ) + 1) ^ 3 := by
  change casoratianValue n = _
  suffices h : ∀ m, casoratianValue m = 6 / ((m : ℝ) + 1) ^ 3 from h n
  intro n
  induction n with
  | zero =>
    rw [w_zero]
    norm_num
  | succ n ih =>
    have hstep := casoratian_step n
    rw [ih] at hstep
    have h1 : ((n : ℝ) + 1) ^ 3 ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ^ 3 ≠ 0 := by positivity
    have e6 : ((n : ℝ) + 1) ^ 3 * (6 / ((n : ℝ) + 1) ^ 3) = 6 := by
      rw [← mul_div_assoc, div_eq_iff h1]
      ring
    rw [e6] at hstep
    have ecast : (((n + 1 : ℕ)) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [ecast, eq_div_iff h2]
    linear_combination hstep

/-- Double-sum tail `Sₙ` in `bₙ = aₙzₙ + Sₙ`. -/
private noncomputable def companionCorrection (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, companionSummand n k m

private theorem b_div_a_eq (n : ℕ) : b n / a n = cubicPartialSum n + companionCorrection n / a n := by
  have hb : b n = a n * cubicPartialSum n + companionCorrection n := rfl
  have ha0 : a n ≠ 0 := ne_of_gt (a_pos n)
  rw [hb, add_div, mul_comm (a n) (cubicPartialSum n), mul_div_assoc, div_self ha0, mul_one]

/-- `C(n,m)·m = n·C(n−1,m−1)`, hence `n ≤ m·C(n,m)`. -/
private theorem choose_mul_ge {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (n : ℝ) ≤ (m : ℝ) * ((n.choose m : ℕ) : ℝ) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h : (n' + 1).choose (k' + 1) * (k' + 1)
      = (n' + 1) * (n'.choose k') := by
    rw [Nat.choose_succ_right_eq, ← Nat.choose_mul_succ_eq]
    ring
  have hpos : 1 ≤ n'.choose k' :=
    Nat.choose_pos (by omega : k' ≤ n')
  have hcast : (((n' + 1).choose (k' + 1) : ℕ) : ℝ) * ((k' + 1 : ℕ) : ℝ)
      = ((n' + 1 : ℕ) : ℝ) * ((n'.choose k' : ℕ) : ℝ) := by
    exact_mod_cast h
  have hle : ((n' + 1 : ℕ) : ℝ)
      ≤ ((n' + 1 : ℕ) : ℝ) * ((n'.choose k' : ℕ) : ℝ) := by
    have h1 : ((n' + 1 : ℕ) : ℝ) * 1
        ≤ ((n' + 1 : ℕ) : ℝ) * ((n'.choose k' : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hpos) (by positivity)
    rwa [mul_one] at h1
  rw [mul_comm (((n' + 1).choose (k' + 1) : ℕ) : ℝ)] at hcast
  linarith [hle, hcast]

private theorem bterm_abs (n k m : ℕ) : |companionSummand n k m|
    = binomialSummand n k / (2 * (m : ℝ) ^ 3 * ((n.choose m : ℕ) : ℝ)
      * (((n + m).choose m : ℕ) : ℝ)) := by
  unfold companionSummand
  rw [abs_div, abs_mul]
  have h1 : |(-1 : ℝ) ^ (m + 1)| = 1 := by simp [abs_pow]
  have h2 : |binomialSummand n k| = binomialSummand n k := abs_of_nonneg (binomialSummand_nonneg n k)
  have h3 : |2 * (m : ℝ) ^ 3 * ((n.choose m : ℕ) : ℝ)
      * (((n + m).choose m : ℕ) : ℝ)|
      = 2 * (m : ℝ) ^ 3 * ((n.choose m : ℕ) : ℝ)
        * (((n + m).choose m : ℕ) : ℝ) := abs_of_nonneg (by positivity)
  rw [h1, h2, h3, one_mul]

/-- `∑_{m=1}^{k} 1/m² ≤ 2 − 1/k`, by induction from `k = 1`. -/
private theorem sum_Ico_inv_sq (k : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / (m : ℝ) ^ 2
      ≤ 2 - 1 / (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have eIco : Finset.Ico 1 (1 + 1) = {1} := by decide
    rw [eIco, Finset.sum_singleton]
    norm_num
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1ne : (((m + 1 : ℕ)) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : m + 1 ≠ 0)
    have e2 : (((m + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hstep : (1 : ℝ) / (((m + 1 : ℕ)) : ℝ) ^ 2
        ≤ 1 / (m : ℝ) - 1 / (((m + 1 : ℕ)) : ℝ) := by
      have e : (1 : ℝ) / (m : ℝ) - 1 / (((m + 1 : ℕ)) : ℝ)
          = 1 / ((m : ℝ) * (((m + 1 : ℕ)) : ℝ)) := by
        rw [div_sub_div _ _ (ne_of_gt hmpos) hm1ne]
        congr 1
        push_cast
        ring
      rw [e, e2]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [hmpos.le]
    push_cast at ih hstep ⊢
    linarith [ih, hstep]

private theorem sum_Icc_inv_sq_le_two {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  have eIcc : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [eIcc]
  have h := sum_Ico_inv_sq k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  linarith

private theorem inner_sum_le (n k : ℕ) (hn : 1 ≤ n) (hkn : k ≤ n) :
    ∑ m ∈ Finset.Icc 1 k, |companionSummand n k m| ≤ binomialSummand n k * (1 / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ m ∈ Finset.Icc 1 k,
      |companionSummand n k m| ≤ (binomialSummand n k / (n : ℝ)) * (1 / (2 * (m : ℝ) ^ 2)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := le_trans (Finset.mem_Icc.mp hm).2 hkn
    have hC : (n : ℝ) ≤ (m : ℝ) * ((n.choose m : ℕ) : ℝ) :=
      choose_mul_ge hm1 hmn
    have hC' : (1 : ℝ) ≤ ((((n + m).choose m : ℕ)) : ℝ) := by
      have h : 1 ≤ (n + m).choose m := Nat.choose_pos (Nat.le_add_left m n)
      exact_mod_cast h
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlamnn : (0 : ℝ) ≤ binomialSummand n k := binomialSummand_nonneg n k
    have hden : (2 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ)
        ≤ 2 * (m : ℝ) ^ 3 * ((n.choose m : ℕ) : ℝ)
          * (((n + m).choose m : ℕ) : ℝ) := by
      have h1 : (n : ℝ)
          ≤ ((m : ℝ) * ((n.choose m : ℕ) : ℝ))
            * ((((n + m).choose m : ℕ)) : ℝ) :=
        le_trans hC (le_mul_of_one_le_right (by positivity) hC')
      have h2 : (2 : ℝ) * (m : ℝ) ^ 2 * (n : ℝ)
          ≤ 2 * (m : ℝ) ^ 2 * (((m : ℝ) * ((n.choose m : ℕ) : ℝ))
            * ((((n + m).choose m : ℕ)) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      rwa [show (2 : ℝ) * (m : ℝ) ^ 2 * (((m : ℝ) * ((n.choose m : ℕ) : ℝ))
          * ((((n + m).choose m : ℕ)) : ℝ))
        = 2 * (m : ℝ) ^ 3 * ((n.choose m : ℕ) : ℝ)
          * (((n + m).choose m : ℕ) : ℝ) from by ring] at h2
    have hYpos : (0 : ℝ) < 2 * (m : ℝ) ^ 2 * (n : ℝ) := by positivity
    have hle : binomialSummand n k / (2 * (m : ℝ) ^ 3 * ((n.choose m : ℕ) : ℝ)
          * (((n + m).choose m : ℕ) : ℝ))
        ≤ binomialSummand n k / (2 * (m : ℝ) ^ 2 * (n : ℝ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hlamnn
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le hYpos hden
    have ef : (binomialSummand n k / (n : ℝ)) * (1 / (2 * (m : ℝ) ^ 2))
        = binomialSummand n k / (2 * (m : ℝ) ^ 2 * (n : ℝ)) := by
      rw [div_mul_div_comm, mul_one]
      congr 1
      ring
    rw [bterm_abs, ef]
    exact hle
  have hsum1 : ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / (2 * (m : ℝ) ^ 2) ≤ 1 := by
    by_cases hk0 : k = 0
    · subst hk0
      rw [show Finset.Icc 1 0 = ∅ from Finset.Icc_eq_empty (by norm_num)]
      simp
    · have hk1 : 1 ≤ k := by omega
      have hsq := sum_Icc_inv_sq_le_two hk1
      have h2 : ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / (2 * (m : ℝ) ^ 2)
          = (1 / 2) * ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / (m : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [one_div_mul_one_div]
      rw [h2]
      have h3 : (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / (m : ℝ) ^ 2
          ≤ (1 / 2) * 2 :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
      rwa [show (1 / 2 : ℝ) * 2 = 1 from by norm_num] at h3
  calc ∑ m ∈ Finset.Icc 1 k, |companionSummand n k m|
      ≤ ∑ m ∈ Finset.Icc 1 k,
          (binomialSummand n k / (n : ℝ)) * (1 / (2 * (m : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = (binomialSummand n k / (n : ℝ))
        * ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / (2 * (m : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (binomialSummand n k / (n : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hsum1
          (div_nonneg (binomialSummand_nonneg n k) (le_of_lt hnpos))
    _ = binomialSummand n k * (1 / (n : ℝ)) := by rw [mul_one, div_eq_mul_inv, one_div]

private theorem S_abs_le (n : ℕ) (hn : 1 ≤ n) : |companionCorrection n| ≤ (1 / (n : ℝ)) * a n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold companionCorrection
  calc |∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, companionSummand n k m|
      ≤ ∑ k ∈ Finset.Icc 1 n, |∑ m ∈ Finset.Icc 1 k, companionSummand n k m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, |companionSummand n k m| :=
        Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k ∈ Finset.Icc 1 n, binomialSummand n k * (1 / (n : ℝ)) :=
        Finset.sum_le_sum (fun k hk =>
          inner_sum_le n k hn (Finset.mem_Icc.mp hk).2)
    _ = (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, binomialSummand n k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact mul_comm _ _
    _ ≤ (1 / (n : ℝ)) * a n := by
        have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) :=
          div_nonneg zero_le_one (le_of_lt hnpos)
        have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
          intro k hk
          simp only [Finset.mem_range]
          have hkle := (Finset.mem_Icc.mp hk).2
          omega
        rw [a_eq_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x _ _ => binomialSummand_nonneg n x)) hnn

private theorem S_div_a_tendsto : Tendsto (fun n => companionCorrection n / a n) atTop (𝓝 0) := by
  have habs : Tendsto (fun n => |companionCorrection n / a n|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with n hn
    have ha0 : a n ≠ 0 := ne_of_gt (a_pos n)
    have e : |companionCorrection n / a n| = |companionCorrection n| / a n := by
      rw [abs_div, abs_of_nonneg (le_of_lt (a_pos n))]
    have hle : |companionCorrection n| / a n ≤ ((1 / (n : ℝ)) * a n) / a n :=
      div_le_div_of_nonneg_right (S_abs_le n hn) (le_of_lt (a_pos n))
    have e2 : ((1 / (n : ℝ)) * a n) / a n = 1 / (n : ℝ) := by
      rw [div_eq_iff ha0]
    rw [e]
    linarith [hle, e2]
  have habsN : Tendsto (fun n => ‖companionCorrection n / a n‖) atTop (𝓝 0) := by
    simp only [Real.norm_eq_abs]
    exact habs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habsN

/-- The ratios of the Apéry sequences converge to the real value of ζ(3). -/
theorem tendsto_b_div_a : Tendsto (fun n => b n / a n) atTop (𝓝 ζ₃) := by
  have h := z_tendsto.add S_div_a_tendsto
  rw [add_zero] at h
  have heq : (fun n => b n / a n) = (fun n => cubicPartialSum n + companionCorrection n / a n) :=
    funext b_div_a_eq
  rw [heq]
  exact h

private theorem step_eq (n : ℕ) : b (n + 1) / a (n + 1) - b n / a n
    = casoratianValue n / (a n * a (n + 1)) := by
  have h0 : a n ≠ 0 := ne_of_gt (a_pos n)
  have h1 : a (n + 1) ≠ 0 := ne_of_gt (a_pos (n + 1))
  unfold casoratianValue
  rw [div_sub_div _ _ h1 h0,
    div_eq_div_iff (mul_ne_zero h1 h0) (mul_ne_zero h0 h1)]
  ring

private theorem step_pos (n : ℕ) : 0 < b (n + 1) / a (n + 1) - b n / a n := by
  rw [step_eq n]
  unfold casoratianValue
  rw [casoratian n]
  have ha0 : (0 : ℝ) < a n := a_pos n
  have ha1 : (0 : ℝ) < a (n + 1) := a_pos (n + 1)
  positivity

/-- The Apéry approximants are strictly increasing. -/
theorem strictMono_b_div_a : StrictMono (fun n => b n / a n) :=
  strictMono_nat_of_lt_succ (fun n => by have h := step_pos n; linarith)

/-- Every Apéry approximant lies strictly below ζ(3). -/
theorem zeta_three_sub_b_div_a_pos (n : ℕ) : 0 < ζ₃ - b n / a n := by
  have hlim : ∀ᶠ m in atTop, b (n + 1) / a (n + 1) ≤ b m / a m := by
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    exact strictMono_b_div_a.monotone hm
  have hle : b (n + 1) / a (n + 1) ≤ ζ₃ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_b_div_a hlim
  have hlt : b n / a n < b (n + 1) / a (n + 1) :=
    strictMono_b_div_a (Nat.lt_succ_self n)
  linarith

private theorem partial_le (n m : ℕ) (hn : 1 ≤ n) :
    b (n + m) / a (n + m) - b n / a n
      ≤ 6 / ((a n * a (n + 1)) * ((n : ℝ) + 1)) := by
  have h := Finset.sum_range_sub (fun j => b (n + j) / a (n + j)) m
  simp only [Nat.add_zero] at h
  rw [← h]
  have hterm : ∀ j ∈ Finset.range m,
      b (n + (j + 1)) / a (n + (j + 1)) - b (n + j) / a (n + j)
        ≤ (6 / ((n : ℝ) + j + 1) ^ 3) / (a n * a (n + 1)) := by
    intro j _
    have e1 : n + (j + 1) = (n + j) + 1 := by omega
    rw [e1, step_eq (n + j)]
    unfold casoratianValue
    rw [casoratian (n + j)]
    have ecast : (((n + j : ℕ)) : ℝ) = (n : ℝ) + (j : ℝ) := by
      rw [Nat.cast_add]
    rw [ecast]
    have hmono1 : a n ≤ a (n + j) := a_mono (by omega : n ≤ n + j)
    have hmono2 : a (n + 1) ≤ a ((n + j) + 1) :=
      a_mono (by omega : n + 1 ≤ (n + j) + 1)
    have hpos1 : (0 : ℝ) < a n * a (n + 1) :=
      mul_pos (a_pos n) (a_pos (n + 1))
    have hle : a n * a (n + 1) ≤ a (n + j) * a ((n + j) + 1) :=
      mul_le_mul hmono1 hmono2 (le_of_lt (a_pos (n + 1)))
        (le_of_lt (a_pos (n + j)))
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hpos1 hle
  have h63 : ∑ j ∈ Finset.range m, 6 / ((n : ℝ) + j + 1) ^ 3
      ≤ 6 / ((n : ℝ) + 1) := by
    have h6 : ∑ j ∈ Finset.range m, 6 / ((n : ℝ) + j + 1) ^ 3
        = 6 * ∑ j ∈ Finset.range m, 1 / ((n : ℝ) + j + 1) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_one_div]
    have h13 : ∑ j ∈ Finset.range m, 1 / ((n : ℝ) + j + 1) ^ 3
        ≤ 1 / ((n : ℝ) + 1) := by
      have hterm3 : ∀ j ∈ Finset.range m,
          (1 : ℝ) / ((n : ℝ) + j + 1) ^ 3
            ≤ 1 / ((n : ℝ) + j + 1) - 1 / ((n : ℝ) + ((j + 1 : ℕ) : ℝ) + 1) := by
        intro j _
        set X : ℝ := (n : ℝ) + j + 1 with hX
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hjR : (0 : ℝ) ≤ (j : ℝ) := by positivity
        have hX2 : (2 : ℝ) ≤ X := by rw [hX]; linarith [hnR, hjR]
        have hXne : X ≠ 0 := ne_of_gt (by linarith [hX2])
        have hX1ne : X + 1 ≠ 0 := ne_of_gt (by linarith [hX2])
        have hXX : (0 : ℝ) < X * (X + 1) :=
          mul_pos (by linarith [hX2]) (by linarith [hX2])
        have eX : X + 1 = (n : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 := by
          rw [hX]; push_cast; ring
        have e : (1 : ℝ) / X - 1 / (X + 1) = 1 / (X * (X + 1)) := by
          rw [div_sub_div _ _ hXne hX1ne]
          congr 1
          ring
        have hle : (1 : ℝ) / X ^ 3 ≤ 1 / (X * (X + 1)) := by
          apply one_div_le_one_div_of_le hXX
          have hsq : X + 1 ≤ X ^ 2 := by nlinarith [sq_nonneg (X - 2), hX2]
          calc X * (X + 1) ≤ X * X ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by linarith [hX2])
            _ = X ^ 3 := by ring
        rw [← eX, e]
        exact hle
      calc ∑ j ∈ Finset.range m, 1 / ((n : ℝ) + j + 1) ^ 3
          ≤ ∑ j ∈ Finset.range m,
              (1 / ((n : ℝ) + j + 1) - 1 / ((n : ℝ) + ((j + 1 : ℕ) : ℝ) + 1)) :=
            Finset.sum_le_sum hterm3
        _ ≤ 1 / ((n : ℝ) + 1) := by
            have ht : ∑ j ∈ Finset.range m,
                  (1 / ((n : ℝ) + j + 1) - 1 / ((n : ℝ) + ((j + 1 : ℕ) : ℝ) + 1))
                = 1 / ((n : ℝ) + ((0 : ℕ) : ℝ) + 1)
                  - 1 / ((n : ℝ) + (m : ℝ) + 1) :=
              Finset.sum_range_sub' (fun j => 1 / ((n : ℝ) + j + 1)) m
            rw [ht]
            simp only [Nat.cast_zero, add_zero]
            exact sub_le_self _ (by positivity)
    rw [h6]
    have hmul := mul_le_mul_of_nonneg_left h13 (by norm_num : (0 : ℝ) ≤ 6)
    rwa [mul_one_div] at hmul
  have hDnn : (0 : ℝ) ≤ a n * a (n + 1) :=
    le_of_lt (mul_pos (a_pos n) (a_pos (n + 1)))
  calc ∑ j ∈ Finset.range m,
        (b (n + (j + 1)) / a (n + (j + 1)) - b (n + j) / a (n + j))
      ≤ ∑ j ∈ Finset.range m,
          (6 / ((n : ℝ) + j + 1) ^ 3) / (a n * a (n + 1)) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range m, 6 / ((n : ℝ) + j + 1) ^ 3)
        / (a n * a (n + 1)) := by rw [Finset.sum_div]
    _ ≤ (6 / ((n : ℝ) + 1)) / (a n * a (n + 1)) :=
        div_le_div_of_nonneg_right h63 hDnn
    _ = 6 / ((a n * a (n + 1)) * ((n : ℝ) + 1)) := by
        rw [div_div]
        congr 1
        ring

/-- For `1 ≤ n`, an upper bound on the error of the Apéry approximants:
`ζ₃ - b n / a n ≤ 6 / (a n * a (n + 1) * (n + 1))`. -/
theorem zeta_three_sub_b_div_a_le (n : ℕ) (hn : 1 ≤ n) :
    ζ₃ - b n / a n ≤ 6 / ((a n * a (n + 1)) * ((n : ℝ) + 1)) := by
  have hlim : Tendsto (fun m => b (n + m) / a (n + m) - b n / a n) atTop
      (𝓝 (ζ₃ - b n / a n)) := by
    have h2 := tendsto_b_div_a.comp (tendsto_add_atTop_nat n)
    have heq : (fun m => b (m + n) / a (m + n)) =ᶠ[atTop]
        (fun m => b (n + m) / a (n + m)) :=
      Eventually.of_forall (fun m => by
        change b (m + n) / a (m + n) = b (n + m) / a (n + m)
        rw [add_comm m n])
    have h1 : Tendsto (fun m => b (n + m) / a (n + m)) atTop (𝓝 ζ₃) :=
      h2.congr' heq
    exact h1.sub tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (Eventually.of_forall (fun m => partial_le n m hn))


end Apery
