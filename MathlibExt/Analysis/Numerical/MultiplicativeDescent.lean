/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Deterministic descent with multiplicative errors

For `a (n + 1) + d n ≤ (1 + c n) * a n + e n`, divide the step by
 the product of the gains through that step. The normalized energy, plus
 accumulated normalized dissipation and minus accumulated normalized errors,
 is nonincreasing. Summable nonnegative `c` bounds the gain product; with
 summable nonnegative `e`, the original energy converges and the total
 dissipation is finite. The final budget retains the limiting energy.
-/

public section

open Filter Topology BigOperators

/-- The product of the multiplicative gains strictly before index `n`. -/
@[expose] noncomputable def descentGainProduct (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (1 + c k)

private theorem descentGainProduct_succ (c : ℕ → ℝ) (n : ℕ) :
    descentGainProduct c (n + 1) = descentGainProduct c n * (1 + c n) :=
  Finset.prod_range_succ _ _

private theorem descentGainProduct_one_le (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (n : ℕ) :
    1 ≤ descentGainProduct c n := by
  induction n with
  | zero => simp [descentGainProduct]
  | succ n ih =>
    rw [descentGainProduct_succ]
    exact one_le_mul_of_one_le_of_one_le ih (by linarith [hc n])

private theorem descentGainProduct_pos (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (n : ℕ) :
    0 < descentGainProduct c n := zero_lt_one.trans_le (descentGainProduct_one_le c hc n)

private theorem descentGainProduct_le_exp (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (n : ℕ) :
    descentGainProduct c n ≤ Real.exp (∑ k ∈ Finset.range n, c k) := by
  induction n with
  | zero => simp [descentGainProduct]
  | succ n ih =>
    rw [descentGainProduct_succ, Finset.sum_range_succ, Real.exp_add]
    exact mul_le_mul ih (by simpa only [add_comm] using Real.add_one_le_exp (c n))
      (by linarith [hc n]) (Real.exp_nonneg _)

private theorem normalizedDescent_step (a d c e : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (step : ∀ n, a (n + 1) + d n ≤ (1 + c n) * a n + e n) (n : ℕ) :
    a (n + 1) / descentGainProduct c (n + 1) + d n / descentGainProduct c (n + 1) ≤
      a n / descentGainProduct c n + e n / descentGainProduct c (n + 1) := by
  have scaled := div_le_div_of_nonneg_right (step n) (descentGainProduct_pos c hc (n + 1)).le
  have cancel : (1 + c n) * a n / descentGainProduct c (n + 1) =
      a n / descentGainProduct c n := by
    rw [descentGainProduct_succ, mul_comm (descentGainProduct c n) (1 + c n)]
    exact mul_div_mul_left _ _ (by linarith [hc n])
  simpa only [add_div, cancel] using scaled

/-- A finite normalized budget. Dissipation and error at step `k` use the scale at `k+1`. -/
theorem weighted_dissipation_sum_range_le_of_multiplicative_descent (a d c e : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n) (step : ∀ n, a (n + 1) + d n ≤ (1 + c n) * a n + e n)
    (n : ℕ) :
    a n / descentGainProduct c n + (∑ k ∈ Finset.range n, d k / descentGainProduct c (k + 1)) ≤
      a 0 + (∑ k ∈ Finset.range n, e k / descentGainProduct c (k + 1)) := by
  induction n with
  | zero => simp [descentGainProduct]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linarith [normalizedDescent_step a d c e hc step n]

/-- Summable gain increments and errors give summable dissipation and a nonnegative
energy limit, with the limit retained in the total budget. -/
theorem exists_limit_and_summable_of_multiplicative_descent (a d c e : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hd : ∀ n, 0 ≤ d n) (hc : ∀ n, 0 ≤ c n) (he : ∀ n, 0 ≤ e n)
    (cs : Summable c) (es : Summable e)
    (step : ∀ n, a (n + 1) + d n ≤ (1 + c n) * a n + e n) :
    Summable d ∧ ∃ l : ℝ, 0 ≤ l ∧ Tendsto a atTop (𝓝 l) ∧
      l + (∑' k, d k) ≤ Real.exp (∑' k, c k) * (a 0 + ∑' k, e k) := by
  let P := descentGainProduct c
  let C := Real.exp (∑' k, c k)
  let A (n : ℕ) := a n / P n
  let D (n : ℕ) := d n / P (n + 1)
  let E (n : ℕ) := e n / P (n + 1)
  have pos (n : ℕ) : 0 < P n := descentGainProduct_pos c hc n
  have Pupper (n : ℕ) : P n ≤ C :=
    (descentGainProduct_le_exp c hc n).trans
      (Real.exp_le_exp.mpr (cs.sum_le_tsum (Finset.range n) (fun k _ ↦ hc k)))
  have A0 (n : ℕ) : 0 ≤ A n := div_nonneg (ha n) (pos n).le
  have D0 (n : ℕ) : 0 ≤ D n := div_nonneg (hd n) (pos _).le
  have E0 (n : ℕ) : 0 ≤ E n := div_nonneg (he n) (pos _).le
  have Eupper (n : ℕ) : E n ≤ e n := div_le_self (he n) (descentGainProduct_one_le c hc _)
  have Es : Summable E := es.of_nonneg_of_le E0 Eupper
  have weighted (n : ℕ) : A n + (∑ k ∈ Finset.range n, D k) ≤ a 0 + ∑ k ∈ Finset.range n, E k :=
    weighted_dissipation_sum_range_le_of_multiplicative_descent a d c e hc step n
  have finite (n : ℕ) : a n + (∑ k ∈ Finset.range n, d k) ≤
      C * (a 0 + ∑ k ∈ Finset.range n, e k) := by
    have unscaleA : a n ≤ C * A n := calc
      a n = P n * A n := (mul_div_cancel₀ _ (pos n).ne').symm
      _ ≤ C * A n := mul_le_mul_of_nonneg_right (Pupper n) (A0 n)
    have unscaleD : (∑ k ∈ Finset.range n, d k) ≤ C * ∑ k ∈ Finset.range n, D k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      calc
        d k = P (k + 1) * D k := (mul_div_cancel₀ _ (pos _).ne').symm
        _ ≤ C * D k := mul_le_mul_of_nonneg_right (Pupper _) (D0 k)
    calc
      a n + (∑ k ∈ Finset.range n, d k) ≤ C * A n + C * ∑ k ∈ Finset.range n, D k :=
        add_le_add unscaleA unscaleD
      _ = C * (A n + ∑ k ∈ Finset.range n, D k) := by rw [mul_add]
      _ ≤ C * (a 0 + ∑ k ∈ Finset.range n, E k) :=
        mul_le_mul_of_nonneg_left (weighted n) (Real.exp_nonneg _)
      _ ≤ C * (a 0 + ∑ k ∈ Finset.range n, e k) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (Finset.sum_le_sum
          (fun k _ ↦ Eupper k))) (Real.exp_nonneg _)
  have ds : Summable d := by
    apply summable_of_sum_range_le hd (c := C * (a 0 + ∑' k, e k))
    intro n
    calc
      (∑ k ∈ Finset.range n, d k) ≤ a n + (∑ k ∈ Finset.range n, d k) := by linarith [ha n]
      _ ≤ C * (a 0 + ∑ k ∈ Finset.range n, e k) := finite n
      _ ≤ C * (a 0 + ∑' k, e k) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (le_refl _) (es.sum_le_tsum (Finset.range n) (fun k _ ↦ he k)))
          (Real.exp_nonneg _)
  let S (n : ℕ) := ∑ k ∈ Finset.range n, E k
  let B (n : ℕ) := A n - S n
  have Banti : Antitone B := antitone_nat_of_succ_le (by
    intro n
    change A (n + 1) - (∑ k ∈ Finset.range (n + 1), E k) ≤ A n - (∑ k ∈ Finset.range n, E k)
    rw [Finset.sum_range_succ]
    have h : A (n + 1) + D n ≤ A n + E n := normalizedDescent_step a d c e hc step n
    linarith [D0 n])
  have Blower : BddBelow (Set.range B) := by
    refine ⟨-(∑' k, E k), ?_⟩
    rintro _ ⟨n, rfl⟩
    change -(∑' k, E k) ≤ A n - (∑ k ∈ Finset.range n, E k)
    linarith [A0 n, Es.sum_le_tsum (Finset.range n) (fun k _ ↦ E0 k)]
  have Pmono : Monotone P := monotone_nat_of_le_succ (by
    intro n
    change P n ≤ descentGainProduct c (n + 1)
    rw [descentGainProduct_succ]
    calc
      P n = P n * 1 := (mul_one _).symm
      _ ≤ P n * (1 + c n) :=
        mul_le_mul_of_nonneg_left (by linarith [hc n]) (pos n).le)
  have Pbounded : BddAbove (Set.range P) := ⟨C, by rintro _ ⟨n, rfl⟩; exact Pupper n⟩
  have Etend : Tendsto S atTop (𝓝 (∑' k, E k)) := Es.hasSum.tendsto_sum_nat
  have Atend : Tendsto A atTop (𝓝 ((⨅ n, B n) + ∑' k, E k)) := by
    simpa only [B, sub_add_cancel] using (tendsto_atTop_ciInf Banti Blower).add Etend
  let l := (⨆ n, P n) * ((⨅ n, B n) + ∑' k, E k)
  have identity (n : ℕ) : P n * A n = a n := mul_div_cancel₀ _ (pos n).ne'
  have limit : Tendsto a atTop (𝓝 l) := by
    simpa only [l, identity] using (tendsto_atTop_ciSup Pmono Pbounded).mul Atend
  refine ⟨ds, l, le_of_tendsto_of_tendsto tendsto_const_nhds limit (Eventually.of_forall ha),
    limit, ?_⟩
  exact le_of_tendsto_of_tendsto (limit.add ds.hasSum.tendsto_sum_nat)
    (tendsto_const_nhds.mul (tendsto_const_nhds.add es.hasSum.tendsto_sum_nat))
    (Eventually.of_forall finite)
