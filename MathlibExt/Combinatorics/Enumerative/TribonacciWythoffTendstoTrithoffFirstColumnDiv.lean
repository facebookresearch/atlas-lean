/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.Combinatorics.Enumerative.TrithoffRowDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber

/-!
# Growth of the first column of the Trithoff array

The first-column entries divided by their one-based row numbers converge to
`α / (α - 1)` when `α ^ 3 = α ^ 2 + α + 1`. A contracting quadratic energy bounds
Tribonacci weight errors geometrically; summing these errors over binary digits
and applying the row-number identity gives the limit.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 6 (`jis-2025-25.5.4-prop-6`).
-/

namespace MetaMathlibExt

private theorem root_bounds (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) :
    3 / 2 < α ∧ α < 2 := by
  have hp : 0 < α := by
    by_contra! h
    have hcube : α ^ 3 ≤ 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg α)]
    nlinarith [sq_nonneg (α + 1 / 2)]
  have h1 : 1 < α := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg α)]
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg α),
      mul_nonneg (sub_nonneg.mpr h) hp.le]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg α),
      mul_nonneg (sub_nonneg.mpr h) hp.le]

private def weightError (α : ℝ) (n : ℕ) : ℝ :=
  (tribonacci (n + 1) : ℝ) - α * tribonacci n

private theorem error_recurrence (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) (n : ℕ) :
    weightError α (n + 2) = -(α - 1) * weightError α (n + 1) - α⁻¹ * weightError α n := by
  have hpos : 0 < α := by linarith [(root_bounds α hα).1]
  have hcoef : α * (α - 1) = 1 + α⁻¹ := by
    have hinv := mul_inv_cancel₀ hpos.ne'
    nlinarith [hα]
  unfold weightError
  rw [show n + 2 + 1 = n + 3 by omega, tribonacci.eq_4]
  simp only [Nat.cast_add]
  rw [show n + 1 + 1 = n + 2 by omega]
  nlinarith [congrArg (fun x : ℝ => x * (tribonacci (n + 1) : ℝ)) hcoef,
    congrArg (fun x : ℝ => x * (tribonacci n : ℝ)) (mul_inv_cancel₀ hpos.ne')]

private theorem error_geometric (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) (n : ℕ) :
    |weightError α n| ≤ 2 * (9 / 10 : ℝ) ^ n := by
  obtain ⟨hlo, hhi⟩ := root_bounds α hα
  have hp : 0 < α := by linarith
  have hb₀ : 0 ≤ α⁻¹ := inv_nonneg.mpr hp.le
  have hinv := mul_inv_cancel₀ hp.ne'
  have hb₁ : 1 / 2 ≤ α⁻¹ := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - α) hb₀]
  have hb₂ : α⁻¹ ≤ 81 / 100 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ α - 3 / 2) hb₀]
  have ha : (α - 1) ^ 2 ≤ 1 := by nlinarith
  let E (i : ℕ) := weightError α (i + 1) ^ 2 +
    (α - 1) * weightError α (i + 1) * weightError α i + α⁻¹ * weightError α i ^ 2
  have henergy (i : ℕ) : E (i + 1) = α⁻¹ * E i := by
    dsimp [E]
    rw [show i + 1 + 1 = i + 2 by omega, error_recurrence α hα]
    ring
  have hbound (i : ℕ) : E i ≤ ((9 / 10 : ℝ) ^ i) ^ 2 := by
    induction i with
    | zero => norm_num [E, weightError, tribonacci]
    | succ i ih =>
      rw [henergy, pow_succ (9 / 10 : ℝ) i]
      have hm := mul_le_mul_of_nonneg_left ih hb₀
      have hm' := mul_le_mul_of_nonneg_right hb₂ (sq_nonneg ((9 / 10 : ℝ) ^ i))
      nlinarith
  have hcoercive : weightError α n ^ 2 ≤ 4 * E n := by
    have hsq := sq_nonneg (2 * weightError α (n + 1) + (α - 1) * weightError α n)
    have hmul := mul_nonneg (sub_nonneg.mpr hb₁) (sq_nonneg (weightError α n))
    have hmul' := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (weightError α n))
    dsimp [E]
    nlinarith
  have hsq : weightError α n ^ 2 ≤ (2 * (9 / 10 : ℝ) ^ n) ^ 2 := by
    nlinarith [hbound n]
  exact abs_le_of_sq_le_sq hsq (by positivity)

private theorem word_error_bound (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (w : List ℕ) (hw : ∀ d ∈ w, d ≤ 1) :
    |(tribonacciValue (1 :: w) : ℝ) - 1 - α * tribonacciValue w| ≤ 20 := by
  have heq : (tribonacciValue (1 :: w) : ℝ) - 1 - α * tribonacciValue w =
      ∑ i ∈ Finset.range w.length, (w.getD i 0 : ℝ) * weightError α (i + 3) := by
    simp only [tribonacciValue, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, one_mul,
      show tribonacci 3 = 1 from rfl, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
      Nat.cast_mul, weightError, Nat.add_assoc, Nat.reduceAdd]
    simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    ring_nf
  rw [heq]
  have hsum : ∑ i ∈ Finset.range w.length, (9 / 10 : ℝ) ^ i ≤ 10 := by
    have hg := geom_sum_mul (9 / 10 : ℝ) w.length
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) w.length]
  calc
    _ ≤ ∑ i ∈ Finset.range w.length, |(w.getD i 0 : ℝ) * weightError α (i + 3)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range w.length, 2 * (9 / 10 : ℝ) ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      have hd : (w.getD i 0 : ℝ) ≤ 1 := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hi)]
        exact_mod_cast hw _ (List.getElem_mem _)
      have hd₀ : (0 : ℝ) ≤ w.getD i 0 := by positivity
      rw [abs_mul, abs_of_nonneg hd₀]
      have h := mul_le_mul_of_nonneg_left (error_geometric α hα (i + 3)) hd₀
      have h' := mul_le_mul_of_nonneg_right hd (by positivity :
        0 ≤ 2 * (9 / 10 : ℝ) ^ (i + 3))
      rw [pow_add] at h h'
      norm_num only [show (9 / 10 : ℝ) ^ 3 = 729 / 1000 by norm_num] at h h'
      have hpow : 0 ≤ (9 / 10 : ℝ) ^ i := by positivity
      nlinarith
    _ ≤ 20 := by rw [← Finset.mul_sum]; linarith

private theorem weight_lower_bound (n : ℕ) : n ≤ tribonacci (n + 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · decide
    · decide
    · decide
    · rw [show n + 1 + 1 + 1 + 2 = (n + 2) + 3 by omega, tribonacci.eq_4]
      have h₀ := ih n (by omega)
      have h₁ := ih (n + 1) (by omega)
      have h₂ := ih (n + 2) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at h₀ h₁ h₂ ⊢
      omega

private theorem first_column_infinite :
    {n : ℕ | 0 < n ∧ ∃ w, IsTribonacciRepr w n ∧ w.getD 0 0 = 1}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  let w := 1 :: (List.replicate (N + 1) 0 ++ [1])
  have hw : ∀ d ∈ w, d ≤ 1 := by
    intro d hd
    simp [w] at hd
    omega
  have hcount : w.count 1 = 2 := by simp [w, List.count_replicate]
  have hvalid : ¬ [1, 1, 1] <:+: w := by
    intro h
    have hc := h.sublist.count_le 1
    simp only [List.count_cons, List.count_nil] at hc
    norm_num at hc
    omega
  have hlast : w.getD (N + 2) 0 = 1 := by
    simp [w]
  have hlarge : N < tribonacciValue w := by
    have hterm := Finset.single_le_sum (fun i (_ : i ∈ Finset.range w.length) =>
      Nat.zero_le (w.getD i 0 * tribonacci (i + 3)))
      (show N + 2 ∈ Finset.range w.length by simp [w])
    rw [hlast, one_mul] at hterm
    have hl := weight_lower_bound (N + 3)
    rw [show N + 3 + 2 = N + 2 + 3 by omega] at hl
    change tribonacci (N + 2 + 3) ≤ tribonacciValue w at hterm
    omega
  refine ⟨tribonacciValue w, ⟨by omega, w, ⟨hw, hvalid, rfl⟩, ?_⟩, hlarge⟩
  simp [w]

/-- **Growth of the first column of the Trithoff array.** Let $\alpha$ be a real number with
$\alpha^3 = \alpha^2 + \alpha + 1$, and let $a_0 < a_1 < a_2 < \cdots$ be the positive integers
that have a Tribonacci representation with least significant digit $1$, in increasing order
(the first column of the Trithoff array, OEIS A003265). Then $a_r / (r + 1)$ tends to
$\alpha / (\alpha - 1)$ as $r \to \infty$.

The limit equals $(\alpha^2 + 1) / 2$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 6 (`jis-2025-25.5.4-prop-6`). -/
public theorem tendsto_trithoff_first_column_div (α : ℝ)
    (hα : α ^ 3 = α ^ 2 + α + 1) :
    Filter.Tendsto
      (fun r : ℕ => (Nat.nth (fun n => 0 < n ∧ ∃ w, IsTribonacciRepr w n ∧ w.getD 0 0 = 1) r
        : ℝ) / (r + 1))
      Filter.atTop (nhds (α / (α - 1)))
    := by
  have hα₁ : 0 < α - 1 := by linarith [(root_bounds α hα).1]
  let column := fun n => 0 < n ∧ ∃ w, IsTribonacciRepr w n ∧ w.getD 0 0 = 1
  have hi : (Set.ofPred column).Infinite := first_column_infinite
  have hbound (r : ℕ) :
      |(Nat.nth column r : ℝ) / (r + 1) - α / (α - 1)| ≤
        (21 / (α - 1)) * (1 / ((r : ℝ) + 1)) := by
    let n := Nat.nth column r
    obtain ⟨hnpos, w, hw, hd⟩ := Nat.nth_mem_of_infinite hi r
    rcases w with _ | ⟨d, w⟩
    · simp at hd
    change d = 1 at hd
    subst d
    have hrow := trithoff_row_number_eq w n hw
    have hr : n - tribonacciValue w - 1 = r := Nat.nth_injective hi hrow.1
    have hnNat : n = tribonacciValue w + r + 1 := by omega
    have hn : (n : ℝ) = (tribonacciValue w : ℝ) + (r : ℝ) + 1 := by
      exact_mod_cast hnNat
    have he := word_error_bound α hα w (fun d hd => hw.1 d (List.mem_cons_of_mem 1 hd))
    rw [show tribonacciValue (1 :: w) = n from hw.2.2] at he
    have he' : |(n : ℝ) - α * tribonacciValue w| ≤ 21 := by
      calc
        _ = |((n : ℝ) - 1 - α * tribonacciValue w) + 1| := by congr 1; ring
        _ ≤ |(n : ℝ) - 1 - α * tribonacciValue w| + |(1 : ℝ)| := abs_add_le _ _
        _ ≤ 21 := by norm_num; linarith
    have hrpos : 0 < (r : ℝ) + 1 := by positivity
    calc
      _ = |(α * tribonacciValue w - (n : ℝ)) / ((α - 1) * ((r : ℝ) + 1))| := by
        congr 1
        change (n : ℝ) / ((r : ℝ) + 1) - α / (α - 1) = _
        field_simp
        nlinarith [hn]
      _ = |(n : ℝ) - α * tribonacciValue w| / ((α - 1) * ((r : ℝ) + 1)) := by
        rw [abs_div, abs_sub_comm, abs_of_pos (mul_pos hα₁ hrpos)]
      _ ≤ 21 / ((α - 1) * ((r : ℝ) + 1)) :=
        div_le_div_of_nonneg_right he' (mul_pos hα₁ hrpos).le
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hzero : Filter.Tendsto
      (fun r : ℕ => (21 / (α - 1)) * (1 / ((r : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := 21 / (α - 1))).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) hbound hzero

end MetaMathlibExt
