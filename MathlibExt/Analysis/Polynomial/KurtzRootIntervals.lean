/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Kurtz's criterion and isolating intervals for negative real roots -/

public noncomputable section
namespace Polynomial
open Finset

namespace Kurtz

-- On the increasing side of the largest term, sign the partial sum by its last term.
private lemma prefix_bound (b : ℕ → ℝ) (j : ℕ) (nn : 0 ≤ b 0)
    (inc : ∀ u < j, b u ≤ b (u + 1)) :
    let s := (-1 : ℝ) ^ j * ∑ u ∈ range (j + 1), (-1 : ℝ) ^ u * b u
    0 ≤ s ∧ s ≤ b j := by
  dsimp only
  induction j with
  | zero => simpa using nn
  | succ j ih =>
    have h := ih (fun u hu ↦ inc u (by omega))
    rw [sum_range_succ, pow_succ]
    rcases neg_one_pow_eq_or ℝ j with e | e <;> simp only [e] at h ⊢ <;>
      constructor <;> linarith [inc j (by omega)]

-- On the decreasing side, sign by the first term instead and read from right to left.
private lemma suffix_bound (b : ℕ → ℝ) (j m : ℕ) (nn : ∀ u, 0 ≤ b u)
    (dec : ∀ u ≥ j, b (u + 1) ≤ b u) :
    let s := (-1 : ℝ) ^ j * ∑ i ∈ range m, (-1 : ℝ) ^ (j + i) * b (j + i)
    0 ≤ s ∧ s ≤ b j := by
  dsimp only
  induction m generalizing j with
  | zero => simpa using nn j
  | succ m ih =>
    have h := ih (j + 1) (fun u hu ↦ dec u (by omega))
    rw [sum_range_succ']; simp only [Nat.add_zero]
    have shift (i : ℕ) : j + (i + 1) = j + 1 + i := by omega
    have sums : (∑ i ∈ range m, (-1 : ℝ) ^ (j + (i + 1)) * b (j + (i + 1))) =
        ∑ i ∈ range m, (-1 : ℝ) ^ (j + 1 + i) * b (j + 1 + i) := by
      apply sum_congr rfl; intro i _; rw [shift i]
    rw [sums]
    rw [pow_succ] at h
    rcases neg_one_pow_eq_or ℝ j with e | e <;> simp only [e] at h ⊢ <;>
      constructor <;> linarith [dec j le_rfl]

private def radius (p : ℝ[X]) (k : ℕ) : ℝ :=
  if k = 0 then 0 else 2 * p.coeff (k - 1) / p.coeff k

private lemma radius_step (p : ℝ[X]) {i : ℕ} (hi : i + 1 < p.natDegree)
    (pos : ∀ j ≤ p.natDegree, 0 < p.coeff j)
    (concave : ∀ j, 0 < j → j < p.natDegree → 4 * p.coeff (j - 1) * p.coeff (j + 1) <
      p.coeff j ^ 2) : 4 * radius p (i + 1) < radius p (i + 2) := by
  simp [radius]; have h := concave (i + 1) (by omega) hi
  simp only [Nat.add_one_sub_one] at h
  field_simp [pos (i + 1) (by omega), pos (i + 2) (by omega)]; nlinarith

private lemma sign_at (p : ℝ[X]) (pos : ∀ j ≤ p.natDegree, 0 < p.coeff j)
    (step : ∀ i, i + 1 < p.natDegree → 4 * radius p (i + 1) < radius p (i + 2))
    (mono : StrictMonoOn (radius p) (Set.Iic p.natDegree)) (j : ℕ) (hj : j < p.natDegree) :
    0 < (-1 : ℝ) ^ (j + 1) * p.eval (-radius p (j + 1)) := by
  let t := radius p (j + 1)
  have tp : 0 < t := by simpa [t, radius] using
    (mono (a := 0) (b := j + 1) (by simp) (by simpa using hj) (by omega))
  let b (i : ℕ) := p.coeff i * t ^ i
  have cn (i : ℕ) : 0 ≤ p.coeff i := by
    by_cases hi : i ≤ p.natDegree
    · exact (pos i hi).le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  have nn (i : ℕ) : 0 ≤ b i := mul_nonneg (cn i) (pow_nonneg tp.le _)
  have ratio (i : ℕ) (h : i < p.natDegree) :
      radius p (i + 1) * p.coeff (i + 1) = 2 * p.coeff i := by
    simp [radius, div_mul_cancel₀ _ (pos (i + 1) h).ne']
  have inc (i : ℕ) (h : i < j) : b i ≤ b (i + 1) := by
    have le : radius p (i + 1) ≤ t := mono.monotoneOn
      (by simpa using (show i + 1 ≤ p.natDegree by omega))
      (by simpa using (show j + 1 ≤ p.natDegree by omega)) (by omega)
    have hc := mul_le_mul_of_nonneg_right le (cn (i + 1))
    rw [ratio _ (by omega)] at hc
    dsimp [b]; rw [pow_succ]; nlinarith [mul_nonneg
      (show 0 ≤ t * p.coeff (i + 1) - p.coeff i by linarith [cn i]) (pow_nonneg tp.le i)]
  have eq : b (j + 1) = 2 * b j := by
    dsimp [b]; rw [pow_succ]; have e := ratio j hj; change t * _ = _ at e
    linear_combination t ^ j * e
  have small (i : ℕ) (h : j + 1 ≤ i) : 2 * b (i + 1) ≤ b i := by
    by_cases hi : i < p.natDegree
    · have le : radius p (j + 2) ≤ radius p (i + 1) := mono.monotoneOn
        (by simpa using (show j + 2 ≤ p.natDegree by omega))
        (by simpa using (show i + 1 ≤ p.natDegree by omega)) (by omega)
      have four : 4 * t ≤ radius p (i + 1) := (step j (by omega)).le.trans le
      have hc := mul_le_mul_of_nonneg_right four (cn (i + 1)); rw [ratio _ hi] at hc
      dsimp [b]; rw [pow_succ]; nlinarith [mul_nonneg
        (show 0 ≤ p.coeff i - 2 * t * p.coeff (i + 1) by linarith) (pow_nonneg tp.le i)]
    · simp [b, coeff_eq_zero_of_natDegree_lt (show p.natDegree < i + 1 by omega),
        mul_nonneg (cn i) (pow_nonneg tp.le i)]
  have near : 2 * b (j + 2) < b (j + 1) := by
    by_cases h : j + 1 < p.natDegree
    · have hc := mul_lt_mul_of_pos_right (step j h) (pos (j + 2) (by omega))
      change 4 * t * _ < _ at hc; rw [ratio _ h] at hc
      dsimp [b]; rw [pow_succ t (j + 1)]; nlinarith [mul_pos
        (show 0 < p.coeff (j + 1) - 2 * t * p.coeff (j + 2) by linarith) (pow_pos tp (j + 1))]
    · simp [b, coeff_eq_zero_of_natDegree_lt (show p.natDegree < j + 2 by omega),
        mul_pos (pos (j + 1) (by omega)) (pow_pos tp _)]
  -- The central term exceeds the cost of both oppositely signed neighbors.
  have left := prefix_bound b j (nn 0) inc
  let m := p.natDegree - (j + 1)
  have right := suffix_bound b (j + 2) m nn
    (fun u hu ↦ by linarith [small u (by omega), nn (u + 1)])
  have ev : p.eval (-t) = ∑ u ∈ range (p.natDegree + 1), (-1 : ℝ) ^ u * b u := by
    rw [eval_eq_sum_range]; apply sum_congr rfl; intro i _; rw [neg_pow]; dsimp [b]; ring
  change 0 < (-1 : ℝ) ^ (j + 1) * p.eval (-t); rw [ev]
  rw [show p.natDegree + 1 = (j + 2) + m by dsimp [m]; omega, sum_range_add, sum_range_succ]
  simp only [pow_succ] at left right ⊢
  rcases neg_one_pow_eq_or ℝ j with e | e <;> simp only [e] at left right ⊢ <;> linarith

end Kurtz

/-- **Kurtz's separated negative roots.** Let $p$ have degree $d\ge1$, positive coefficients
$a_0,\ldots,a_d$, and $a_j^2>4a_{j-1}a_{j+1}$ for $0<j<d$. Set $t_0=0$ and
$t_j=2a_{j-1}/a_j$ for $1\le j\le d$. The $d$ roots of $p$ are simple and real, one in each
open interval $(-t_j,-t_{j-1})$; in particular all are negative.

Source: D. Handelman, *Arguments of zeros of highly log concave polynomials*, Rocky Mountain J.
Math. 43 (2013), no. 1, 149–177, [DOI](https://doi.org/10.1216/RMJ-2013-43-1-149), read in
[arXiv:1009.6022v1](https://arxiv.org/pdf/1009.6022v1), §1, p. 2, attributing the strict
real-negative criterion to D. C. Kurtz [K] (not read). Theorem 1.2, pp. 5–6, gives simplicity
and localization for degrees at least three even under non-strict inequalities. The
localization at the points $t_j$, which satisfy the sign test (*) on p. 6 strictly, and the
degrees one and two are proved here. -/
theorem kurtz_negative_root_intervals (p : ℝ[X]) (hd : 0 < p.natDegree)
    (pos : ∀ j ≤ p.natDegree, 0 < p.coeff j)
    (concave : ∀ j, 0 < j → j < p.natDegree →
      4 * p.coeff (j - 1) * p.coeff (j + 1) < p.coeff j ^ 2) :
    let t (k : ℕ) := if k = 0 then 0 else 2 * p.coeff (k - 1) / p.coeff k
    p.Splits ∧ p.roots.Nodup ∧ ∃ x : Fin p.natDegree → ℝ, StrictAnti x ∧
      univ.val.map x = p.roots ∧ ∀ i, -t (i.val + 1) < x i ∧ x i < -t i.val := by
  let t := Kurtz.radius p
  have step := fun i (hi : i + 1 < p.natDegree) ↦ Kurtz.radius_step p hi pos concave
  have mono : StrictMonoOn t (Set.Iic p.natDegree) := by
    apply strictMonoOn_Iic_of_lt_succ; intro k hk; cases k with
    | zero => simp [t, Kurtz.radius, pos 0 (by omega), pos 1 hd]
    | succ j =>
      have h := step j hk
      have a : 0 < t (j + 1) := by
        simp [t, Kurtz.radius, pos j (by omega), pos (j + 1) (by omega)]
      change t (j + 1) < t (j + 2); change 4 * t (j + 1) < t (j + 2) at h; linarith
  have sign (k : ℕ) (hk : k ≤ p.natDegree) : 0 < (-1 : ℝ) ^ k * p.eval (-t k) := by
    cases k with
    | zero => simpa [t, Kurtz.radius, ← coeff_zero_eq_eval_zero] using pos 0 (by omega)
    | succ j => exact Kurtz.sign_at p pos step mono j hk
  have pn := ne_zero_of_natDegree_gt hd
  have cross (i : Fin p.natDegree) : ∃ x, (-t (i.val + 1) < x ∧ x < -t i.val) ∧ x ∈ p.roots := by
    have ab := neg_lt_neg (mono (a := i.val) (b := i.val + 1) i.isLt.le i.isLt (by omega))
    have a := sign i.val i.isLt.le; have b := sign (i.val + 1) i.isLt
    rw [pow_succ] at b
    have exist : ∃ x ∈ Set.Ioo (-t (i.val + 1)) (-t i.val), p.eval x = 0 := by
      rcases neg_one_pow_eq_or ℝ i.val with e | e <;> rw [e] at a b
      · exact intermediate_value_Ioo ab.le p.continuousOn ⟨by linarith, by linarith⟩
      · exact intermediate_value_Ioo' ab.le p.continuousOn ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, h⟩ := exist; exact ⟨x, hx, (mem_roots pn).mpr h⟩
  choose x inter root using cross
  have anti : StrictAnti x := by
    intro i j ij
    have le : t (i.val + 1) ≤ t j.val := mono.monotoneOn i.isLt j.isLt.le ij
    exact (inter j).2.trans_le (neg_le_neg le) |>.trans (inter i).1
  have nd := Multiset.Nodup.map anti.injective univ.nodup
  have xe : univ.val.map x = p.roots := by
    apply Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset nd).mpr ?_)
    · simpa using p.card_roots'
    · intro v hv; obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hv; exact root i
  refine ⟨splits_iff_card_roots.mpr ?_, xe ▸ nd, x, anti, xe, inter⟩
  rw [← xe]; simp

end Polynomial
