/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PositiveEmpiricalProcess.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Probability.PositiveEmpiricalProcess.TupleCounts

/-!
# Half-space events containing a multiset

For $N$ independent samples from a probability vector $\mu$, the event that the count multiset
contains a multiset $G$ lies in a half-space event $\{\sum_j h(y_j) \ge t\}$ whose probability
is at most $\prod_x (e N \mu(x))^{G(x)} / G(x)!$, by Markov's inequality for
$\exp(\sum_j h(y_j))$ (Park and Pham, Section 3.2).
-/

open Finset
open scoped NNReal Nat

namespace MathlibExt.PositiveEmpiricalProcess

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

omit [DecidableEq Ω] in
/-- Markov's inequality for $\exp(\sum_j h(y_j))$ under the product weights. -/
private lemma sum_prod_indicator_le (μ h : Ω → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (t : ℝ) (N : ℕ) :
    ∑ y : Fin N → Ω, (∏ j, μ (y j)) * (if t ≤ ∑ j, h (y j) then 1 else 0) ≤
      Real.exp (-t) * (∑ x, μ x * Real.exp (h x)) ^ N := by
  calc ∑ y : Fin N → Ω, (∏ j, μ (y j)) * (if t ≤ ∑ j, h (y j) then 1 else 0)
      ≤ ∑ y : Fin N → Ω, (∏ j, μ (y j)) * Real.exp (∑ j, h (y j) - t) := by
        refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ ↦ hμ0 _)
        split_ifs with hy
        · exact Real.one_le_exp (by linarith)
        · exact (Real.exp_pos _).le
    _ = Real.exp (-t) * (∑ x, μ x * Real.exp (h x)) ^ N := by
        rw [Fintype.sum_pow, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [sub_eq_neg_add, Real.exp_add, Real.exp_sum, prod_mul_distrib]
        ring

/-- One factor of the cover cost bounds the exponential tilt: for $g \in \mathbb{N}$ and
$m \in \mathbb{R}$ with $m > 0$ when $g > 0$,
$\exp(g - g \log(g / \min(g, m))) \le (e m)^g / g!$. -/
private lemma exp_sub_mul_log_le (g : ℕ) {m : ℝ} (hm : 0 < g → 0 < m) :
    Real.exp (g - g * Real.log (g / min (g : ℝ) m)) ≤ (Real.exp 1 * m) ^ g / (g ! : ℝ) := by
  rcases g.eq_zero_or_pos with rfl | hg
  · simp
  have hm' := hm hg
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  set c := min (g : ℝ) m
  have hc : 0 < c := lt_min hg' hm'
  have hcm : c ≤ m := min_le_right _ _
  have hexp : Real.exp (g - g * Real.log (g / c)) = Real.exp 1 ^ g * c ^ g / (g : ℝ) ^ g := by
    have he : Real.exp (g : ℝ) = Real.exp 1 ^ g := by rw [← Real.exp_nat_mul, mul_one]
    rw [Real.exp_sub, he, Real.exp_nat_mul, Real.exp_log (div_pos hg' hc), div_pow]
    field_simp
  rw [hexp, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hfact : ((g ! : ℕ) : ℝ) ≤ (g : ℝ) ^ g := by exact_mod_cast Nat.factorial_le_pow g
  have hpow : c ^ g ≤ m ^ g := pow_le_pow_left₀ hc.le hcm g
  gcongr

omit [DecidableEq Ω] in
/-- The tilted mass of one point: $m \cdot g / \min(g, N m) \le m + g / N$ for $N > 0$ and
$m > 0$ when $g > 0$. -/
private lemma mul_exp_log_le {N : ℕ} (hN : 0 < N) (g : ℕ) {m : ℝ} (hm : 0 < g → 0 < m) :
    m * Real.exp (Real.log (g / min (g : ℝ) (N * m))) ≤ m + g / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases g.eq_zero_or_pos with rfl | hg
  · simp
  have hm' := hm hg
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hc : 0 < min (g : ℝ) (N * m) := lt_min hg' (by positivity)
  rw [Real.exp_log (div_pos hg' hc)]
  rcases min_cases (g : ℝ) (N * m) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, div_self hg'.ne']
    have : (0 : ℝ) ≤ g / N := by positivity
    linarith
  · rw [h1]
    have : m * (g / (N * m)) = g / N := by field_simp
    linarith

/-- The half-space weights used for a multiset $G$:
$h(x) = \log(G(x) / \min(G(x), N \mu(x)))$, which is $0$ when $G(x) = 0$. -/
private noncomputable def tilt (μ : Ω → ℝ) (N : ℕ) (G : Ω → ℕ) (x : Ω) : ℝ :=
  Real.log (G x / min (G x : ℝ) (N * μ x))

omit [Fintype Ω] [DecidableEq Ω] in
private lemma tilt_nonneg {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (N : ℕ) (G : Ω → ℕ) (x : Ω) :
    0 ≤ tilt μ N G x := by
  have hc0 : 0 ≤ min (G x : ℝ) (N * μ x) := le_min (Nat.cast_nonneg _) (by positivity [hμ0 x])
  rcases hc0.eq_or_lt with h0 | h0
  · rw [tilt, ← h0, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h0).2 (min_le_left _ _))

/-- **A half-space event for a cheap multiset.** Let $\mu$ be a probability vector on a finite
type $\Omega$, $N > 0$, and $G$ a multiset over $\Omega$ with
$\prod_x (e N \mu(x))^{G(x)} / G(x)! < 1$. Then there are $h : \Omega \to [0, \infty)$ and
$t > 0$ such that every $y \in \Omega^N$ whose count multiset contains $G$ has
$\sum_j h(y_j) \ge t$, and the $\mu$-probability of $\{y : \sum_j h(y_j) \ge t\}$ is at most
$\prod_x (e N \mu(x))^{G(x)} / G(x)!$. -/
public theorem exists_halfSpace {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    {N : ℕ} (hN : 0 < N) (G : Ω → ℕ) (hG : coverCost μ N G < 1) :
    ∃ h : Ω → ℝ, (∀ x, 0 ≤ h x) ∧ ∃ t : ℝ, 0 < t ∧
      (∀ y : Fin N → Ω, G ≤ count y → t ≤ ∑ j, h (y j)) ∧
      ∑ y : Fin N → Ω, (∏ j, μ (y j)) * (if t ≤ ∑ j, h (y j) then 1 else 0) ≤
        coverCost μ N G := by
  by_cases hzero : ∃ x₀, 0 < G x₀ ∧ μ x₀ = 0
  · obtain ⟨x₀, hG0, hμx₀⟩ := hzero
    have hh : ∀ x, 0 ≤ (if 0 < G x ∧ μ x = 0 then (1 : ℝ) else 0) := fun x ↦ by
      split_ifs <;> norm_num
    refine ⟨fun x ↦ if 0 < G x ∧ μ x = 0 then 1 else 0, hh, 1, one_pos, fun y hy ↦ ?_, ?_⟩
    · have hpos : 0 < count y x₀ := hG0.trans_le (hy x₀)
      obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
      have hyj : y j = x₀ := (mem_filter.1 hj).2
      calc (1 : ℝ) = if 0 < G (y j) ∧ μ (y j) = 0 then 1 else 0 := by simp [hyj, hG0, hμx₀]
        _ ≤ _ := single_le_sum (f := fun j ↦ if 0 < G (y j) ∧ μ (y j) = 0 then (1 : ℝ) else 0)
          (fun i _ ↦ hh (y i)) (mem_univ j)
    · calc _ = (0 : ℝ) := sum_eq_zero fun y _ ↦ ?_
        _ ≤ coverCost μ N G := prod_nonneg fun x _ ↦ by positivity [hμ0 x]
      split_ifs with hy
      · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (by linarith :
          ∑ j, (if 0 < G (y j) ∧ μ (y j) = 0 then (1 : ℝ) else 0) ≠ 0)
        split_ifs at hj with hc
        · rw [prod_eq_zero (mem_univ j) hc.2, zero_mul]
        · exact absurd rfl hj
      · rw [mul_zero]
  push Not at hzero
  have hμpos : ∀ x, 0 < G x → 0 < μ x := fun x hx ↦ (hμ0 x).lt_of_ne' (hzero x hx)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set t := ∑ x, (G x : ℝ) * tilt μ N G x with ht_def
  have hS : 0 ≤ ∑ x, (G x : ℝ) := sum_nonneg fun x _ ↦ Nat.cast_nonneg _
  have hP : Real.exp (∑ x, (G x : ℝ) - t) ≤ coverCost μ N G := by
    rw [ht_def, ← sum_sub_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun x _ ↦ (Real.exp_pos _).le) fun x _ ↦ ?_
    have := exp_sub_mul_log_le (G x) (m := N * μ x) fun hx ↦ mul_pos hN' (hμpos x hx)
    simpa only [tilt, mul_assoc] using this
  have ht : 0 < t := by
    by_contra ht
    have h1 : 1 ≤ Real.exp (∑ x, (G x : ℝ) - t) := Real.one_le_exp (by linarith)
    linarith
  refine ⟨tilt μ N G, tilt_nonneg hμ0 N G, t, ht, fun y hy ↦ ?_, ?_⟩
  · rw [ht_def, ← sum_count_mul y (tilt μ N G)]
    exact sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast hy x) (tilt_nonneg hμ0 N G x)
  refine (sum_prod_indicator_le μ (tilt μ N G) hμ0 t N).trans (le_trans ?_ hP)
  have hsum : ∑ x, μ x * Real.exp (tilt μ N G x) ≤ 1 + (∑ x, (G x : ℝ)) / N := by
    calc _ ≤ ∑ x, (μ x + G x / N) :=
          sum_le_sum fun x _ ↦ mul_exp_log_le hN (G x) (hμpos x)
      _ = 1 + (∑ x, (G x : ℝ)) / N := by rw [sum_add_distrib, hμ1, sum_div]
  have hnn : 0 ≤ ∑ x, μ x * Real.exp (tilt μ N G x) :=
    sum_nonneg fun x _ ↦ mul_nonneg (hμ0 x) (Real.exp_pos _).le
  calc Real.exp (-t) * (∑ x, μ x * Real.exp (tilt μ N G x)) ^ N
      ≤ Real.exp (-t) * Real.exp ((∑ x, (G x : ℝ)) / N) ^ N := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (hsum.trans ?_) N)
          (Real.exp_pos _).le
        linarith [Real.add_one_le_exp ((∑ x, (G x : ℝ)) / N)]
    _ = Real.exp (∑ x, (G x : ℝ) - t) := by
        rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hN'.ne', ← Real.exp_add]
        ring_nf

end MathlibExt.PositiveEmpiricalProcess
