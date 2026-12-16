/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ChenSteinPoissonApproximationDefs
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Topology.Instances.ENNReal.ENatENNReal

/-!
# Chen–Stein Poisson approximation for block sums

In the dependent Bernoulli setting of Arratia, Goldstein and Gordon
(`ProbabilityTheory.ChenStein.BernoulliSetting`), split the index set into blocks
`I(1), …, I(d)` given by a map `part : I → Fin d`, with block sums `W_j = ∑_{α ∈ I(j)} X_α` and
block means `λ_j = ∑_{α ∈ I(j)} p_α`. When every block has a positive mean, the law of
`(W_1, …, W_d)` and the law of independent Poisson variables of means `λ_1, …, λ_d` are within
total variation `2(1 ∧ 1.4 (min_j λ_j)^{-1/2})(2b₁ + 2b₂ + b₃)` of each other: the
finite-dimensional bound from which the source derives its Theorem 2. The proof works for any
countable index set and allows single means equal to `0` as long as every block has a positive
mean; `tvDist_blockSums_le_of_countable` states that form.

## Main statements

* `tvDist_blockSums_le`: the bound in the dependent Bernoulli setting, for a partition into
  `d ≥ 1` nonempty blocks.
* `tvDist_blockSums_le_of_countable`: the same bound for a countable index set and `d ≥ 1`
  blocks of positive mean, where single means may be `0`.

## Proof

Write `c = 1 ∧ 1.4 (min_j λ_j)^{-1/2}` and `e_k` for the `k`-th unit vector of `ℕ^d`.

1. *One coordinate.* For `r > 0` and `u : ℕ → [0, 1]`, the solution `f` of
   `r f(x + 1) - x f(x) = u(x) - E u(Z)`, with `Z` Poisson of mean `r` and `f(0) = 0`, satisfies
   `|f| ≤ 1 ∧ 1.4 r^{-1/2}`. Indeed `r P(Z = x) f(x + 1)` is the sum of
   `(u(v) - E u(Z)) P(Z = v)` over `v ≤ x`, at most `P(Z ≤ x) P(Z > x)` in absolute value, and
   `P(Z ≤ x) P(Z > x) ≤ (1 ∧ 1.4 r^{-1/2}) r P(Z = x)`: away from the mean by
   `(r - x) P(Z ≤ x) ≤ r P(Z = x)` and `(x + 1 - r) P(Z > x) ≤ r P(Z = x)`, and near it by
   Stirling's bound `x! ≤ e √x (x / e)^x`.
2. *Decomposition.* Integrating out the coordinates one at a time against the Poisson laws
   (`MeasureTheory.lmarginal`) writes `h(w) - E h(Z_1, …, Z_d)`, for `h : ℕ^d → [0, 1]`, as
   `∑_k (λ_k G_k(w + e_k) - w_k G_k(w))`, where `G_k` solves the equation of step 1 in the
   coordinate `k`, the other coordinates being held fixed, so that `|G_k| ≤ c`.
3. *One index.* For `α` in the block `k`, let `V_α` be the vector of the block sums over the
   indices outside `B_α`, a function of `(X_β)_{β ∉ B_α}`. Then
   `E(p_α G_k(W + e_k) - X_α G_k(W))` is the sum of `p_α E(G_k(W + e_k) - G_k(V_α + e_k))`, at
   most `2c p_α ∑_{β ∈ B_α} p_β` in absolute value; of `E((p_α - X_α) G_k(V_α + e_k))`, at most
   `c E|E(X_α - p_α | σ(X_β : β ∉ B_α))|`; and of `E(X_α (G_k(V_α + e_k) - G_k(W)))`, at most
   `2c ∑_{β ∈ B_α \ {α}} E(X_α X_β)`.
4. *Conclusion.* Summing over the indices gives `|P(W ∈ A) - P(Z ∈ A)| ≤ c(2b₁ + 2b₂ + b₃)`
   for every set `A`, and a Hahn decomposition turns this into the bound on
   `MeasureTheory.tvDist`.

## Implementation notes

The source proves this bound in Section 6 with a Stein operator for each coordinate, replacing
the block sums by Poisson variables one coordinate at a time. The proof here follows that plan,
splits each term at `V_α` as in step 3, and proves the bound of step 1 (the bound on `f` in
Lemma 1 of the source, which refers to Barbour and Eagleson (1983) for its proof) by the
elementary argument above. The dependent Bernoulli setting provides no `Countable I` instance:
the proof of `tvDist_blockSums_le` obtains one from the positive means with finite sum, as
`ProbabilityTheory.ChenStein.b₃'_le_b₃` does.

## References

* [R. Arratia, L. Goldstein and L. Gordon, *Two Moments Suffice for Poisson Approximations: The
  Chen-Stein Method* (§2, p. 10; the bound after (2), p. 11; Lemma 1, p. 20;
  §6, pp. 22–24)][arratia1989two]
-/

public section

namespace WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

open MeasureTheory ProbabilityTheory
open ProbabilityTheory.ChenStein
open scoped ENNReal NNReal

section Analytic

open Real Finset
open scoped Nat

/-- The Poisson weights `e^{-r} r^n / n!`. -/
private noncomputable def poissonWeight (r : ℝ) (n : ℕ) : ℝ := exp (-r) * r ^ n / n !

private theorem poissonWeight_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < poissonWeight r n := by
  unfold poissonWeight
  positivity

private theorem succ_mul_poissonWeight_succ (r : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * poissonWeight r (n + 1) = r * poissonWeight r n := by
  unfold poissonWeight
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

private theorem hasSum_poissonWeight {r : ℝ} (hr : 0 ≤ r) : HasSum (poissonWeight r) 1 :=
  hasSum_one_poissonMeasure ⟨r, hr⟩

/-- The lower tail `P(Z ≤ x)`. -/
private noncomputable def lowerTail (r : ℝ) (x : ℕ) : ℝ := ∑ v ∈ range (x + 1), poissonWeight r v

/-- The upper tail `P(Z > x)`. -/
private noncomputable def upperTail (r : ℝ) (x : ℕ) : ℝ := ∑' v, poissonWeight r (v + (x + 1))

private theorem lowerTail_add_upperTail {r : ℝ} (hr : 0 ≤ r) (x : ℕ) :
    lowerTail r x + upperTail r x = 1 := by
  rw [lowerTail, upperTail, (hasSum_poissonWeight hr).summable.sum_add_tsum_nat_add,
    (hasSum_poissonWeight hr).tsum_eq]

private theorem lowerTail_nonneg {r : ℝ} (hr : 0 < r) (x : ℕ) : 0 ≤ lowerTail r x :=
  sum_nonneg fun v _ => (poissonWeight_pos hr v).le

private theorem upperTail_nonneg {r : ℝ} (hr : 0 < r) (x : ℕ) : 0 ≤ upperTail r x :=
  tsum_nonneg fun _ => (poissonWeight_pos hr _).le

private theorem mul_lowerTail_eq (r : ℝ) (x : ℕ) :
    r * lowerTail r x =
      ∑ v ∈ range (x + 1), (v : ℝ) * poissonWeight r v + r * poissonWeight r x := by
  induction x with
  | zero => simp [lowerTail]
  | succ x ih =>
    rw [lowerTail, sum_range_succ, mul_add, ← lowerTail, ih, sum_range_succ _ (x + 1),
      ← succ_mul_poissonWeight_succ]
    push_cast
    ring

private theorem sub_mul_lowerTail_le {r : ℝ} (hr : 0 < r) (x : ℕ) :
    (r - x) * lowerTail r x ≤ r * poissonWeight r x := by
  have h := mul_lowerTail_eq r x
  have hle : ∑ v ∈ range (x + 1), (v : ℝ) * poissonWeight r v ≤ (x : ℝ) * lowerTail r x := by
    rw [lowerTail, mul_sum]
    refine sum_le_sum fun v hv => ?_
    have : (v : ℝ) ≤ x := by
      exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hv)
    exact mul_le_mul_of_nonneg_right this (poissonWeight_pos hr v).le
  nlinarith

private theorem mul_upperTail_le {r : ℝ} (hr : 0 < r) (x : ℕ) :
    ((x : ℝ) + 1 - r) * upperTail r x ≤ r * poissonWeight r x := by
  rcases le_or_gt ((x : ℝ) + 1 - r) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (upperTail_nonneg hr x)).trans (by
      have := poissonWeight_pos hr x; positivity)
  have key : ∀ N : ℕ, ((x : ℝ) + 1 - r) * ∑ v ∈ range N, poissonWeight r (v + (x + 1)) +
      ((N : ℝ) + x + 1) * poissonWeight r (N + (x + 1)) ≤
        ((x : ℝ) + 1) * poissonWeight r (x + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have h1 := succ_mul_poissonWeight_succ r (N + (x + 1))
      have h2 := poissonWeight_pos hr (N + (x + 1))
      have h3 : N + 1 + (x + 1) = N + (x + 1) + 1 := by ring
      rw [h3]
      push_cast at h1 ⊢
      nlinarith
  have hsum : ∑' v, ((x : ℝ) + 1 - r) * poissonWeight r (v + (x + 1)) ≤ r * poissonWeight r x := by
    refine Real.tsum_le_of_sum_range_le (fun v => (mul_pos h (poissonWeight_pos hr _)).le)
      fun N => ?_
    rw [← mul_sum]
    have := key N
    have h4 := succ_mul_poissonWeight_succ r x
    have h5 : 0 ≤ ((N : ℝ) + x + 1) * poissonWeight r (N + (x + 1)) := by
      have := poissonWeight_pos hr (N + (x + 1)); positivity
    linarith
  rwa [tsum_mul_left] at hsum

private theorem lowerTail_mul_upperTail_le {r : ℝ} (hr : 0 < r) (x : ℕ) :
    lowerTail r x * upperTail r x ≤ r * poissonWeight r x := by
  have h1 := sub_mul_lowerTail_le hr x
  have h2 := mul_upperTail_le hr x
  have hs := lowerTail_add_upperTail hr.le x
  have hQ := lowerTail_nonneg hr x
  have hT := upperTail_nonneg hr x
  have e : lowerTail r x * upperTail r x =
      ((r - x) * lowerTail r x) * upperTail r x +
        (((x : ℝ) + 1 - r) * upperTail r x) * lowerTail r x := by
    ring
  rw [e]
  calc ((r - x) * lowerTail r x) * upperTail r x +
        (((x : ℝ) + 1 - r) * upperTail r x) * lowerTail r x
      ≤ (r * poissonWeight r x) * upperTail r x + (r * poissonWeight r x) * lowerTail r x := by
        gcongr
    _ = r * poissonWeight r x := by rw [← mul_add, add_comm, hs, mul_one]

private theorem factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ exp 1 * √n * (n / exp 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq] at h
  have hpos : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by
    positivity
  rw [div_le_iff₀ hpos] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have : (0 : ℝ) < √2 := by positivity
  field_simp

/-- For `r ≥ 1.96` and `x` with `r - x < √r / 1.4` and `x + 1 - r < √r / 1.4`, the Poisson weight
of `x` is at least `1 / (5.6 √r)`. -/
private theorem one_le_mul_poissonWeight {r : ℝ} (hr : 1.96 ≤ r) {x : ℕ}
    (h1 : r - x < √r / 1.4) (h2 : (x : ℝ) + 1 - r < √r / 1.4) :
    1 ≤ 5.6 * √r * poissonWeight r x := by
  set s := √r with hs_def
  clear_value s
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.2 hr0
  have hss : s * s = r := by rw [hs_def]; exact Real.mul_self_sqrt hr0.le
  have hs14 : 1.4 ≤ s := by
    rw [hs_def, show (1.4 : ℝ) = √(1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hx0 : (0 : ℝ) < x := by
    have : s / 1.4 < r := by
      rw [← hss]
      have : s / 1.4 ≤ s := div_le_self hs0.le (by norm_num)
      nlinarith
    linarith
  have hx1 : 1 ≤ x := by exact_mod_cast hx0
  set y : ℝ := x - r with hy_def
  clear_value y
  -- Stirling and the elementary bounds `√x ≤ s (1 + y / (2r))`, `x^x ≤ r^x exp(x y / r)`.
  have hst := factorial_le_stirling hx1
  have hsqrt : √(x : ℝ) ≤ s * exp (y / (2 * r)) := by
    have hxs : √(x : ℝ) * √(x : ℝ) = x := Real.mul_self_sqrt hx0.le
    have hxs0 : 0 ≤ √(x : ℝ) := Real.sqrt_nonneg _
    have h3 : 1 + y / (2 * r) ≤ exp (y / (2 * r)) := by linarith [Real.add_one_le_exp (y / (2 * r))]
    have h4 : √(x : ℝ) ≤ s * (1 + y / (2 * r)) := by
      have e : s * (1 + y / (2 * r)) = (x + r) / (2 * s) := by
        rw [hy_def]; field_simp; nlinarith
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (√(x : ℝ) - s)]
    exact h4.trans (mul_le_mul_of_nonneg_left h3 hs0.le)
  have hpow : (x : ℝ) ^ x ≤ r ^ x * exp (x * (y / r)) := by
    have e : (x : ℝ) = r * (1 + y / r) := by rw [hy_def]; field_simp; ring
    have h0 : 0 ≤ 1 + y / r := by
      have : 1 + y / r = x / r := by rw [hy_def]; field_simp; ring
      rw [this]; positivity
    calc (x : ℝ) ^ x = r ^ x * (1 + y / r) ^ x := by
          conv_lhs => rw [e]
          rw [mul_pow]
      _ ≤ r ^ x * (exp (y / r)) ^ x := by
          gcongr
          linarith [Real.add_one_le_exp (y / r)]
      _ = r ^ x * exp (x * (y / r)) := by rw [← Real.exp_nat_mul]
  -- The exponent is at most `1 + 1 / 1.96`.
  have hquad : y / (2 * r) + x * (y / r) - y ≤ 1 / 1.96 := by
    have e : y / (2 * r) + x * (y / r) - y = (2 * y ^ 2 + y) / (2 * r) := by
      rw [hy_def]; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have hτ : 1 ≤ s / 1.4 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have hy1 : -(s / 1.4) < y := by rw [hy_def]; linarith
    have hy2 : y < s / 1.4 - 1 := by rw [hy_def]; linarith
    have hprod := mul_pos (by linarith : 0 < y + s / 1.4) (by linarith : 0 < s / 1.4 - 1 - y)
    have hexpand : (y + s / 1.4) * (s / 1.4 - 1 - y) = -y ^ 2 - y + s * s / 1.96 - s / 1.4 := by
      ring
    rw [hexpand, hss] at hprod
    norm_num at hprod hy1 ⊢
    linarith
  have hexp : exp (1 + 1 / 1.96) ≤ 5.6 := by
    rw [Real.exp_add]
    have h5 := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 1.96) (by norm_num) (by norm_num)
    have h6 := Real.exp_one_lt_d9
    calc exp 1 * exp (1 / 1.96) ≤ 2.7182818286 * (1 / (1 - 1 / 1.96)) := by
          gcongr
      _ ≤ 5.6 := by norm_num
  -- Assemble.
  have hfac : (x ! : ℝ) ≤ 5.6 * s * (exp (-r) * r ^ x) := by
    refine hst.trans ?_
    have e1 : exp 1 * √(x : ℝ) * ((x : ℝ) / exp 1) ^ x =
        exp 1 * √(x : ℝ) * (x : ℝ) ^ x * exp (-x) := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
      ring
    rw [e1]
    have hxr : exp (-(x : ℝ)) = exp (-r) * exp (-y) := by
      rw [← Real.exp_add]; congr 1; rw [hy_def]; ring
    calc exp 1 * √(x : ℝ) * (x : ℝ) ^ x * exp (-x)
        ≤ exp 1 * (s * exp (y / (2 * r))) * (r ^ x * exp (x * (y / r))) * exp (-x) := by
          gcongr
      _ = s * (exp (-r) * r ^ x) * exp (1 + (y / (2 * r) + x * (y / r) - y)) := by
          rw [hxr, show 1 + (y / (2 * r) + x * (y / r) - y) = 1 + y / (2 * r) + x * (y / r) + -y
            by ring, Real.exp_add, Real.exp_add, Real.exp_add]
          ring
      _ ≤ s * (exp (-r) * r ^ x) * exp (1 + 1 / 1.96) := by
          gcongr
      _ ≤ s * (exp (-r) * r ^ x) * 5.6 := by gcongr
      _ = 5.6 * s * (exp (-r) * r ^ x) := by ring
  have hfac0 : (0 : ℝ) < x ! := by positivity
  have e2 : 5.6 * s * poissonWeight r x = 5.6 * s * (exp (-r) * r ^ x) / (Nat.factorial x : ℝ) := by
    rw [poissonWeight]; ring
  rw [e2, le_div_iff₀ hfac0, one_mul]
  exact hfac

/-- `P(Z ≤ x) P(Z > x) ≤ (1 ∧ 1.4 r^{-1/2}) r P(Z = x)`. -/
private theorem lowerTail_mul_upperTail_le_min {r : ℝ} (hr : 0 < r) (x : ℕ) :
    lowerTail r x * upperTail r x ≤ min 1 (1.4 / √r) * (r * poissonWeight r x) := by
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr
  have hss : √r * √r = r := Real.mul_self_sqrt hr.le
  rcases le_or_gt r 1.96 with hr2 | hr2
  · have hs : √r ≤ 1.4 := by
      rw [show (1.4 : ℝ) = √(1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have : min 1 (1.4 / √r) = 1 := min_eq_left (by rw [le_div_iff₀ hs0]; linarith)
    rw [this, one_mul]
    exact lowerTail_mul_upperTail_le hr x
  have hs : 1.4 ≤ √r := by
    rw [show (1.4 : ℝ) = √(1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hmin : min 1 (1.4 / √r) = 1.4 / √r := min_eq_right (by rw [div_le_iff₀ hs0]; linarith)
  rw [hmin]
  have e : 1.4 / √r * (r * poissonWeight r x) = 1.4 * √r * poissonWeight r x := by
    rw [div_mul_eq_mul_div, div_eq_iff hs0.ne']
    linear_combination (-(1.4 * poissonWeight r x)) * hss
  rw [e]
  have hQ := lowerTail_nonneg hr x
  have hT := upperTail_nonneg hr x
  have hQT := lowerTail_add_upperTail hr.le x
  have hp := poissonWeight_pos hr x
  have h1 := sub_mul_lowerTail_le hr x
  have h2 := mul_upperTail_le hr x
  have h6 : √r * (1.4 * √r * poissonWeight r x) = 1.4 * (r * poissonWeight r x) := by
    linear_combination (1.4 * poissonWeight r x) * hss
  by_cases hA : √r / 1.4 ≤ r - x
  · have hQ' : lowerTail r x ≤ 1.4 * √r * poissonWeight r x := by
      have h4 : √r / 1.4 * lowerTail r x ≤ r * poissonWeight r x :=
        (mul_le_mul_of_nonneg_right hA hQ).trans h1
      have h5 : √r * lowerTail r x = 1.4 * (√r / 1.4 * lowerTail r x) := by ring
      have h3 : √r * lowerTail r x ≤ √r * (1.4 * √r * poissonWeight r x) := by rw [h5, h6]; linarith
      exact le_of_mul_le_mul_left h3 hs0
    nlinarith
  by_cases hB : √r / 1.4 ≤ (x : ℝ) + 1 - r
  · have hT' : upperTail r x ≤ 1.4 * √r * poissonWeight r x := by
      have h4 : √r / 1.4 * upperTail r x ≤ r * poissonWeight r x :=
        (mul_le_mul_of_nonneg_right hB hT).trans h2
      have h5 : √r * upperTail r x = 1.4 * (√r / 1.4 * upperTail r x) := by ring
      have h3 : √r * upperTail r x ≤ √r * (1.4 * √r * poissonWeight r x) := by rw [h5, h6]; linarith
      exact le_of_mul_le_mul_left h3 hs0
    nlinarith
  have hM := one_le_mul_poissonWeight hr2.le (not_le.mp hA) (not_le.mp hB)
  nlinarith [sq_nonneg (lowerTail r x - upperTail r x)]

/-- The Poisson mean `∑ p_n u(n)`. -/
private noncomputable def poissonAverage (r : ℝ) (u : ℕ → ℝ) : ℝ := ∑' n, poissonWeight r n * u n

/-- The partial Stein sums `∑_{v ≤ x} (u(v) - E u(Z)) p_v`. -/
private noncomputable def steinNumerator (r : ℝ) (u : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ v ∈ range (x + 1), (u v - poissonAverage r u) * poissonWeight r v

/-- The solution `f` of the Poisson Stein equation `r f(x + 1) - x f(x) = u(x) - E u(Z)` with
`f(0) = 0`; `steinSolution_eq` checks the equation for `r > 0`. -/
private noncomputable def steinSolution (r : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | x + 1 => steinNumerator r u x / (r * poissonWeight r x)

private theorem steinSolution_eq {r : ℝ} (hr : 0 < r) (u : ℕ → ℝ) (x : ℕ) :
    r * steinSolution r u (x + 1) - x * steinSolution r u x = u x - poissonAverage r u := by
  have hp := poissonWeight_pos hr
  cases x with
  | zero =>
    simp only [steinSolution, steinNumerator, zero_add, range_one, sum_singleton,
      CharP.cast_eq_zero, zero_mul, sub_zero]
    field_simp [(hp 0).ne']
  | succ y =>
    simp only [steinSolution]
    have h := succ_mul_poissonWeight_succ r y
    rw [steinNumerator, sum_range_succ, ← steinNumerator, ← h]
    have := (hp y).ne'
    have := (hp (y + 1)).ne'
    field_simp
    push_cast
    ring

private theorem summable_poissonWeight_mul {r : ℝ} (hr : 0 < r) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1) : Summable fun n => poissonWeight r n * u n :=
  (hasSum_poissonWeight hr.le).summable.of_nonneg_of_le
    (fun n => mul_nonneg (poissonWeight_pos hr n).le (hu n).1)
    fun n => mul_le_of_le_one_right (poissonWeight_pos hr n).le (hu n).2

private theorem abs_steinNumerator_le {r : ℝ} (hr : 0 < r) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) :
    |steinNumerator r u x| ≤ lowerTail r x * upperTail r x := by
  have hs := summable_poissonWeight_mul hr hu
  have hm := (hs.sum_add_tsum_nat_add (x + 1)).symm
  set a := ∑ v ∈ range (x + 1), poissonWeight r v * u v with ha_def
  set b := ∑' v, poissonWeight r (v + (x + 1)) * u (v + (x + 1)) with hb_def
  have ha0 : 0 ≤ a := sum_nonneg fun v _ => mul_nonneg (poissonWeight_pos hr v).le (hu v).1
  have haQ : a ≤ lowerTail r x :=
    sum_le_sum fun v _ => mul_le_of_le_one_right (poissonWeight_pos hr v).le (hu v).2
  have hb0 : 0 ≤ b := tsum_nonneg fun v => mul_nonneg (poissonWeight_pos hr _).le (hu _).1
  have hbT : b ≤ upperTail r x := by
    refine Summable.tsum_le_tsum
      (fun v => mul_le_of_le_one_right (poissonWeight_pos hr _).le (hu _).2)
      ((summable_nat_add_iff (x + 1)).2 hs)
      ((summable_nat_add_iff (x + 1)).2 (hasSum_poissonWeight hr.le).summable)
  have hQT := lowerTail_add_upperTail hr.le x
  have hN : steinNumerator r u x = a * upperTail r x - b * lowerTail r x := by
    have e : steinNumerator r u x = a - poissonAverage r u * lowerTail r x := by
      rw [steinNumerator, lowerTail, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      ring
    rw [e, poissonAverage, ← ha_def, ← hb_def] at *
    rw [e, hm]
    have : upperTail r x = 1 - lowerTail r x := by linarith
    rw [this]
    ring
  rw [hN, abs_le]
  have hQ := lowerTail_nonneg hr x
  have hT := upperTail_nonneg hr x
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right haQ hT, mul_le_mul_of_nonneg_right hbT hQ,
    mul_nonneg ha0 hT, mul_nonneg hb0 hQ]

/-- For `r > 0` and `u : ℕ → [0, 1]`, the Stein solution is bounded by `1 ∧ 1.4 r^{-1/2}`. -/
private theorem abs_steinSolution_le {r : ℝ} (hr : 0 < r) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) :
    |steinSolution r u x| ≤ min 1 (1.4 / √r) := by
  cases x with
  | zero =>
    simp only [steinSolution, abs_zero]
    exact le_min zero_le_one (by positivity)
  | succ x =>
    simp only [steinSolution]
    have hpos := mul_pos hr (poissonWeight_pos hr x)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact (abs_steinNumerator_le hr hu x).trans (lowerTail_mul_upperTail_le_min hr x)

private theorem toReal_lintegral_poissonMeasure (r : ℝ≥0) {g : ℕ → ℝ≥0∞} (hg : ∀ n, g n ≤ 1) :
    (∫⁻ n, g n ∂poissonMeasure r).toReal = poissonAverage r fun n => (g n).toReal := by
  have hfin : ∀ n, g n * poissonMeasure r {n} ≠ ⊤ := fun n =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hg n)) (measure_ne_top _ _)
  rw [lintegral_countable', ENNReal.tsum_toReal_eq hfin, poissonAverage]
  refine tsum_congr fun n => ?_
  rw [ENNReal.toReal_mul, poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity),
    poissonWeight, mul_comm]

/-- **One coordinate of the Stein decomposition.** For `r > 0`, a coordinate `k` and `g ≤ 1` on
`ℕ^ι`, some `G` with `|G| ≤ 1 ∧ 1.4 r^{-1/2}` satisfies
`g(w) - ∫ g(w with w_k = n) dPo(r)(n) = r G(w + e_k) - w_k G(w)` for every `w`, both sides taken
in `ℝ` through `ENNReal.toReal`. -/
private theorem exists_stein_coordinate {ι : Type*} [DecidableEq ι] {r : ℝ≥0} (hr : 0 < r) (k : ι)
    {g : (ι → ℕ) → ℝ≥0∞} (hg : ∀ w, g w ≤ 1) :
    ∃ G : (ι → ℕ) → ℝ, (∀ w, |G w| ≤ min 1 (1.4 / √r)) ∧ ∀ w,
      (g w).toReal - (∫⁻ n, g (Function.update w k n) ∂poissonMeasure r).toReal =
        r * G (Function.update w k (w k + 1)) - (w k : ℝ) * G w := by
  have hr' : (0 : ℝ) < r := hr
  have hu : ∀ w n, (g (Function.update w k n)).toReal ∈ Set.Icc (0 : ℝ) 1 := fun w n =>
    ⟨ENNReal.toReal_nonneg, by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hg (Function.update w k n))⟩
  refine ⟨fun w => steinSolution r (fun n => (g (Function.update w k n)).toReal) (w k),
    fun w => abs_steinSolution_le hr' (hu w) _, fun w => ?_⟩
  simp only [Function.update_idem, Function.update_self]
  rw [steinSolution_eq hr', Function.update_eq_self,
    toReal_lintegral_poissonMeasure r fun n => hg (Function.update w k n)]

private theorem lmarginal_le_one {ι : Type*} [DecidableEq ι] (r : ι → ℝ≥0) (s : Finset ι)
    {g : (ι → ℕ) → ℝ≥0∞} (hg : ∀ w, g w ≤ 1) (w : ι → ℕ) :
    (∫⋯∫⁻_s, g ∂fun j => poissonMeasure (r j)) w ≤ 1 := by
  calc (∫⋯∫⁻_s, g ∂fun j => poissonMeasure (r j)) w
      ≤ (∫⋯∫⁻_s, (fun _ => (1 : ℝ≥0∞)) ∂fun j => poissonMeasure (r j)) w :=
        lmarginal_mono (fun w => hg w) w
    _ = 1 := by simp [lmarginal]

/-- **Stein decomposition.** For `r_j > 0` and `c ≥ 0` with `1 ∧ 1.4 r_j^{-1/2} ≤ c` for every
`j`, a function `g ≤ 1` on `ℕ^ι` minus its partial Poisson means over the coordinates in `s` is
`∑_{k ∈ s} (r_k G_k(w + e_k) - w_k G_k(w))` with `|G_k| ≤ c`. -/
private theorem exists_stein_decomposition {ι : Type*} [DecidableEq ι] [Finite ι]
    (r : ι → ℝ≥0) (hr : ∀ j, 0 < r j) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ j, min 1 (1.4 / √(r j)) ≤ c) {g : (ι → ℕ) → ℝ≥0∞} (hg : ∀ w, g w ≤ 1)
    (s : Finset ι) :
    ∃ G : ι → (ι → ℕ) → ℝ, (∀ k w, |G k w| ≤ c) ∧ ∀ w,
      (g w).toReal - ((∫⋯∫⁻_s, g ∂fun j => poissonMeasure (r j)) w).toReal =
        ∑ k ∈ s, ((r k : ℝ) * G k (Function.update w k (w k + 1)) - (w k : ℝ) * G k w) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, fun _ _ => by simpa using hc0, fun w => by simp⟩
  | insert k s hk ih =>
    obtain ⟨G, hG, hrep⟩ := ih
    obtain ⟨Gk, hGk, hstep⟩ := exists_stein_coordinate (hr k) k (lmarginal_le_one r s hg)
    refine ⟨Function.update G k Gk, fun j w => ?_, fun w => ?_⟩
    · rcases eq_or_ne j k with rfl | hj
      · simpa using (hGk w).trans (hc j)
      · simpa [hj] using hG j w
    · rw [lmarginal_insert _ (measurable_of_countable g) hk, sum_insert hk,
        Function.update_self]
      have e : ∑ j ∈ s, ((r j : ℝ) * Function.update G k Gk j (Function.update w j (w j + 1)) -
          (w j : ℝ) * Function.update G k Gk j w) =
          ∑ j ∈ s, ((r j : ℝ) * G j (Function.update w j (w j + 1)) - (w j : ℝ) * G j w) :=
        sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hk)]
      rw [e, ← hrep w, ← hstep w]
      ring

end Analytic

section BlockSums

private theorem toENNReal_tsum_natCast {α : Type*} (f : α → ℕ) :
    ((∑' a, (f a : ℕ∞) : ℕ∞) : ℝ≥0∞) = ∑' a, (f a : ℝ≥0∞) := by
  have := (CompleteLattice.summable (f := fun a => (f a : ℕ∞))).map_tsum
    ENat.toENNRealRingHom ENat.continuous_toENNReal
  simpa using this

private theorem tsum_natCast_ne_top {α : Type*} {f : α → ℕ} (hf : ∑' a, (f a : ℝ≥0∞) ≠ ⊤) :
    ∑' a, (f a : ℕ∞) ≠ ⊤ := by
  intro h
  have h' := toENNReal_tsum_natCast f
  rw [h] at h'
  exact hf (by simpa using h'.symm)

/-- On a family with finite sum, `toNat` of the `ℕ∞`-sum is the real sum. -/
private theorem toNat_tsum_eq {α : Type*} {f : α → ℕ} (hf : ∑' a, (f a : ℝ≥0∞) ≠ ⊤) :
    (((∑' a, (f a : ℕ∞)).toNat : ℕ) : ℝ) = ∑' a, (f a : ℝ) := by
  have h := toENNReal_tsum_natCast f
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (tsum_natCast_ne_top hf)
  rw [← hm, ENat.toENNReal_coe] at h
  rw [← hm, ENat.toNat_natCast]
  have := ENNReal.tsum_toReal_eq (f := fun a => (f a : ℝ≥0∞)) fun _ => ENNReal.natCast_ne_top _
  simp only [ENNReal.toReal_natCast] at this
  rw [← this, ← h, ENNReal.toReal_natCast]

private theorem tsum_subtype_eq_ite {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℕ∞) :
    ∑' a : {a // p a}, f a = ∑' a, if p a then f a else 0 := by
  have := tsum_subtype {a | p a} f
  simp only [Set.indicator_apply] at this
  exact this

private theorem toNat_one_add_sub_one (n : ℕ∞) : (1 + n).toNat - 1 = n.toNat := by
  induction n using ENat.recTopCoe with
  | top => simp
  | coe m =>
    rw [← Nat.cast_one, ← Nat.cast_add, ENat.toNat_natCast, ENat.toNat_natCast]
    omega

/-- The block-sum vector `(W_1, …, W_d)`. -/
private noncomputable def blockSums {Ω I : Type*} {d : ℕ} (X : I → Ω → ℕ) (part : I → Fin d)
    (ω : Ω) : Fin d → ℕ :=
  fun j => (∑' a : {a // part a = j}, (X a ω : ℕ∞)).toNat

/-- The block sums over the indices outside `B_a`. -/
private noncomputable def farBlockSums {Ω I : Type*} {d : ℕ} (X : I → Ω → ℕ) (B : I → Set I)
    (part : I → Fin d) (a : I) (ω : Ω) : Fin d → ℕ :=
  fun j => (∑' b : {b // part b = j ∧ b ∉ B a}, (X b ω : ℕ∞)).toNat

private theorem blockSums_eq_farBlockSums {Ω I : Type*} {d : ℕ} {X : I → Ω → ℕ} {B : I → Set I}
    (part : I → Fin d) {a : I} {ω : Ω} (h : ∀ b ∈ B a, X b ω = 0) :
    blockSums X part ω = farBlockSums X B part a ω := by
  classical
  funext j
  simp only [blockSums, farBlockSums]
  congr 1
  have e1 := tsum_subtype_eq_ite (fun b => part b = j) fun b => (X b ω : ℕ∞)
  have e2 := tsum_subtype_eq_ite (fun b => part b = j ∧ b ∉ B a) fun b => (X b ω : ℕ∞)
  rw [e1, e2]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ B a
  · simp [h b hb]
  · simp [hb]

private theorem update_blockSums_eq_farBlockSums {Ω I : Type*} {d : ℕ} {X : I → Ω → ℕ}
    {B : I → Set I} (hmem : ∀ a, a ∈ B a) (part : I → Fin d) {a : I} {ω : Ω} (ha : X a ω = 1)
    (h : ∀ b ∈ B a, b ≠ a → X b ω = 0) :
    Function.update (blockSums X part ω) (part a) (blockSums X part ω (part a) - 1) =
      farBlockSums X B part a ω := by
  classical
  funext j
  rcases eq_or_ne j (part a) with rfl | hj
  · simp only [Function.update_self, blockSums, farBlockSums]
    have e : ∑' b : {b // part b = part a}, (X b ω : ℕ∞) =
        1 + ∑' b : {b // part b = part a ∧ b ∉ B a}, (X b ω : ℕ∞) := by
      have e1 := tsum_subtype_eq_ite (fun b => part b = part a) fun b => (X b ω : ℕ∞)
      have e2 := tsum_subtype_eq_ite (fun b => part b = part a ∧ b ∉ B a) fun b => (X b ω : ℕ∞)
      rw [e1, e2, ← tsum_ite_eq a (fun _ => (1 : ℕ∞)), ← tsum_add]
      refine tsum_congr fun b => ?_
      rcases eq_or_ne b a with rfl | hba
      · simp [ha, hmem b]
      by_cases hb : b ∈ B a
      · simp [hba, hb, h b hb hba]
      · simp [hba, hb]
    rw [e, toNat_one_add_sub_one]
  · rw [Function.update_of_ne hj]
    simp only [blockSums, farBlockSums]
    congr 1
    have e1 := tsum_subtype_eq_ite (fun b => part b = j) fun b => (X b ω : ℕ∞)
    have e2 := tsum_subtype_eq_ite (fun b => part b = j ∧ b ∉ B a) fun b => (X b ω : ℕ∞)
    rw [e1, e2]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ B a
    · by_cases hbj : part b = j
      · have hba : b ≠ a := fun e => hj (e ▸ hbj.symm)
        simp [h b hb hba]
      · simp [hbj]
    · simp [hb]

private theorem one_le_blockSums {Ω I : Type*} {d : ℕ} {X : I → Ω → ℕ} (part : I → Fin d) {a : I}
    {ω : Ω} (ha : X a ω = 1) (hfin : ∑' b : {b // part b = part a}, (X b ω : ℝ≥0∞) ≠ ⊤) :
    1 ≤ blockSums X part ω (part a) := by
  have hle : (X a ω : ℕ∞) ≤ ∑' b : {b // part b = part a}, (X b ω : ℕ∞) :=
    (CompleteLattice.summable (f := fun b : {b // part b = part a} => (X b ω : ℕ∞))).le_tsum
      ⟨a, rfl⟩ fun _ _ => zero_le
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (tsum_natCast_ne_top hfin)
  simp only [blockSums]
  rw [← hm] at hle ⊢
  rw [ha, Nat.cast_one, Nat.one_le_cast] at hle
  rwa [ENat.toNat_natCast]

private theorem measurable_toNat_tsum {Ω I : Type*} {m : MeasurableSpace Ω} [Countable I]
    {X : I → Ω → ℕ} (p : I → Prop) (hmeas : ∀ b, p b → Measurable (X b)) :
    Measurable fun ω => (∑' b : {b // p b}, (X b ω : ℕ∞)).toNat := by
  let : PolishSpace ℕ∞ := ENat.isClosedEmbedding_toENNReal.polishSpace
  let : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩
  refine (measurable_of_countable ENat.toNat).comp (Measurable.tsum fun b => ?_)
  exact (measurable_of_countable (fun n : ℕ => (n : ℕ∞))).comp (hmeas b b.2)

private theorem measurable_blockSums {Ω I : Type*} {m : MeasurableSpace Ω} [Countable I] {d : ℕ}
    {X : I → Ω → ℕ} (hmeas : ∀ b, Measurable (X b)) (part : I → Fin d) :
    Measurable (blockSums X part) :=
  Measurable.of_eval fun j => measurable_toNat_tsum (fun b => part b = j) fun b _ => hmeas b

private theorem measurable_farBlockSums {Ω I : Type*} [Countable I] {d : ℕ}
    (X : I → Ω → ℕ) (B : I → Set I) (part : I → Fin d) (a : I) :
    Measurable[outsideSigma X B a] (farBlockSums X B part a) := by
  let : MeasurableSpace Ω := outsideSigma X B a
  refine Measurable.of_eval fun j =>
    measurable_toNat_tsum (fun b => part b = j ∧ b ∉ B a) fun b hb => ?_
  exact .of_comap_le <| le_iSup_of_le b (le_iSup_of_le hb.2 le_rfl)

end BlockSums

section Estimates

private theorem pr_le_one {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : I → Ω → ℕ} (hle : ∀ a ω, X a ω ≤ 1) (a : I) : pr P X a ≤ 1 :=
  calc pr P X a = ∫⁻ ω, (X a ω : ℝ≥0∞) ∂P := rfl
    _ ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω => by exact_mod_cast hle a ω
    _ = 1 := by simp

private theorem pr_ne_top {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : I → Ω → ℕ} (hle : ∀ a ω, X a ω ≤ 1) (a : I) : pr P X a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pr_le_one hle a)

private theorem measurable_natCast_ennreal {Ω I : Type*} [MeasurableSpace Ω] {X : I → Ω → ℕ}
    (hmeas : ∀ a, Measurable (X a)) (a : I) : Measurable fun ω => (X a ω : ℝ≥0∞) :=
  (measurable_of_countable _).comp (hmeas a)

private theorem measurable_natCast_real {Ω I : Type*} [MeasurableSpace Ω] {X : I → Ω → ℕ}
    (hmeas : ∀ a, Measurable (X a)) (a : I) : Measurable fun ω => (X a ω : ℝ) :=
  (measurable_of_countable _).comp (hmeas a)

/-- Almost surely only finitely many `X_α` are nonzero. -/
private theorem ae_tsum_ne_top {Ω I : Type*} [MeasurableSpace Ω] [Countable I] {P : Measure Ω}
    {X : I → Ω → ℕ} (hmeas : ∀ a, Measurable (X a)) (hsum : ∑' a, pr P X a ≠ ⊤) :
    ∀ᵐ ω ∂P, ∑' a, (X a ω : ℝ≥0∞) ≠ ⊤ := by
  have hm : Measurable fun ω => ∑' a, (X a ω : ℝ≥0∞) :=
    Measurable.tsum fun a => measurable_natCast_ennreal hmeas a
  refine (ae_lt_top hm ?_).mono fun ω h => h.ne
  rw [lintegral_tsum fun a => (measurable_natCast_ennreal hmeas a).aemeasurable]
  exact hsum

private theorem tsum_subtype_ne_top {I : Type*} {f : I → ℝ≥0∞} (p : I → Prop)
    (hf : ∑' a, f a ≠ ⊤) : ∑' a : {a // p a}, f a ≠ ⊤ :=
  ne_top_of_le_ne_top hf (tsum_comp_le_tsum_of_injective Subtype.val_injective f)

private theorem eq_zero_or_one {Ω I : Type*} {X : I → Ω → ℕ} (hle : ∀ a ω, X a ω ≤ 1) (a : I)
    (ω : Ω) : X a ω = 0 ∨ X a ω = 1 :=
  Nat.le_one_iff_eq_zero_or_eq_one.mp (hle a ω)

private theorem eNorm_sub_le_two_mul {α : Type*} {G : α → ℝ} {c : ℝ} (hG : ∀ w, |G w| ≤ c)
    (x y : α) : ‖G x - G y‖ₑ ≤ ENNReal.ofReal (2 * c) := by
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have := abs_sub (G x) (G y)
  linarith [hG x, hG y]

private theorem integrable_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => by
    simpa [Real.norm_eq_abs] using h ω)

/-- The bound `c (2 p_a ∑_{β ∈ B_a} p_β + 2 ∑_{β ∈ B_a, β ≠ a} E X_a X_β
+ E |E(X_a - p_a | σ(X_β : β ∉ B_a))|)` for one index. -/
private noncomputable def indexBound {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : I → Ω → ℕ) (B : I → Set I) (c : ℝ) (a : I) : ℝ≥0∞ :=
  ENNReal.ofReal c * (2 * (pr P X a * ∑' b : B a, pr P X b) +
    2 * ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P +
    ∫⁻ ω, ‖P[fun ω => (X a ω : ℝ) - (pr P X a).toReal | outsideSigma X B a] ω‖ₑ ∂P)

/-- **The estimate for one index.** For `a` in block `k = part a` and `|G| ≤ c`,
`|E(p_a G(W + e_k) - X_a G(W))| ≤ c (2 p_a ∑_{β ∈ B_a} p_β + 2 ∑_{β ∈ B_a, β ≠ a} E X_a X_β
+ E |E(X_a - p_a | σ(X_β : β ∉ B_a))|)`. -/
private theorem eNorm_integral_index_le {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → ℕ} {B : I → Set I}
    (hmeas : ∀ a, Measurable (X a)) (hle : ∀ a ω, X a ω ≤ 1) (hsum : ∑' a, pr P X a ≠ ⊤)
    (hmem : ∀ a, a ∈ B a) {d : ℕ} (part : I → Fin d) {c : ℝ} (hc : 0 ≤ c)
    {G : (Fin d → ℕ) → ℝ} (hG : ∀ w, |G w| ≤ c) (a : I) :
    ‖∫ ω, ((pr P X a).toReal * G (Function.update (blockSums X part ω) (part a)
        (blockSums X part ω (part a) + 1)) - (X a ω : ℝ) * G (blockSums X part ω)) ∂P‖ₑ ≤
      ENNReal.ofReal c * (2 * (pr P X a * ∑' b : B a, pr P X b) +
        2 * ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P +
        ∫⁻ ω, ‖P[fun ω => (X a ω : ℝ) - (pr P X a).toReal | outsideSigma X B a] ω‖ₑ ∂P) := by
  classical
  set k := part a
  set p := (pr P X a).toReal with hp_def
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    simpa [hp_def] using ENNReal.toReal_mono ENNReal.one_ne_top (pr_le_one hle a)
  set W := blockSums X part
  set V := farBlockSums X B part a
  set U : Ω → Fin d → ℕ := fun ω => Function.update (W ω) k (W ω k - 1) with hU_def
  set g : Ω → ℝ := fun ω => (X a ω : ℝ) - p with hg_def
  set Y : Ω → ℝ := fun ω => G (Function.update (V ω) k (V ω k + 1)) with hY_def
  -- Measurability.
  have hWm : Measurable W := measurable_blockSums hmeas part
  have hm_le : outsideSigma X B a ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun b _ => (hmeas b).comap_le
  have hVm' : Measurable[outsideSigma X B a] V := measurable_farBlockSums X B part a
  have hVm : Measurable V := hVm'.mono hm_le le_rfl
  have hXm := measurable_natCast_real hmeas a
  have hUm : Measurable U :=
    (measurable_of_countable fun w : Fin d → ℕ => Function.update w k (w k - 1)).comp hWm
  have hGe : Measurable fun w : Fin d → ℕ => G (Function.update w k (w k + 1)) :=
    measurable_of_countable _
  have hYm' : Measurable[outsideSigma X B a] Y := hGe.comp hVm'
  have hYm : Measurable Y := hGe.comp hVm
  have hgm : Measurable g := hXm.sub measurable_const
  -- The three terms.
  set f₁ : Ω → ℝ := fun ω => p * (G (Function.update (W ω) k (W ω k + 1)) - Y ω) with hf₁
  set f₂ : Ω → ℝ := fun ω => -(Y ω * g ω) with hf₂
  set f₃ : Ω → ℝ := fun ω => (X a ω : ℝ) * (Y ω - G (Function.update (U ω) k (U ω k + 1)))
    with hf₃
  have hXle : ∀ ω, |(X a ω : ℝ)| ≤ 1 := fun ω => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hle a ω
  have hgle : ∀ ω, |g ω| ≤ 1 := fun ω => by
    have h1 := (abs_le.mp (hXle ω)).2
    have h0 : (0 : ℝ) ≤ X a ω := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> simp only [hg_def] <;> linarith
  have hi₁ : Integrable f₁ P := integrable_of_bound
    (measurable_const.mul ((hGe.comp hWm).sub hYm)) (p * (2 * c)) fun ω => by
      rw [hf₁, abs_mul, abs_of_nonneg hp0]
      gcongr
      have := abs_sub (G (Function.update (W ω) k (W ω k + 1))) (Y ω)
      linarith [hG (Function.update (W ω) k (W ω k + 1)), hG (Function.update (V ω) k (V ω k + 1))]
  have hYg : ∀ ω, |Y ω * g ω| ≤ c := fun ω => by
    rw [abs_mul]
    calc |Y ω| * |g ω| ≤ c * 1 := mul_le_mul (hG _) (hgle ω) (abs_nonneg _) hc
      _ = c := mul_one c
  have hi₂ : Integrable f₂ P :=
    integrable_of_bound (hYm.mul hgm).neg c fun ω => by rw [hf₂, abs_neg]; exact hYg ω
  have hi₃ : Integrable f₃ P := integrable_of_bound
    (hXm.mul (hYm.sub (hGe.comp hUm))) (1 * (2 * c)) fun ω => by
      rw [hf₃, abs_mul]
      refine mul_le_mul (hXle ω) ?_ (abs_nonneg _) zero_le_one
      have := abs_sub (Y ω) (G (Function.update (U ω) k (U ω k + 1)))
      linarith [hG (Function.update (U ω) k (U ω k + 1)), hG (Function.update (V ω) k (V ω k + 1))]
  -- Almost surely the integrand is the sum of the three terms.
  have hae : (fun ω => p * G (Function.update (W ω) k (W ω k + 1)) - (X a ω : ℝ) * G (W ω))
      =ᵐ[P] fun ω => f₁ ω + f₂ ω + f₃ ω := by
    filter_upwards [ae_tsum_ne_top hmeas hsum] with ω hω
    have hfin : ∑' b : {b // part b = k}, (X b ω : ℝ≥0∞) ≠ ⊤ := tsum_subtype_ne_top _ hω
    have key : (X a ω : ℝ) * G (W ω) =
        (X a ω : ℝ) * G (Function.update (U ω) k (U ω k + 1)) := by
      rcases eq_zero_or_one hle a ω with h0 | h1
      · simp [h0]
      · have h1le : 1 ≤ W ω k := one_le_blockSums part h1 hfin
        congr 2
        simp only [hU_def, Function.update_self, Function.update_idem]
        rw [Nat.sub_add_cancel h1le, Function.update_eq_self]
    simp only [hf₁, hf₂, hf₃, hg_def]
    rw [key]
    ring
  have hsplit : ∫ ω, (p * G (Function.update (W ω) k (W ω k + 1)) - (X a ω : ℝ) * G (W ω)) ∂P =
      ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P + ∫ ω, f₃ ω ∂P := by
    rw [integral_congr_ae hae, integral_add (f := fun ω => f₁ ω + f₂ ω) (hi₁.add hi₂) hi₃,
      integral_add hi₁ hi₂]
  -- First term.
  have hT₁ : ‖∫ ω, f₁ ω ∂P‖ₑ ≤
      pr P X a * (ENNReal.ofReal (2 * c) * ∑' b : B a, pr P X b) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ ω, ‖f₁ ω‖ₑ ∂P
        ≤ ∫⁻ ω, pr P X a * (ENNReal.ofReal (2 * c) * ∑' b : B a, (X b ω : ℝ≥0∞)) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [hf₁, eNorm_mul, Real.eNorm_eq_ofReal hp0, hp_def,
            ENNReal.ofReal_toReal (pr_ne_top hle a)]
          gcongr
          by_cases h : ∀ b ∈ B a, X b ω = 0
          · have hWV : W ω = V ω := blockSums_eq_farBlockSums part h
            simp only [hY_def]
            rw [hWV, sub_self, eNorm_zero]
            exact zero_le
          · push Not at h
            obtain ⟨b, hb, hXb⟩ := h
            have h1 : (1 : ℝ≥0∞) ≤ ∑' b : B a, (X b ω : ℝ≥0∞) := by
              refine le_trans ?_ (le_tsum (fun b : B a => (X b ω : ℝ≥0∞)) ⟨b, hb⟩)
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hXb
            calc _ ≤ ENNReal.ofReal (2 * c) := eNorm_sub_le_two_mul hG _ _
              _ = ENNReal.ofReal (2 * c) * 1 := (mul_one _).symm
              _ ≤ _ := by gcongr
      _ = pr P X a * (ENNReal.ofReal (2 * c) * ∑' b : B a, pr P X b) := by
          have hm : Measurable fun ω => ∑' b : B a, (X b ω : ℝ≥0∞) :=
            Measurable.tsum fun b : B a => measurable_natCast_ennreal hmeas (b : I)
          rw [lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm,
            lintegral_tsum fun b : B a =>
              (measurable_natCast_ennreal hmeas (b : I)).aemeasurable]
          rfl
  -- Second term: the conditional mean.
  have hT₂ : ‖∫ ω, f₂ ω ∂P‖ₑ ≤
      ENNReal.ofReal c * ∫⁻ ω, ‖P[g | outsideSigma X B a] ω‖ₑ ∂P := by
    have hYsm : StronglyMeasurable[outsideSigma X B a] Y := hYm'.stronglyMeasurable
    have hgi : Integrable g P := integrable_of_bound hgm 1 hgle
    have hYgi : Integrable (Y * g) P := integrable_of_bound (hYm.mul hgm) c hYg
    have h1 : ∫ ω, (Y * g) ω ∂P = ∫ ω, (Y * P[g | outsideSigma X B a]) ω ∂P := by
      rw [← integral_condExp hm_le]
      exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hYsm hYgi hgi)
    have h2 : ∫ ω, f₂ ω ∂P = -∫ ω, (Y * g) ω ∂P := by
      rw [← integral_neg]
      rfl
    rw [h2, eNorm_neg, h1]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [Pi.mul_apply, eNorm_mul]
    gcongr
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hG _)
  -- Third term.
  have hT₃ : ‖∫ ω, f₃ ω ∂P‖ₑ ≤ ENNReal.ofReal (2 * c) *
      ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hprod : ∀ b, Measurable fun ω => (X a ω * X b ω : ℝ≥0∞) := fun b =>
      (measurable_natCast_ennreal hmeas a).mul (measurable_natCast_ennreal hmeas b)
    calc ∫⁻ ω, ‖f₃ ω‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (2 * c) *
            ∑' b : (B a \ {a} : Set I), (X a ω * X b ω : ℝ≥0∞) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [hf₃, eNorm_mul]
          rcases eq_zero_or_one hle a ω with h0 | h1
          · simp [h0]
          · rw [show ‖(X a ω : ℝ)‖ₑ = 1 by simp [h1], one_mul]
            by_cases h : ∀ b ∈ B a, b ≠ a → X b ω = 0
            · have hUV : U ω = V ω := update_blockSums_eq_farBlockSums hmem part h1 h
              simp only [hY_def]
              rw [hUV, sub_self, eNorm_zero]
              exact zero_le
            · push Not at h
              obtain ⟨b, hb, hba, hXb⟩ := h
              have hXb1 : X b ω = 1 := (eq_zero_or_one hle b ω).resolve_left hXb
              have h1' : (1 : ℝ≥0∞) ≤
                  ∑' b : (B a \ {a} : Set I), (X a ω * X b ω : ℝ≥0∞) := by
                refine le_trans ?_ (le_tsum (fun b : (B a \ {a} : Set I) =>
                  (X a ω * X b ω : ℝ≥0∞)) ⟨b, hb, hba⟩)
                simp [h1, hXb1]
              calc _ ≤ ENNReal.ofReal (2 * c) := eNorm_sub_le_two_mul hG _ _
                _ = ENNReal.ofReal (2 * c) * 1 := (mul_one _).symm
                _ ≤ _ := by gcongr
      _ = _ := by
          rw [lintegral_const_mul _ (Measurable.tsum fun b : (B a \ {a} : Set I) => hprod b),
            lintegral_tsum fun b : (B a \ {a} : Set I) => (hprod b).aemeasurable]
  -- Assemble.
  rw [hsplit]
  have h2c : ENNReal.ofReal (2 * c) = 2 * ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  calc ‖∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P + ∫ ω, f₃ ω ∂P‖ₑ
      ≤ ‖∫ ω, f₁ ω ∂P‖ₑ + ‖∫ ω, f₂ ω ∂P‖ₑ + ‖∫ ω, f₃ ω ∂P‖ₑ :=
        (eNorm_add_le _ _).trans (by gcongr; exact eNorm_add_le _ _)
    _ ≤ pr P X a * (ENNReal.ofReal (2 * c) * ∑' b : B a, pr P X b) +
          ENNReal.ofReal c * ∫⁻ ω, ‖P[g | outsideSigma X B a] ω‖ₑ ∂P +
          ENNReal.ofReal (2 * c) *
            ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P := by
        gcongr
    _ = _ := by
        rw [h2c]
        ring

private theorem lintegral_blockSums_le {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {P : Measure Ω} {X : I → Ω → ℕ} (hmeas : ∀ a, Measurable (X a)) {d : ℕ}
    (part : I → Fin d) (k : Fin d) :
    ∫⁻ ω, (blockSums X part ω k : ℝ≥0∞) ∂P ≤ ∑' a : {a // part a = k}, pr P X a := by
  calc ∫⁻ ω, (blockSums X part ω k : ℝ≥0∞) ∂P
      ≤ ∫⁻ ω, ∑' a : {a // part a = k}, (X a ω : ℝ≥0∞) ∂P := by
        refine lintegral_mono fun ω => ?_
        simp only [blockSums]
        rw [← toENNReal_tsum_natCast]
        generalize ∑' a : {a // part a = k}, (X a ω : ℕ∞) = n
        induction n using ENat.recTopCoe <;> simp
    _ = ∑' a : {a // part a = k}, pr P X a :=
        lintegral_tsum fun a => (measurable_natCast_ennreal hmeas (a : I)).aemeasurable

private theorem integrable_blockSums {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {P : Measure Ω} {X : I → Ω → ℕ} (hmeas : ∀ a, Measurable (X a)) (hsum : ∑' a, pr P X a ≠ ⊤)
    {d : ℕ} (part : I → Fin d) (k : Fin d) :
    Integrable (fun ω => (blockSums X part ω k : ℝ)) P := by
  refine ⟨((measurable_of_countable fun w : Fin d → ℕ => (w k : ℝ)).comp
    (measurable_blockSums hmeas part)).aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, Real.eNorm_natCast]
  exact (lintegral_blockSums_le hmeas part k).trans_lt
    (lt_top_iff_ne_top.2 (tsum_subtype_ne_top _ hsum))

/-- **The estimate for one block.** For the block `k` and `|G| ≤ c`, the norm of
`E(λ_k G(W + e_k) - W_k G(W))` is at most the sum, over the indices `a` of the block, of the
bounds `indexBound P X B c a` of `eNorm_integral_index_le`. -/
private theorem eNorm_integral_block_le {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → ℕ} {B : I → Set I}
    (hmeas : ∀ a, Measurable (X a)) (hle : ∀ a ω, X a ω ≤ 1) (hsum : ∑' a, pr P X a ≠ ⊤)
    (hmem : ∀ a, a ∈ B a) {d : ℕ} (part : I → Fin d) {c : ℝ} (hc : 0 ≤ c)
    {G : (Fin d → ℕ) → ℝ} (hG : ∀ w, |G w| ≤ c) (k : Fin d) :
    ‖∫ ω, (((∑' a : {a // part a = k}, pr P X a).toNNReal : ℝ) *
        G (Function.update (blockSums X part ω) k (blockSums X part ω k + 1)) -
        (blockSums X part ω k : ℝ) * G (blockSums X part ω)) ∂P‖ₑ ≤
      ∑' a : {a // part a = k}, indexBound P X B c a := by
  set F : {a // part a = k} → Ω → ℝ := fun a ω =>
    (pr P X a).toReal * G (Function.update (blockSums X part ω) k (blockSums X part ω k + 1)) -
      (X a ω : ℝ) * G (blockSums X part ω)
  have hsumk : ∑' a : {a // part a = k}, pr P X a ≠ ⊤ := tsum_subtype_ne_top _ hsum
  have hae : (fun ω => ((∑' a : {a // part a = k}, pr P X a).toNNReal : ℝ) *
      G (Function.update (blockSums X part ω) k (blockSums X part ω k + 1)) -
      (blockSums X part ω k : ℝ) * G (blockSums X part ω)) =ᵐ[P] fun ω => ∑' a, F a ω := by
    filter_upwards [ae_tsum_ne_top hmeas hsum] with ω hω
    have hfin : ∑' a : {a // part a = k}, (X a ω : ℝ≥0∞) ≠ ⊤ := tsum_subtype_ne_top _ hω
    have hW : (blockSums X part ω k : ℝ) = ∑' a : {a // part a = k}, (X a ω : ℝ) :=
      toNat_tsum_eq hfin
    have hs1 : Summable fun a : {a // part a = k} => (pr P X a).toReal :=
      ENNReal.summable_toReal hsumk
    have hs2 : Summable fun a : {a // part a = k} => (X a ω : ℝ) := by
      simpa using ENNReal.summable_toReal hfin
    rw [ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.tsum_toReal_eq (f := fun a : {a // part a = k} => pr P X a) fun a => pr_ne_top hle a,
      hW,
      ← hs1.tsum_mul_right, ← hs2.tsum_mul_right,
      ← (hs1.mul_right _).tsum_sub (hs2.mul_right _)]
  have hbound : ∀ a ω, ‖F a ω‖ₑ ≤ ENNReal.ofReal c * (pr P X a + (X a ω : ℝ≥0∞)) := by
    intro a ω
    have hGc : ∀ w, ‖G w‖ₑ ≤ ENNReal.ofReal c := fun w => by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hG w)
    refine eNorm_sub_le.trans ?_
    rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (pr_ne_top hle a), Real.eNorm_natCast]
    calc pr P X a * ‖G (Function.update (blockSums X part ω) k (blockSums X part ω k + 1))‖ₑ +
          (X a ω : ℝ≥0∞) * ‖G (blockSums X part ω)‖ₑ
        ≤ pr P X a * ENNReal.ofReal c + (X a ω : ℝ≥0∞) * ENNReal.ofReal c := by
          gcongr <;> exact hGc _
      _ = ENNReal.ofReal c * (pr P X a + (X a ω : ℝ≥0∞)) := by ring
  have hFm : ∀ a, Measurable (F a) := fun a =>
    ((((measurable_of_countable fun w : Fin d → ℕ => G (Function.update w k (w k + 1))).comp
      (measurable_blockSums hmeas part)).const_mul _).sub
      ((measurable_natCast_real hmeas (a : I)).mul
        ((measurable_of_countable G).comp (measurable_blockSums hmeas part))))
  have hlin : ∀ a, ∫⁻ ω, ‖F a ω‖ₑ ∂P ≤ ENNReal.ofReal c * (2 * pr P X a) := by
    intro a
    calc ∫⁻ ω, ‖F a ω‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal c * (pr P X a + (X a ω : ℝ≥0∞)) ∂P :=
          lintegral_mono fun ω => hbound a ω
      _ = ENNReal.ofReal c * (2 * pr P X a) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, two_mul]
          rfl
  have hfinite : ∑' a, ∫⁻ ω, ‖F a ω‖ₑ ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hlin)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) hsumk)
  rw [integral_congr_ae hae, integral_tsum (fun a => (hFm a).aestronglyMeasurable) hfinite]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun a => ?_)
  have h := eNorm_integral_index_le hmeas hle hsum hmem part hc hG (a : I)
  rw [a.2] at h
  exact h

end Estimates

/-- The sum of the bounds of all indices is `c (2 b₁ + 2 b₂ + b₃)`. -/
private theorem tsum_indexBound {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : I → Ω → ℕ) (B : I → Set I) (c : ℝ) :
    ∑' a, indexBound P X B c a = ENNReal.ofReal c * (2 * b₁ P X B + 2 * b₂ P X B + b₃ P X B) := by
  simp only [indexBound, b₁, b₂, b₃]
  rw [ENNReal.tsum_mul_left, tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  congr 4
  exact tsum_congr fun a => ENNReal.tsum_mul_left.symm

section Main

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- **Block-sum Poisson approximation for countably many indicators.** Let `I` be countable, `P` a
probability measure and `X_α`, `α ∈ I`, measurable with values in `{0, 1}`, whose means
`p_α = E X_α` (`ProbabilityTheory.ChenStein.pr`) have a finite sum, and let `α ∈ B_α ⊆ I` for
every `α`. Let `d ≥ 1` and `part : I → Fin d` be such that every block `I(j) = part⁻¹(j)` has a
positive mean `λ_j = ∑_{α ∈ I(j)} p_α`. Then the law of the block sums `(W_1, …, W_d)`, where
`W_j = ∑_{α ∈ I(j)} X_α` is taken through `ENat.toNat` (which sends `⊤` to `0`), and the law of
independent Poisson variables of means `λ_1, …, λ_d` satisfy
`‖L(W_1, …, W_d) - L(Z_1, …, Z_d)‖ ≤ 2(1 ∧ 1.4 (min_j λ_j)^{-1/2})(2b₁ + 2b₂ + b₃)`, where
`‖μ - ν‖` is Mathlib's total variation distance `MeasureTheory.tvDist`, which takes values in
`[0, 2]` on probability measures, and the coefficients `b₁`, `b₂`, `b₃` lie in `[0, ∞]`. Unlike
the dependent Bernoulli setting, some means `p_α` may be `0`.

Source: [R. Arratia, L. Goldstein and L. Gordon, *Two Moments Suffice for Poisson Approximations:
The Chen-Stein Method* (the bound after (2), p. 11)][arratia1989two], for positive means; the
extension to means equal to `0` is derived here. -/
public theorem tvDist_blockSums_le_of_countable [Countable I] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : I → Ω → ℕ) (B : I → Set I) (hmeas : ∀ a, Measurable (X a))
    (hle : ∀ a ω, X a ω ≤ 1) (hsum : ∑' a, pr P X a ≠ ⊤) (hmem : ∀ a, a ∈ B a) (d : ℕ)
    (hd : 0 < d) (part : I → Fin d) (hpos : ∀ j, 0 < ∑' a : {a // part a = j}, pr P X a) :
    ENNReal.ofReal (tvDist
        (P.map fun ω j => (∑' a : {a // part a = j}, (X a ω : ℕ∞)).toNat)
        (Measure.pi fun j : Fin d =>
          poissonMeasure (∑' a : {a // part a = j}, pr P X a).toNNReal)) ≤
      2 * ENNReal.ofReal (min 1 (1.4 / Real.sqrt
          (⨅ j : Fin d, (∑' a : {a // part a = j}, pr P X a).toReal))) *
        (2 * b₁ P X B + 2 * b₂ P X B + b₃ P X B) := by
  classical
  -- The block means `λ_j` are positive and finite.
  have hlam_ne_top : ∀ j, ∑' a : {a // part a = j}, pr P X a ≠ ⊤ := fun j =>
    tsum_subtype_ne_top _ hsum
  have hlam_pos : ∀ j, 0 < (∑' a : {a // part a = j}, pr P X a).toReal := fun j =>
    ENNReal.toReal_pos (hpos j).ne' (hlam_ne_top j)
  set r : Fin d → ℝ≥0 := fun j => (∑' a : {a // part a = j}, pr P X a).toNNReal
  have hr : ∀ j, (r j : ℝ) = (∑' a : {a // part a = j}, pr P X a).toReal := fun j =>
    ENNReal.coe_toNNReal_eq_toReal _
  have hr_pos : ∀ j, 0 < r j := fun j => by
    have := hlam_pos j
    rw [← hr] at this
    exact_mod_cast this
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set m := ⨅ j : Fin d, (∑' a : {a // part a = j}, pr P X a).toReal with hm_def
  have hm_pos : 0 < m := by
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite
      (f := fun j : Fin d => (∑' a : {a // part a = j}, pr P X a).toReal)
    rw [hm_def, ← hj]
    exact hlam_pos j
  have hm_le : ∀ j, m ≤ (r j : ℝ) := fun j => by
    rw [hr]
    exact ciInf_le (Set.finite_range _).bddBelow j
  set c := min 1 (1.4 / Real.sqrt m)
  have hc0 : 0 ≤ c := le_min zero_le_one (by positivity)
  have hcj : ∀ j, min 1 (1.4 / Real.sqrt (r j)) ≤ c := fun j =>
    min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hm_pos)
      (Real.sqrt_le_sqrt (hm_le j)))
  -- The two laws.
  have hWm : Measurable (blockSums X part) := measurable_blockSums hmeas part
  change ENNReal.ofReal (tvDist (P.map (blockSums X part))
      (Measure.pi fun j => poissonMeasure (r j))) ≤
    2 * ENNReal.ofReal c * (2 * b₁ P X B + 2 * b₂ P X B + b₃ P X B)
  set S := 2 * b₁ P X B + 2 * b₂ P X B + b₃ P X B
  set L := P.map (blockSums X part) with hL
  set μ := Measure.pi fun j => poissonMeasure (r j)
  -- The bound for one set.
  have key : ∀ A : Set (Fin d → ℕ), ‖L.real A - μ.real A‖ₑ ≤ ENNReal.ofReal c * S := by
    intro A
    have hA : MeasurableSet A := (Set.to_countable A).measurableSet
    have hind : ∀ w, A.indicator (1 : (Fin d → ℕ) → ℝ≥0∞) w ≤ 1 := fun w => by
      by_cases h : w ∈ A <;> simp [h]
    obtain ⟨G, hG, hrep⟩ := exists_stein_decomposition r hr_pos hc0 hcj hind Finset.univ
    simp only [lmarginal_univ, lintegral_indicator_one hA] at hrep
    have hfi : Integrable (fun ω => (A.indicator (1 : (Fin d → ℕ) → ℝ≥0∞)
        (blockSums X part ω)).toReal) P :=
      integrable_of_bound ((measurable_of_countable fun w : Fin d → ℕ =>
        (A.indicator (1 : (Fin d → ℕ) → ℝ≥0∞) w).toReal).comp hWm) 1 fun ω => by
          by_cases h : blockSums X part ω ∈ A <;> simp [h]
    have hLA : L.real A = ∫ ω, (A.indicator (1 : (Fin d → ℕ) → ℝ≥0∞)
        (blockSums X part ω)).toReal ∂P := by
      rw [measureReal_def, hL, Measure.map_apply hWm hA, ← measureReal_def,
        ← integral_indicator_one (hWm hA)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases h : blockSums X part ω ∈ A <;> simp [h]
    have hint : ∀ k ∈ Finset.univ, Integrable (fun ω => (r k : ℝ) *
        G k (Function.update (blockSums X part ω) k (blockSums X part ω k + 1)) -
        (blockSums X part ω k : ℝ) * G k (blockSums X part ω)) P := by
      intro k _
      have h1 : Integrable (fun ω => (r k : ℝ) *
          G k (Function.update (blockSums X part ω) k (blockSums X part ω k + 1))) P :=
        integrable_of_bound ((measurable_of_countable fun w : Fin d → ℕ =>
          (r k : ℝ) * G k (Function.update w k (w k + 1))).comp hWm) ((r k : ℝ) * c)
          fun ω => by
            rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hG k _) (NNReal.coe_nonneg _)
      have h2 : Integrable (fun ω => (blockSums X part ω k : ℝ) * G k (blockSums X part ω)) P := by
        have := (integrable_blockSums hmeas hsum part k).bdd_mul (c := c)
          ((measurable_of_countable (G k)).comp hWm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hG k _)
        simpa only [mul_comm, Function.comp_apply] using this
      exact h1.sub h2
    have hdiff : L.real A - μ.real A = ∑ k, ∫ ω, ((r k : ℝ) *
        G k (Function.update (blockSums X part ω) k (blockSums X part ω k + 1)) -
        (blockSums X part ω k : ℝ) * G k (blockSums X part ω)) ∂P := by
      rw [← integral_finsetSum _ hint, hLA]
      have e : ∫ ω, ((A.indicator (1 : (Fin d → ℕ) → ℝ≥0∞) (blockSums X part ω)).toReal -
          μ.real A) ∂P = ∫ ω, (A.indicator (1 : (Fin d → ℕ) → ℝ≥0∞)
            (blockSums X part ω)).toReal ∂P - μ.real A := by
        rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul]
      rw [← e]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => hrep (blockSums X part ω))
    rw [hdiff]
    refine (eNorm_sum_le _ _).trans ?_
    calc ∑ k, ‖∫ ω, ((r k : ℝ) *
          G k (Function.update (blockSums X part ω) k (blockSums X part ω k + 1)) -
          (blockSums X part ω k : ℝ) * G k (blockSums X part ω)) ∂P‖ₑ
        ≤ ∑ k, ∑' a : {a // part a = k}, indexBound P X B c a :=
          Finset.sum_le_sum fun k _ => eNorm_integral_block_le hmeas hle hsum hmem part hc0 (hG k) k
      _ = ∑' a, indexBound P X B c a := by
          rw [← tsum_fiberwise (fun a => indexBound P X B c a) part, tsum_fintype]
          rfl
      _ = ENNReal.ofReal c * S := tsum_indexBound P X B c
  -- A Hahn decomposition turns the set bound into the bound on `tvDist`.
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition L μ
  rw [hs.tvDist_eq]
  have h1 := key s
  have h2 := key sᶜ
  rw [Real.eNorm_eq_ofReal_abs] at h1 h2
  calc ENNReal.ofReal (μ.real s - L.real s + (L.real sᶜ - μ.real sᶜ))
      ≤ ENNReal.ofReal (|L.real s - μ.real s| + |L.real sᶜ - μ.real sᶜ|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := neg_le_abs (L.real s - μ.real s)
        have := le_abs_self (L.real sᶜ - μ.real sᶜ)
        linarith
    _ = ENNReal.ofReal |L.real s - μ.real s| + ENNReal.ofReal |L.real sᶜ - μ.real sᶜ| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ ENNReal.ofReal c * S + ENNReal.ofReal c * S := add_le_add h1 h2
    _ = 2 * ENNReal.ofReal c * S := by ring

/-- **Finite-dimensional process bound** (Arratia, Goldstein and Gordon 1989, equation (2)): in
the dependent Bernoulli setting under a probability measure (nonempty countable `I`, measurable
`X_α ∈ {0, 1}`, every `p_α > 0`, `λ = ∑ p_α < ∞`, `α ∈ B_α`), for a partition of `I` into
`d ≥ 1` nonempty parts `I(j) = part⁻¹(j)` with `W_j = ∑_{α ∈ I(j)} X_α` and
`λ_j = ∑_{α ∈ I(j)} p_α`, the law of `(W_1, …, W_d)` (each `W_j` taken through `ENat.toNat`, which
sends `⊤` to `0`; `W_j < ⊤` almost surely) and the law of independent Poisson
variables of means `λ_1, …, λ_d` satisfy
`‖L(W_1, …, W_d) - L(Z_1, …, Z_d)‖ ≤ 2(1 ∧ 1.4 (min_j λ_j)^{-1/2})(2b₁ + 2b₂ + b₃)`.

Source: Arratia, Goldstein and Gordon (1989), equation (2). -/
public theorem tvDist_blockSums_le (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℕ) (B : I → Set I) (hX : BernoulliSetting P X B) (d : ℕ) (hd : 0 < d)
    (part : I → Fin d) (hpart : Function.Surjective part) :
    ENNReal.ofReal (tvDist
        (P.map fun ω j => (∑' a : {a // part a = j}, (X a ω : ℕ∞)).toNat)
        (Measure.pi fun j : Fin d =>
          poissonMeasure (∑' a : {a // part a = j}, pr P X a).toNNReal)) ≤
      2 * ENNReal.ofReal (min 1 (1.4 / Real.sqrt
          (⨅ j : Fin d, (∑' a : {a // part a = j}, pr P X a).toReal))) *
        (2 * b₁ P X B + 2 * b₂ P X B + b₃ P X B) := by
  -- Positive means with a finite sum have countable support, which here is all of `I`.
  have hsupport : (Function.support (pr P X)).Countable :=
    Summable.countable_support_ennreal hX.sum_ne_top
  have : Countable I := Set.countable_univ_iff.mp (hsupport.mono fun a _ => (hX.pos a).ne')
  refine tvDist_blockSums_le_of_countable P X B hX.measurable hX.le_one hX.sum_ne_top hX.mem d hd
    part fun j => ?_
  -- Every block contains an index, whose mean is positive.
  obtain ⟨a, ha⟩ := hpart j
  exact (hX.pos a).trans_le (le_tsum (fun b : {b // part b = j} => pr P X b) ⟨a, ha⟩)

end Main

end WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
