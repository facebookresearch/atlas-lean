/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import MathlibExt.Analysis.Series.DirichletTest

/-!
# The abscissa of convergence of a Dirichlet series

Mathlib's `LSeries f s` is an unconditional sum, so it only sees absolute convergence, and
`LSeries.abscissaOfAbsConv f` is the abscissa of absolute convergence. Here we study the
ordinary (conditional) convergence of the Dirichlet series $\sum_{n \ge 1} f(n) n^{-s}$, that is,
convergence of its partial sums $\sum_{n < N} f(n) n^{-s}$ as $N \to \infty$, expressed with the
summation filter `SummationFilter.conditional ℕ`.

## Main definitions

* `LSeries.abscissaOfConv f`: the abscissa of convergence, the infimum in `EReal` of the real
  numbers `x` at which the Dirichlet series of `f` converges.

## Main results

* `LSeries.summable_conditional_of_re_lt_re`: if the Dirichlet series converges at `s₀`, it
  converges at every `s` with `s₀.re < s.re`.
* `LSeries.summable_conditional_of_abscissaOfConv_lt_re` and
  `LSeries.not_summable_conditional_of_re_lt_abscissaOfConv`: the series converges on the
  half-plane `abscissaOfConv f < s.re` and does not converge on `s.re < abscissaOfConv f`.
* `LSeries.abscissaOfConv_le_abscissaOfAbsConv` and
  `LSeries.abscissaOfAbsConv_le_abscissaOfConv_add_one`: the abscissae satisfy
  $\sigma_c \le \sigma_a \le \sigma_c + 1$.
* `LSeries.abscissaOfConv_eq_abscissaOfAbsConv_of_nonneg`: the two abscissae agree when the
  coefficients are nonnegative reals.

## References

* A. J. Hildebrand, *Introduction to Analytic Number Theory, Math 531 Lecture Notes, Fall 2005*,
  version 2013.01.07, University of Illinois, §4.2, Theorem 4.6 (Convergence of Dirichlet
  series), and Remark (i) after it, pp. 117–118.
-/

@[expose] public section

open Filter Topology Complex SummationFilter
open scoped ComplexOrder

namespace LSeries

/-- **Conditional summability as convergence of partial sums.** A sequence $g$ of complex numbers
is summable for the conditional summation filter on $\mathbb{N}$ if and only if its partial sums
$\sum_{n < N} g(n)$ converge as $N \to \infty$. -/
theorem summable_conditional_iff_exists_tendsto {g : ℕ → ℂ} :
    Summable g (conditional ℕ) ↔
      ∃ a, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, g n) atTop (𝓝 a) := by
  simp only [Summable, HasSum, conditional_filter_eq_map_range, tendsto_map'_iff]
  rfl

/-- **Increments of $n^{-w}$.** For every natural number $n \ge 1$ and every complex number $w$
with $\operatorname{Re} w > 0$,
$\lvert n^{-w} - (n+1)^{-w} \rvert \le \lvert w \rvert \, n^{-\operatorname{Re} w - 1}$. -/
theorem norm_natCast_cpow_neg_sub_le {w : ℂ} (hw : 0 < w.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw0 : -w ≠ 0 := neg_ne_zero.mpr fun h ↦ by simp [h] at hw
  have h0 : (0 : ℝ) ∉ Set.uIcc (n : ℝ) (n + 1) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun h ↦ (lt_irrefl _) (hn0.trans_le h.1)
  have hint := integral_cpow (a := (n : ℝ)) (b := n + 1) (r := -w - 1)
    (Or.inr ⟨fun h ↦ hw0 (by linear_combination h), h0⟩)
  simp only [sub_add_cancel] at hint
  have key : (n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w) =
      w * ∫ x : ℝ in (n : ℝ)..(n + 1), (x : ℂ) ^ (-w - 1) := by
    have hw' : w ≠ 0 := fun h ↦ hw0 (by simp [h])
    rw [hint]
    push_cast
    field_simp
    ring
  rw [key, norm_mul]
  gcongr
  have hbound : ∀ x ∈ Set.uIoc (n : ℝ) (n + 1), ‖(x : ℂ) ^ (-w - 1)‖ ≤ (n : ℝ) ^ (-w.re - 1) := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hx0 : 0 < x := hn0.trans hx.1
    rw [norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [sub_re, neg_re, one_re]
    exact Real.rpow_le_rpow_of_nonpos hn0 hx.1.le (by linarith)
  calc ‖∫ x : ℝ in (n : ℝ)..(n + 1), (x : ℂ) ^ (-w - 1)‖
      ≤ (n : ℝ) ^ (-w.re - 1) * |(n + 1 : ℝ) - n| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (n : ℝ) ^ (-w.re - 1) := by simp

/-- **Convergence of a Dirichlet series propagates to the right.** If the partial sums
$\sum_{1 \le n < N} f(n) n^{-s_0}$ of the Dirichlet series of $f$ converge as $N \to \infty$, then
so do the partial sums $\sum_{1 \le n < N} f(n) n^{-s}$ for every $s$ with
$\operatorname{Re} s_0 < \operatorname{Re} s$.

Source: A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes
(version 2013.01.07), Proposition 4.5, p. 116, which also states uniform convergence on compact
subsets of the half-plane $\operatorname{Re} s > \operatorname{Re} s_0$. -/
theorem summable_conditional_of_re_lt_re {f : ℕ → ℂ} {s₀ s : ℂ}
    (h : Summable (term f s₀) (conditional ℕ)) (hs : s₀.re < s.re) :
    Summable (term f s) (conditional ℕ) := by
  set w := s - s₀ with hw_def
  have hw : 0 < w.re := by simp [hw_def]; linarith
  set v : ℕ → ℂ := fun n ↦ (n : ℂ) ^ (-w) with hv_def
  have hterm : ∀ n, term f s n = term f s₀ n * v n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [term_of_ne_zero hn, term_of_ne_zero hn, hv_def]
    simp only
    rw [show s = s₀ + w by simp [hw_def], cpow_add _ _ hn', cpow_neg]
    field_simp
  obtain ⟨a, ha⟩ := summable_conditional_iff_exists_tendsto.mp h
  -- bounded partial sums
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ha)
  have hA : ∃ M : ℝ, ∀ n, ‖∑ k ∈ Finset.range (n + 1), term f s₀ k‖ ≤ M :=
    ⟨M, fun n ↦ hM _ ⟨n + 1, rfl⟩⟩
  -- `v n → 0`
  have hv : Tendsto v atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-w.re)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hw).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [hv_def]
    rw [norm_natCast_cpow_of_pos (by exact_mod_cast hn)]
    simp
  -- summable variation
  have hvs : Summable fun n ↦ ‖v n - v (n + 1)‖ := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ ↦ ‖w‖ * (n : ℝ) ^ (-w.re - 1))
      ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [norm_norm]
    exact norm_natCast_cpow_neg_sub_le hw hn
  obtain ⟨l, hl⟩ :=
    Complex.exists_tendsto_sum_range_mul_of_bounded_of_summable_norm_sub _ v hA hv hvs
  refine summable_conditional_iff_exists_tendsto.mpr ⟨l, ?_⟩
  simpa only [hterm] using hl

/-- **Abscissa of convergence.** The abscissa of convergence $\sigma_c$ of the Dirichlet series of
$f$ is the infimum, in the extended reals $[-\infty, +\infty]$, of the real numbers $x$ at which
the partial sums $\sum_{1 \le n < N} f(n) n^{-x}$ converge as $N \to \infty$.

Source: A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes
(version 2013.01.07), Theorem 4.6 and its proof, pp. 117–118, which take the infimum of
$\operatorname{Re} s$ over all complex points $s$ of convergence. -/
noncomputable def abscissaOfConv (f : ℕ → ℂ) : EReal :=
  sInf <| Real.toEReal '' {x : ℝ | Summable (term f x) (conditional ℕ)}

/-- **Points of convergence bound the abscissa.** If the partial sums
$\sum_{1 \le n < N} f(n) n^{-s}$ of the Dirichlet series of $f$ converge as $N \to \infty$, then the
abscissa of convergence of $f$ is at most $\operatorname{Re} s$. -/
theorem abscissaOfConv_le_of_summable_conditional {f : ℕ → ℂ} {s : ℂ}
    (h : Summable (term f s) (conditional ℕ)) : abscissaOfConv f ≤ s.re := by
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  cases y with
  | bot => simp at hy
  | top => exact le_top
  | coe y =>
    refine sInf_le ⟨y, ?_, rfl⟩
    exact summable_conditional_of_re_lt_re h (by simpa using hy)

/-- **The half-plane of convergence of a Dirichlet series.** The Dirichlet series
$\sum_{n \ge 1} f(n) n^{-s}$ converges, in the sense that its partial sums
$\sum_{1 \le n < N} f(n) n^{-s}$ converge as $N \to \infty$, at every $s$ whose real part exceeds
the abscissa of convergence $\sigma_c$ of $f$.

Source: A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes
(version 2013.01.07), Theorem 4.6, which also states uniform convergence on compact subsets of
the half-plane. -/
theorem summable_conditional_of_abscissaOfConv_lt_re {f : ℕ → ℂ} {s : ℂ}
    (hs : abscissaOfConv f < s.re) : Summable (term f s) (conditional ℕ) := by
  obtain ⟨y, hy, hys⟩ : ∃ a : ℝ, Summable (term f a) (conditional ℕ) ∧ a < s.re := by
    simpa [abscissaOfConv, sInf_lt_iff] using hs
  exact summable_conditional_of_re_lt_re hy (by simpa using hys)

/-- **Divergence to the left of the abscissa of convergence.** The partial sums
$\sum_{1 \le n < N} f(n) n^{-s}$ of the Dirichlet series of $f$ do not converge as $N \to \infty$ at
any $s$ whose real part is less than the abscissa of convergence $\sigma_c$ of $f$.

Source: A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes
(version 2013.01.07), Theorem 4.6. -/
theorem not_summable_conditional_of_re_lt_abscissaOfConv {f : ℕ → ℂ} {s : ℂ}
    (hs : s.re < abscissaOfConv f) : ¬ Summable (term f s) (conditional ℕ) :=
  fun h ↦ (abscissaOfConv_le_of_summable_conditional h).not_gt hs

/-- **The abscissa of convergence is at most the abscissa of absolute convergence.** For every
function $f$ from the natural numbers to the complex numbers, $\sigma_c \le \sigma_a$. Here
$\sigma_c$ is the abscissa of convergence of the Dirichlet series of $f$, and $\sigma_a$ is its
abscissa of absolute convergence, the infimum of the real numbers $x$ with
$\sum_{n \ge 1} \lvert f(n) \rvert n^{-x} < \infty$.

Source: A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes
(version 2013.01.07), Theorem 4.6. -/
theorem abscissaOfConv_le_abscissaOfAbsConv (f : ℕ → ℂ) :
    abscissaOfConv f ≤ abscissaOfAbsConv f := by
  refine sInf_le_sInf (Set.image_mono fun x (hx : LSeriesSummable f x) ↦ ?_)
  exact Summable.mono_filter hx (conditional ℕ).le_atTop

/-- **The abscissa of absolute convergence exceeds that of convergence by at most one.** For
every function $f$ from the natural numbers to the complex numbers, $\sigma_a \le \sigma_c + 1$,
with the conventions $-\infty + 1 = -\infty$ and $+\infty + 1 = +\infty$. Here $\sigma_c$ is the
abscissa of convergence of the Dirichlet series of $f$, and $\sigma_a$ is its abscissa of
absolute convergence, the infimum of the real numbers $x$ with
$\sum_{n \ge 1} \lvert f(n) \rvert n^{-x} < \infty$.

Source: A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes
(version 2013.01.07), Theorem 4.6. -/
theorem abscissaOfAbsConv_le_abscissaOfConv_add_one (f : ℕ → ℂ) :
    abscissaOfAbsConv f ≤ abscissaOfConv f + 1 := by
  -- at a point of convergence `x`, the terms are bounded, so `σ_a ≤ x + 1`
  have hx : ∀ x : ℝ, Summable (term f x) (conditional ℕ) → abscissaOfAbsConv f ≤ x + 1 := by
    intro x hx
    obtain ⟨a, ha⟩ := summable_conditional_iff_exists_tendsto.mp hx
    have hterm : Tendsto (term f x) atTop (𝓝 0) := by
      have h1 := (ha.comp (tendsto_add_atTop_nat 1)).sub ha
      simp only [sub_self, Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left] at h1
      exact h1
    obtain ⟨C, hC⟩ :=
      isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hterm)
    refine abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨C, fun n hn ↦ ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h := hC _ ⟨n, rfl⟩
    rw [term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      ofReal_re, div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)] at h
    exact h
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  cases y with
  | bot => simp at hy
  | top => exact le_top
  | coe y =>
    have hlt : abscissaOfConv f < ((y - 1 : ℝ) : EReal) := by
      by_contra! H
      have : ((y - 1 : ℝ) : EReal) + 1 ≤ abscissaOfConv f + 1 := by gcongr
      rw [← EReal.coe_one, ← EReal.coe_add, sub_add_cancel] at this
      exact (not_lt.mpr this) hy
    obtain ⟨_, ⟨x, hxs, rfl⟩, hxy⟩ := sInf_lt_iff.mp hlt
    have hxy : x < y - 1 := EReal.coe_lt_coe_iff.mp hxy
    calc abscissaOfAbsConv f ≤ ((x + 1 : ℝ) : EReal) := mod_cast hx x hxs
      _ ≤ y := by exact_mod_cast (by linarith : x + 1 ≤ y)

/-- **Equal abscissae for nonnegative coefficients.** If $f(n)$ is a nonnegative real number for
every $n$, then the abscissa of convergence and the abscissa of absolute convergence of the
Dirichlet series of $f$ are equal: $\sigma_c = \sigma_a$.

Source: A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes
(version 2013.01.07), Remark (i) after Theorem 4.6, p. 118. -/
theorem abscissaOfConv_eq_abscissaOfAbsConv_of_nonneg {f : ℕ → ℂ} (hf : ∀ n, 0 ≤ f n) :
    abscissaOfConv f = abscissaOfAbsConv f := by
  refine le_antisymm (abscissaOfConv_le_abscissaOfAbsConv f) ?_
  refine sInf_le_sInf (Set.image_mono fun x (hx : Summable (term f x) (conditional ℕ)) ↦ ?_)
  change LSeriesSummable f x
  obtain ⟨a, ha⟩ := summable_conditional_iff_exists_tendsto.mp hx
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ha)
  have hsum : ∀ N, ∑ n ∈ Finset.range N, ‖term f x n‖ ≤ M := fun N ↦ by
    have hcast : (∑ n ∈ Finset.range N, term f x n) =
        ((∑ n ∈ Finset.range N, ‖term f x n‖ : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun n _ ↦ eq_coe_norm_of_nonneg (term_nonneg (hf n) x)
    have h : ‖∑ n ∈ Finset.range N, term f x n‖ ≤ M := hM _ ⟨N, rfl⟩
    rwa [hcast, norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h
  exact Summable.of_norm (summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum)

end LSeries
