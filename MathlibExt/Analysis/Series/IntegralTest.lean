/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The integral test for series

For a function `f` that is nonincreasing and nonnegative on `[k, ∞)`, with `k` an integer, the
series `∑_{n ≥ k} f n` converges (its partial sums have a finite limit) if and only if the
improper integral `∫_k^∞ f` converges (the integrals `∫_k^b f` have a finite limit as `b → ∞`),
and then `∫_k^∞ f ≤ ∑_{n ≥ k} f n ≤ f k + ∫_k^∞ f`.

Mathlib states the integral test with Lebesgue integrability on `(N, ∞)` for a natural number `N`
(`AntitoneOn.summable_of_integrableOn_Ioi`, `AntitoneOn.integrableOn_Ioi_of_summable_comp_add`).
This file states it as in Lebl's textbook: with an integer starting point, the improper integral
as a limit of integrals over `[k, b]`, and convergence of the series as convergence of its partial
sums. The proofs use only Mathlib's finite comparisons `AntitoneOn.integral_le_sum` and
`AntitoneOn.sum_le_integral` and monotone convergence.

## Main results

* `exists_tendsto_sum_iff_exists_tendsto_integral_of_antitoneOn`: the integral test.
* `le_and_le_add_of_tendsto_sum_of_tendsto_integral`: the bounds
  `∫_k^∞ f ≤ ∑_{n ≥ k} f n ≤ f k + ∫_k^∞ f`.
* `exists_tendsto_sum_one_div_sq_and_bounds`: for every positive integer `k`, the tail
  `∑_{n ≥ k} 1 / n ^ 2` converges and lies between `1 / k` and `1 / k ^ 2 + 1 / k`.

## References

* J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I*, version 6.3, 2026,
  https://www.jirka.org/ra/, Proposition 5.5.13 and Example 5.5.14, §5.5.1.
-/

@[expose] public section

open Filter Finset Set Topology Interval

namespace MathlibExt.Analysis.Series

section IntegralTest

variable {f : ℝ → ℝ} {k : ℤ}

/-- The integrals `∫_k^b f` of a function that is nonincreasing and nonnegative on `[k, ∞)`
increase with `b ≥ k`. -/
private lemma integral_mono_of_antitoneOn (hf : AntitoneOn f (Ici (k : ℝ)))
    (hf0 : ∀ x, (k : ℝ) ≤ x → 0 ≤ f x) {b c : ℝ} (hkb : (k : ℝ) ≤ b) (hbc : b ≤ c) :
    ∫ x in (k : ℝ)..b, f x ≤ ∫ x in (k : ℝ)..c, f x := by
  have hint : ∀ {u v : ℝ}, (k : ℝ) ≤ u → u ≤ v → IntervalIntegrable f MeasureTheory.volume u v :=
    fun {u v} hku huv => (hf.mono (by
      rw [uIcc_of_le huv]
      exact fun x hx => le_trans hku hx.1)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hkb)
    (hint hkb hbc)]
  have : 0 ≤ ∫ x in b..c, f x :=
    intervalIntegral.integral_nonneg hbc fun x hx => hf0 x (hkb.trans hx.1)
  linarith

/-- The integral over `[k, k + N]` is at most the partial sum `∑_{n < N} f (k + n)`. -/
private lemma integral_le_sum_of_antitoneOn (hf : AntitoneOn f (Ici (k : ℝ))) (N : ℕ) :
    ∫ x in (k : ℝ)..(k : ℝ) + N, f x ≤ ∑ n ∈ range N, f ((k : ℝ) + n) :=
  (hf.mono (Icc_subset_Ici_self : Icc (k : ℝ) ((k : ℝ) + N) ⊆ Ici (k : ℝ))).integral_le_sum

/-- The partial sum `∑_{n < N + 1} f (k + n)` is at most `f k + ∫_k^{k + N} f`. -/
private lemma sum_succ_le_add_integral_of_antitoneOn (hf : AntitoneOn f (Ici (k : ℝ))) (N : ℕ) :
    ∑ n ∈ range (N + 1), f ((k : ℝ) + n) ≤ f k + ∫ x in (k : ℝ)..(k : ℝ) + N, f x := by
  have h :=
    (hf.mono (Icc_subset_Ici_self : Icc (k : ℝ) ((k : ℝ) + N) ⊆ Ici (k : ℝ))).sum_le_integral
  rw [sum_range_succ']
  simp only [Nat.cast_zero, add_zero] at h ⊢
  linarith

/-- The partial sums of a series with nonnegative terms increase. -/
private lemma monotone_sum_of_nonneg (hf0 : ∀ x, (k : ℝ) ≤ x → 0 ≤ f x) :
    Monotone fun N : ℕ => ∑ n ∈ range N, f ((k : ℝ) + n) := by
  refine monotone_nat_of_le_succ fun N => ?_
  rw [sum_range_succ]
  have := hf0 ((k : ℝ) + N) (le_add_of_nonneg_right (Nat.cast_nonneg N))
  linarith

/-- `b ↦ ∫_k^{max b k} f` is monotone. -/
private lemma monotone_integral_max (hf : AntitoneOn f (Ici (k : ℝ)))
    (hf0 : ∀ x, (k : ℝ) ≤ x → 0 ≤ f x) :
    Monotone fun b : ℝ => ∫ x in (k : ℝ)..max b k, f x :=
  fun _ _ hbc => integral_mono_of_antitoneOn hf hf0 (le_max_right _ _) (max_le_max_right _ hbc)

/-- `∫_k^{max b k} f` agrees with `∫_k^b f` for large `b`. -/
private lemma integral_max_eventuallyEq :
    (fun b : ℝ => ∫ x in (k : ℝ)..max b k, f x) =ᶠ[atTop] fun b => ∫ x in (k : ℝ)..b, f x := by
  filter_upwards [eventually_ge_atTop (k : ℝ)] with b hb
  rw [max_eq_left hb]

/-- **Integral test for series.** Let $k \in \mathbb{Z}$ and let $f : \mathbb{R} \to \mathbb{R}$
be decreasing (nonincreasing) and nonnegative on $[k, \infty)$, that is, $f(y) \le f(x)$ whenever
$k \le x \le y$, and $f(x) \ge 0$ for all $x \ge k$. Then the series $\sum_{n=k}^{\infty} f(n)$
converges, meaning that its partial sums $\sum_{n=0}^{N-1} f(k + n)$ have a finite limit as
$N \to \infty$, if and only if the improper integral $\int_k^\infty f$ converges, meaning that
$\int_k^b f(x)\,dx$ has a finite limit as $b \to \infty$.

Source: Lebl, Basic Analysis I, v6.3, Proposition 5.5.13 (Integral test), §5.5.1, p. 222. -/
theorem exists_tendsto_sum_iff_exists_tendsto_integral_of_antitoneOn
    (hf : AntitoneOn f (Ici (k : ℝ))) (hf0 : ∀ x, (k : ℝ) ≤ x → 0 ≤ f x) :
    (∃ S, Tendsto (fun N : ℕ => ∑ n ∈ range N, f ((k : ℝ) + n)) atTop (𝓝 S)) ↔
      ∃ I, Tendsto (fun b : ℝ => ∫ x in (k : ℝ)..b, f x) atTop (𝓝 I) := by
  have hsmono := monotone_sum_of_nonneg hf0
  have hGmono := monotone_integral_max hf hf0
  constructor
  · rintro ⟨S, hS⟩
    have hbdd : BddAbove (range fun b : ℝ => ∫ x in (k : ℝ)..max b k, f x) := by
      refine ⟨S, ?_⟩
      rintro _ ⟨b, rfl⟩
      set N := ⌈max b k - k⌉₊
      have hN : max b k ≤ (k : ℝ) + N := by
        have := Nat.le_ceil (max b k - k)
        linarith
      calc ∫ x in (k : ℝ)..max b k, f x ≤ ∫ x in (k : ℝ)..(k : ℝ) + N, f x :=
            integral_mono_of_antitoneOn hf hf0 (le_max_right _ _) hN
        _ ≤ ∑ n ∈ range N, f ((k : ℝ) + n) := integral_le_sum_of_antitoneOn hf N
        _ ≤ S := hsmono.ge_of_tendsto hS N
    exact ⟨_, (tendsto_atTop_ciSup hGmono hbdd).congr' integral_max_eventuallyEq⟩
  · rintro ⟨I, hI⟩
    have hG : Tendsto (fun b : ℝ => ∫ x in (k : ℝ)..max b k, f x) atTop (𝓝 I) :=
      hI.congr' integral_max_eventuallyEq.symm
    have hbdd : BddAbove (range fun N : ℕ => ∑ n ∈ range N, f ((k : ℝ) + n)) := by
      refine ⟨f k + I, ?_⟩
      rintro _ ⟨N, rfl⟩
      have h1 := sum_succ_le_add_integral_of_antitoneOn hf N
      have h2 : ∫ x in (k : ℝ)..(k : ℝ) + N, f x ≤ I := by
        have := hGmono.ge_of_tendsto hG ((k : ℝ) + N)
        rwa [max_eq_left (le_add_of_nonneg_right (Nat.cast_nonneg N))] at this
      have h3 := hsmono (Nat.le_succ N)
      simp only at h3
      linarith
    exact ⟨_, tendsto_atTop_ciSup hsmono hbdd⟩

/-- **Bounds in the integral test.** Let $k \in \mathbb{Z}$ and let $f : \mathbb{R} \to
\mathbb{R}$ be decreasing (nonincreasing) on $[k, \infty)$, that is, $f(y) \le f(x)$ whenever
$k \le x \le y$. If the partial sums $\sum_{n=0}^{N-1} f(k + n)$ tend to $S$ as $N \to \infty$ and
$\int_k^b f(x)\,dx$ tends to $I$ as $b \to \infty$, so that $S = \sum_{n=k}^{\infty} f(n)$ and
$I = \int_k^\infty f$, then

$$I \le S \le f(k) + I.$$

Source: Lebl, Basic Analysis I, v6.3, Proposition 5.5.13 (Integral test), §5.5.1, p. 222. This states
the bounds for $f$ that is also nonnegative on $[k, \infty)$; the statement without
nonnegativity is derived here. -/
theorem le_and_le_add_of_tendsto_sum_of_tendsto_integral (hf : AntitoneOn f (Ici (k : ℝ)))
    {S I : ℝ} (hS : Tendsto (fun N : ℕ => ∑ n ∈ range N, f ((k : ℝ) + n)) atTop (𝓝 S))
    (hI : Tendsto (fun b : ℝ => ∫ x in (k : ℝ)..b, f x) atTop (𝓝 I)) :
    I ≤ S ∧ S ≤ f k + I := by
  have hkN : Tendsto (fun N : ℕ => (k : ℝ) + N) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hIN := hI.comp hkN
  constructor
  · exact le_of_tendsto_of_tendsto' hIN hS fun N => integral_le_sum_of_antitoneOn hf N
  · exact le_of_tendsto_of_tendsto' (hS.comp (tendsto_add_atTop_nat 1)) (hIN.const_add (f k))
      fun N => sum_succ_le_add_integral_of_antitoneOn hf N

end IntegralTest

/-- `∫_k^b x⁻² dx = 1/k - 1/b` for `0 < k ≤ b`. -/
private lemma integral_one_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, 1 / x ^ 2 = 1 / a - 1 / b := by
  have h0 : (0 : ℝ) ∉ [[a, b]] := by
    rw [uIcc_of_le hab]
    exact fun h => absurd h.1 (not_le.2 ha)
  have key := integral_zpow (a := a) (b := b) (n := -2) (Or.inr ⟨by norm_num, h0⟩)
  have hfun : (fun x : ℝ => 1 / x ^ 2) = fun x : ℝ => x ^ (-2 : ℤ) := by
    funext x
    rw [zpow_neg, one_div, zpow_two, pow_two]
  rw [hfun, key]
  norm_num
  ring

/-- **The tail of $\sum 1/n^2$, estimated by the integral test.** For every positive integer $k$,
the series $\sum_{n=k}^{\infty} 1/n^2$ converges, meaning that its partial sums
$\sum_{n=0}^{N-1} 1/(k+n)^2$ tend to a limit $S$ as $N \to \infty$, and

$$\frac{1}{k} \le S \le \frac{1}{k^2} + \frac{1}{k}.$$

Source: Lebl, Basic Analysis I, v6.3, Example 5.5.14, §5.5.1, p. 223. -/
theorem exists_tendsto_sum_one_div_sq_and_bounds (k : ℕ) (hk : 1 ≤ k) :
    ∃ S, Tendsto (fun N : ℕ => ∑ n ∈ range N, 1 / ((k : ℝ) + n) ^ 2) atTop (𝓝 S) ∧
      1 / (k : ℝ) ≤ S ∧ S ≤ 1 / (k : ℝ) ^ 2 + 1 / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set f : ℝ → ℝ := fun x => 1 / x ^ 2 with hfdef
  have hcast : ((k : ℤ) : ℝ) = (k : ℝ) := Int.cast_natCast k
  have hf : AntitoneOn f (Ici ((k : ℤ) : ℝ)) := by
    rw [hcast]
    intro x hx y hy hxy
    have hx0 : 0 < x := hkpos.trans_le hx
    simp only [hfdef]
    exact one_div_le_one_div_of_le (pow_pos hx0 2) (pow_le_pow_left₀ hx0.le hxy 2)
  have hf0 : ∀ x, ((k : ℤ) : ℝ) ≤ x → 0 ≤ f x := fun x _ => by positivity
  have hI : Tendsto (fun b : ℝ => ∫ x in ((k : ℤ) : ℝ)..b, f x) atTop (𝓝 (1 / (k : ℝ))) := by
    rw [hcast]
    have hlim : Tendsto (fun b : ℝ => 1 / (k : ℝ) - 1 / b) atTop (𝓝 (1 / (k : ℝ) - 0)) := by
      refine (tendsto_const_nhds (x := 1 / (k : ℝ))).sub ?_
      exact (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).congr
        fun x => (one_div x).symm
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (k : ℝ)] with b hb
    exact (integral_one_div_sq hkpos hb).symm
  obtain ⟨S, hS⟩ := (exists_tendsto_sum_iff_exists_tendsto_integral_of_antitoneOn hf hf0).2
    ⟨_, hI⟩
  obtain ⟨h1, h2⟩ := le_and_le_add_of_tendsto_sum_of_tendsto_integral hf hS hI
  rw [hcast] at hS h2
  exact ⟨S, hS, h1, h2⟩

end MathlibExt.Analysis.Series
