/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Independence.Integration

/-!
# Scalar linear recursions with time-varying multipliers

A real sequence `x` with `x (k + 1) = a k * x k` for multipliers `a : ℕ → ℝ` is
`x k = x 0 * ∏ j ∈ range k, a j`. If every `|a j| ≤ ρ`, then `|x k| ≤ |x 0| * ρ ^ k`; if
moreover `ρ < 1`, the sequence tends to `0`, is summable, and the partial sums of `|x k|` stay at
most `|x 0| / (1 - ρ)`. With `x 0 ≥ 0` and multipliers in `[0, 1]`, the sequence never exceeds
`x 0`; with `x 0 > 0` and multipliers in `[0, 1)`, it is less than `x 0` from the first step on.
For random multipliers `M j` that are mutually independent, measurable and share the mean `m`,
the mean of `∏ j ∈ range k, M j` is `m ^ k`, so a random recursion started at a constant `c` has
mean `c * m ^ k`.

## Main results

* `eq_mul_prod_range`: the closed form `x k = x 0 * ∏ j ∈ range k, a j`.
* `abs_le_abs_mul_pow`, `tendsto_zero`, `summable`, `sum_range_abs_le`: geometric decay.
* `pos_of_pos`, `le_of_mem_Icc`, `lt_of_mem_Ico`: positivity and comparison with `x 0`.
* `integral_prod_range_eq_pow`, `integral_eq_mul_pow`: means under independent multipliers.

## References

* C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790
  (2020), proofs of Lemma 4.1 and Lemma 5.1, where these facts are used for the multipliers
  `f(i) = 1 + δ(i) - d_I(i) - K v(i)`. https://doi.org/10.48550/arXiv.2011.00790
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Topology

namespace MathlibExt.Analysis.ODE.TimeVaryingScalarRecursion

variable {x a : ℕ → ℝ}

/-- **Closed form of a scalar recursion with time-varying multipliers.** Let `x a : ℕ → ℝ`
satisfy `x (k + 1) = a k * x k` for every `k`. Then, for every `k`,

`x k = x 0 * ∏ j ∈ range k, a j`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1 (the formula `I(k) = ∏_{i=0}^{k-1} f(i) I_0`).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem eq_mul_prod_range (hx : ∀ k, x (k + 1) = a k * x k) (k : ℕ) :
    x k = x 0 * ∏ j ∈ range k, a j := by
  induction k with
  | zero => simp
  | succ k ih => rw [hx, ih, prod_range_succ]; ring

/-- **Geometric bound for a scalar recursion with bounded multipliers.** Let `x a : ℕ → ℝ`
satisfy `x (k + 1) = a k * x k` for every `k`, and let `ρ : ℝ` satisfy `|a j| ≤ ρ` for every
`j`. Then, for every `k`, `|x k| ≤ |x 0| * ρ ^ k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1 (i) (the bound `I(k) ≤ (1 + δ_max - K v_min)^k I_0`).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem abs_le_abs_mul_pow (hx : ∀ k, x (k + 1) = a k * x k) {ρ : ℝ} (ha : ∀ j, |a j| ≤ ρ)
    (k : ℕ) : |x k| ≤ |x 0| * ρ ^ k := by
  rw [eq_mul_prod_range hx k, abs_mul, abs_prod]
  have h : ∏ j ∈ range k, |a j| ≤ ∏ _j ∈ range k, ρ :=
    prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => ha j)
  rw [prod_const, card_range] at h
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- **Positivity of a scalar recursion with positive multipliers.** Let `x a : ℕ → ℝ` satisfy
`x (k + 1) = a k * x k` for every `k`, with `0 < x 0` and `0 < a j` for every `j`. Then
`0 < x k` for every `k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1 (ii).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem pos_of_pos (hx : ∀ k, x (k + 1) = a k * x k) (hx0 : 0 < x 0) (ha : ∀ j, 0 < a j)
    (k : ℕ) : 0 < x k := by
  rw [eq_mul_prod_range hx k]
  exact mul_pos hx0 (prod_pos fun j _ => ha j)

/-- **A scalar recursion with multipliers in `[0, 1]` never exceeds its start.** Let
`x a : ℕ → ℝ` satisfy `x (k + 1) = a k * x k` for every `k`, with `0 ≤ x 0` and
`0 ≤ a j ≤ 1` for every `j`. Then `x k ≤ x 0` for every `k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Theorem 4.2 (ii).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem le_of_mem_Icc (hx : ∀ k, x (k + 1) = a k * x k) (hx0 : 0 ≤ x 0)
    (ha : ∀ j, a j ∈ Set.Icc 0 1) (k : ℕ) : x k ≤ x 0 := by
  rw [eq_mul_prod_range hx k]
  have h : ∏ j ∈ range k, a j ≤ 1 := prod_le_one₀ (fun j _ => (ha j).1) (fun j _ => (ha j).2)
  calc x 0 * ∏ j ∈ range k, a j ≤ x 0 * 1 := mul_le_mul_of_nonneg_left h hx0
    _ = x 0 := mul_one _

/-- **Strict drop of a scalar recursion with multipliers in `[0, 1)`.** Let
`x a : ℕ → ℝ` satisfy `x (k + 1) = a k * x k` for every `k`, with `0 < x 0` and
`0 ≤ a j < 1` for every `j`. Then `x k < x 0` for every `k ≥ 1`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Theorem 4.2 (ii).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem lt_of_mem_Ico (hx : ∀ k, x (k + 1) = a k * x k) (hx0 : 0 < x 0)
    (ha : ∀ j, a j ∈ Set.Ico 0 1) {k : ℕ} (hk : 1 ≤ k) : x k < x 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [eq_mul_prod_range hx, prod_range_succ]
  have h1 : ∏ j ∈ range n, a j ≤ 1 :=
    prod_le_one₀ (fun j _ => (ha j).1) (fun j _ => (ha j).2.le)
  have h2 : (∏ j ∈ range n, a j) * a n < 1 :=
    calc (∏ j ∈ range n, a j) * a n ≤ 1 * a n := mul_le_mul_of_nonneg_right h1 (ha n).1
      _ < 1 := by rw [one_mul]; exact (ha n).2
  calc x 0 * ((∏ j ∈ range n, a j) * a n) < x 0 * 1 := mul_lt_mul_of_pos_left h2 hx0
    _ = x 0 := mul_one _

/-- **Decay of a scalar recursion with multipliers of size at most `ρ < 1`.** Let
`x a : ℕ → ℝ`
satisfy `x (k + 1) = a k * x k` for every `k`, and let `ρ < 1` satisfy `|a j| ≤ ρ` for every
`j`. Then `x k → 0` as `k → ∞`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Theorem 4.2 (i).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem tendsto_zero (hx : ∀ k, x (k + 1) = a k * x k) {ρ : ℝ} (ha : ∀ j, |a j| ≤ ρ)
    (hρ : ρ < 1) : Tendsto x atTop (𝓝 0) := by
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (ha 0)
  have hg : Tendsto (fun k => |x 0| * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_mul |x 0|
  exact squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact abs_le_abs_mul_pow hx ha k) hg

/-- **Summability of a scalar recursion with multipliers of size at most `ρ < 1`.** Let
`x a : ℕ → ℝ` satisfy `x (k + 1) = a k * x k` for every `k`, and let `ρ < 1` satisfy
`|a j| ≤ ρ` for every `j`. Then `x` is summable.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Theorem 4.2 (i).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem summable (hx : ∀ k, x (k + 1) = a k * x k) {ρ : ℝ} (ha : ∀ j, |a j| ≤ ρ)
    (hρ : ρ < 1) : Summable x := by
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (ha 0)
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ).mul_left |x 0|)
    (fun k => by rw [Real.norm_eq_abs]; exact abs_le_abs_mul_pow hx ha k)

/-- **Partial sums of a scalar recursion with multipliers of size at most `ρ < 1`.** Let
`x a : ℕ → ℝ` satisfy `x (k + 1) = a k * x k` for every `k`, and let `ρ < 1` satisfy
`|a j| ≤ ρ` for every `j`. Then, for every `k`, `∑ j ∈ range k, |x j| ≤ |x 0| / (1 - ρ)`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Theorem 4.2 (i).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem sum_range_abs_le (hx : ∀ k, x (k + 1) = a k * x k) {ρ : ℝ} (ha : ∀ j, |a j| ≤ ρ)
    (hρ : ρ < 1) (k : ℕ) : ∑ j ∈ range k, |x j| ≤ |x 0| / (1 - ρ) := by
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (ha 0)
  have hgeom : ∑ j ∈ range k, ρ ^ j ≤ (1 - ρ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hρ0 hρ]
    exact (summable_geometric_of_lt_one hρ0 hρ).sum_le_tsum _ (fun j _ => pow_nonneg hρ0 j)
  calc ∑ j ∈ range k, |x j| ≤ ∑ j ∈ range k, |x 0| * ρ ^ j :=
        sum_le_sum fun j _ => abs_le_abs_mul_pow hx ha j
    _ = |x 0| * ∑ j ∈ range k, ρ ^ j := by rw [mul_sum]
    _ ≤ |x 0| * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left hgeom (abs_nonneg _)
    _ = |x 0| / (1 - ρ) := (div_eq_mul_inv _ _).symm

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M : ℕ → Ω → ℝ} {m : ℝ}

/-- **Mean of a product of independent random multipliers.** Let `μ` be a probability measure
on `Ω` and let `M : ℕ → Ω → ℝ` be measurable random variables that are mutually independent
under `μ` and share the mean `m`, that is, `∫ ω, M j ω ∂μ = m` for every `j`. Then, for every
`k`, `∫ ω, ∏ j ∈ range k, M j ω ∂μ = m ^ k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 5.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem integral_prod_range_eq_pow (hM : iIndepFun M μ) (hmeas : ∀ j, Measurable (M j))
    (hmean : ∀ j, ∫ ω, M j ω ∂μ = m) (k : ℕ) : ∫ ω, ∏ j ∈ range k, M j ω ∂μ = m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hind := hM.indepFun_prod_range_succ hmeas k
    have hP : AEStronglyMeasurable (∏ j ∈ range k, M j) μ := by
      have hfun : (∏ j ∈ range k, M j) = fun ω => ∏ j ∈ range k, M j ω := by
        funext ω
        exact Finset.prod_apply ω _ _
      rw [hfun]
      exact (Finset.measurable_prod _ fun j _ => hmeas j).aestronglyMeasurable
    have hsplit : (fun ω => ∏ j ∈ range (k + 1), M j ω) =
        fun ω => (∏ j ∈ range k, M j) ω * M k ω := by
      funext ω
      rw [prod_range_succ, Finset.prod_apply]
    rw [hsplit, hind.integral_fun_mul_eq_mul_integral hP (hmeas k).aestronglyMeasurable]
    simp only [Finset.prod_apply]
    rw [ih, hmean, pow_succ]

/-- **Mean of a scalar recursion with independent random multipliers.** Let `μ` be a
probability measure on `Ω`, let `M : ℕ → Ω → ℝ` be measurable random variables that are
mutually independent under `μ` and share the mean `m`, and let `X : ℕ → Ω → ℝ` satisfy
`X 0 ω = c` and `X (k + 1) ω = M k ω * X k ω` for every `ω` and `k`. Then, for every `k`,
`∫ ω, X k ω ∂μ = c * m ^ k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Lemma 5.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem integral_eq_mul_pow (hM : iIndepFun M μ) (hmeas : ∀ j, Measurable (M j))
    (hmean : ∀ j, ∫ ω, M j ω ∂μ = m) {X : ℕ → Ω → ℝ} {c : ℝ} (hX0 : ∀ ω, X 0 ω = c)
    (hX : ∀ k ω, X (k + 1) ω = M k ω * X k ω) (k : ℕ) : ∫ ω, X k ω ∂μ = c * m ^ k := by
  have h : (fun ω => X k ω) = fun ω => c * ∏ j ∈ range k, M j ω := by
    funext ω
    rw [eq_mul_prod_range (x := fun n => X n ω) (a := fun n => M n ω) (fun n => hX n ω) k, hX0]
  rw [h, integral_const_mul, integral_prod_range_eq_pow hM hmeas hmean]

end Random

end MathlibExt.Analysis.ODE.TimeVaryingScalarRecursion
