/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.Probability.Statistics.Sequential.Ville

/-!
# Time-uniform linear boundaries for sums with conditionally sub-Gaussian increments

Let `ℱ` be a filtration indexed by `ℕ` and `X 1, X 2, …` real random variables, strongly adapted
to `ℱ`, such that each `X (i + 1)` is conditionally sub-Gaussian given `ℱ i` with variance proxy
`c` (Mathlib's `ProbabilityTheory.HasCondSubgaussianMGF`). Write `S n = X 1 + ⋯ + X n`.

## Main statements

* `ProbabilityTheory.hasSubgaussianMGF_sum_range_add_one_of_hasCondSubgaussianMGF`: `S n` has a
  sub-Gaussian moment-generating function with parameter `n c`.
* `ProbabilityTheory.supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF`: for every real
  `t`, the process `n ↦ exp (t S n - c t² n / 2)` is a supermartingale.
* `ProbabilityTheory.measureReal_exists_le_sum_of_hasCondSubgaussianMGF`: for `t > 0` and
  `α > 0`, the probability that `t c n / 2 + log (1 / α) / t ≤ S n` for some `n` is at most `α`.
* `ProbabilityTheory.measureReal_exists_le_abs_sum_of_hasCondSubgaussianMGF`: the two-sided
  form, with `|S n|` and `log (2 / α)`.

## References

* S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
  nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080,
  DOI 10.1214/20-AOS1991; arXiv:1810.08240v9 (2022), DOI 10.48550/arXiv.1810.08240.
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {c : ℝ≥0}

/-- **Partial sums of conditionally sub-Gaussian increments are sub-Gaussian.** Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure, and let $X_0, X_1, \dots$ be real random variables with each $X_n$ strongly
$\mathcal F_n$-measurable. Suppose that for every $i$, $X_{i+1}$ is conditionally sub-Gaussian
given $\mathcal F_i$ with variance proxy $c \ge 0$: $e^{s X_{i+1}}$ is integrable and
$\mathbb E[e^{s X_{i+1}} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost surely, for every
real $s$. Then for every $n$, $S_n = X_1 + \dots + X_n$ ($S_0 = 0$) has a sub-Gaussian
moment-generating function with parameter $n c$: $e^{s S_n}$ is integrable and
$\mathbb E[e^{s S_n}] \le e^{n c s^2 / 2}$ for every real $s$. The variable $X_0$
plays no role beyond its measurability.

Source: derived here. -/
theorem hasSubgaussianMGF_sum_range_add_one_of_hasCondSubgaussianMGF
    (hX : StronglyAdapted ℱ X)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) c μ) (n : ℕ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, X (i + 1) ω) (n * c) μ := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
    exact HasSubgaussianMGF.fun_zero
  | succ n ih =>
    have hmeas : Measurable[ℱ n] (fun ω ↦ ∑ i ∈ Finset.range n, X (i + 1) ω) :=
      Finset.measurable_fun_sum _ fun i hi ↦
        ((hX (i + 1)).mono (ℱ.mono (by simp only [Finset.mem_range] at hi; omega))).measurable
    have h := HasSubgaussianMGF.add_of_hasCondSubgaussianMGF (ℱ.le n)
      (HasSubgaussianMGF.trim (ℱ.le n) hmeas ih) (hsubG n)
    have hfun : (fun ω ↦ ∑ i ∈ Finset.range (n + 1), X (i + 1) ω)
        = (fun ω ↦ ∑ i ∈ Finset.range n, X (i + 1) ω) + X (n + 1) := by
      funext ω
      simp [Finset.sum_range_succ]
    have hc : ((n + 1 : ℕ) : ℝ≥0) * c = n * c + c := by push_cast; ring
    rw [hfun, hc]
    exact h

/-- **Exponential supermartingale for conditionally sub-Gaussian increments.** Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure, and let $X_0, X_1, \dots$ be real random variables with each $X_n$ strongly
$\mathcal F_n$-measurable. Suppose that for every $i$, $X_{i+1}$ is conditionally sub-Gaussian
given $\mathcal F_i$ with variance proxy $c \ge 0$: $e^{s X_{i+1}}$ is integrable and
$\mathbb E[e^{s X_{i+1}} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost surely, for every
real $s$. Let $S_n = X_1 + \dots + X_n$ ($S_0 = 0$). Then for every real $\lambda$ the
process

$$M_n = \exp\left(\lambda S_n - \frac{c \lambda^2 n}{2}\right)$$

is a supermartingale with respect to $(\mathcal F_n)$. The variable $X_0$ plays no role beyond its
measurability.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf,
Section 2, the paragraph after Definition 1, p. 1059 (states that
$\exp\{\lambda S_t - \psi(\lambda) V_t\}$ is a supermartingale for every real $\lambda$ when
$\mathbb E_{t-1} e^{\lambda (X_t - \mathbb E_{t-1} X_t)} \le e^{\psi(\lambda) \sigma_t^2}$ for all
$t \ge 1$ and real $\lambda$, with $S_t = \sum_{i=1}^{t} (X_i - \mathbb E_{i-1} X_i)$ and
$V_t = \sum_{i=1}^{t} \sigma_i^2$); here $\psi(\lambda) = \lambda^2/2$ and $\sigma_t^2 = c$. -/
theorem supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF
    (hX : StronglyAdapted ℱ X)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) c μ) (t : ℝ) :
    Supermartingale
      (fun n ω ↦ exp (t * ∑ i ∈ Finset.range n, X (i + 1) ω - c * t ^ 2 * n / 2)) ℱ μ := by
  have hSsm : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ ∑ i ∈ Finset.range n, X (i + 1) ω) :=
    fun n ↦ Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      (hX (i + 1)).mono (ℱ.mono (by simp only [Finset.mem_range] at hi; omega))
  have hadp : StronglyAdapted ℱ
      (fun n ω ↦ exp (t * ∑ i ∈ Finset.range n, X (i + 1) ω - c * t ^ 2 * n / 2)) :=
    fun n ↦ (((hSsm n).measurable.const_mul t).sub_const _).exp.stronglyMeasurable
  have hint : ∀ n, Integrable
      (fun ω ↦ exp (t * ∑ i ∈ Finset.range n, X (i + 1) ω - c * t ^ 2 * n / 2)) μ := by
    intro n
    have h := ((hasSubgaussianMGF_sum_range_add_one_of_hasCondSubgaussianMGF hX hsubG
      n).integrable_exp_mul t).mul_const (exp (-(c * t ^ 2 * n / 2)))
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [sub_eq_add_neg, exp_add]
  refine supermartingale_nat hadp hint fun n ↦ ?_
  set f : Ω → ℝ := fun ω ↦
    exp (t * ∑ i ∈ Finset.range n, X (i + 1) ω - c * t ^ 2 * n / 2) * exp (-(c * t ^ 2 / 2))
    with hf
  set g : Ω → ℝ := fun ω ↦ exp (t * X (n + 1) ω) with hg
  have hfg : (fun ω ↦ exp (t * ∑ i ∈ Finset.range (n + 1), X (i + 1) ω
      - c * t ^ 2 * ((n + 1 : ℕ) : ℝ) / 2)) = f * g := by
    funext ω
    simp only [f, g, Pi.mul_apply, Finset.sum_range_succ, ← exp_add]
    congr 1
    push_cast
    ring
  have hfsm : StronglyMeasurable[ℱ n] f := ((hadp n).measurable.mul_const _).stronglyMeasurable
  have hgint : Integrable g μ := (hsubG n).integrable_exp_mul t
  have hpull := condExp_mul_of_stronglyMeasurable_left hfsm (hfg ▸ hint (n + 1)) hgint
  rw [hfg]
  filter_upwards [hpull, (hsubG n).ae_condExp_le t] with ω h1 h2
  rw [h1, Pi.mul_apply]
  have hf0 : 0 ≤ f ω := (mul_pos (exp_pos _) (exp_pos _)).le
  calc f ω * μ[g | ℱ n] ω ≤ f ω * exp (c * t ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 hf0
    _ = exp (t * ∑ i ∈ Finset.range n, X (i + 1) ω - c * t ^ 2 * n / 2) := by
      simp only [f, mul_assoc, ← exp_add]
      congr 1
      ring

/-- **Time-uniform linear boundary for conditionally sub-Gaussian increments.** Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure $P$, and let $X_0, X_1, \dots$ be real random variables with each $X_n$ strongly
$\mathcal F_n$-measurable. Suppose that for every $i$, $X_{i+1}$ is conditionally sub-Gaussian
given $\mathcal F_i$ with variance proxy $c \ge 0$: $e^{s X_{i+1}}$ is integrable and
$\mathbb E[e^{s X_{i+1}} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost surely, for every
real $s$. Let $S_n = X_1 + \dots + X_n$ ($S_0 = 0$). Then for every $\lambda > 0$ and every
$\alpha > 0$,

$$P\left(\exists n \in \mathbb N,\ \frac{\lambda c n}{2} + \frac{\log(1/\alpha)}{\lambda} \le S_n
\right) \le \alpha.$$

The variable $X_0$ plays no role beyond its measurability.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf,
Section 2, Lemma 1, equation (2.5), p. 1061, with Definition 2, equation (2.4), p. 1060 (states that
$u(v) = \log(l_0/\alpha)/\lambda + \psi(\lambda) v/\lambda$ is a sub-$\psi$ uniform boundary with
crossing probability $\alpha$, that is $P(\exists t \ge 1 : S_t \ge u(V_t)) \le \alpha$, for
$\lambda \in [0, \lambda_{\max})$ and $\alpha \in (0, 1)$); here $\psi(\lambda) = \lambda^2/2$,
$l_0 = 1$ and $V_t = c t$. -/
theorem measureReal_exists_le_sum_of_hasCondSubgaussianMGF
    (hX : StronglyAdapted ℱ X)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) c μ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n : ℕ, t * c * n / 2 + log (1 / α) / t ≤ ∑ i ∈ Finset.range n, X (i + 1) ω}
      ≤ α := by
  have hsup := supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF hX hsubG t
  have hV := hsup.ville_maximal_ineq (fun _ _ ↦ (exp_pos _).le) (one_div_pos.2 hα)
  have h0 : ∫ ω, exp (t * ∑ i ∈ Finset.range 0, X (i + 1) ω - c * t ^ 2 * ((0 : ℕ) : ℝ) / 2) ∂μ
      = 1 := by
    simp
  rw [h0] at hV
  have hsub : {ω | ∃ n : ℕ, t * c * n / 2 + log (1 / α) / t ≤ ∑ i ∈ Finset.range n, X (i + 1) ω}
      ⊆ {ω | ∃ n : ℕ, 1 / α
        ≤ exp (t * ∑ i ∈ Finset.range n, X (i + 1) ω - c * t ^ 2 * n / 2)} := by
    rintro ω ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← log_le_iff_le_exp (one_div_pos.2 hα)]
    have h1 : log (1 / α) / t ≤ ∑ i ∈ Finset.range n, X (i + 1) ω - t * c * n / 2 := by
      linarith
    rw [div_le_iff₀ ht] at h1
    nlinarith
  have hP : μ.real {ω | ∃ n : ℕ, 1 / α
      ≤ exp (t * ∑ i ∈ Finset.range n, X (i + 1) ω - c * t ^ 2 * n / 2)} ≤ α := by
    have h1 := (le_div_iff₀' (one_div_pos.2 hα)).2 hV
    rwa [one_div_one_div] at h1
  exact (measureReal_mono hsub).trans hP

/-- **Two-sided time-uniform linear boundary for conditionally sub-Gaussian increments.** Let
$(\mathcal F_n)_{n \in \mathbb N}$ be a filtration on a standard Borel space with a probability
measure $P$, and let $X_0, X_1, \dots$ be real random variables with each $X_n$ strongly
$\mathcal F_n$-measurable. Suppose that for every $i$, $X_{i+1}$ is conditionally sub-Gaussian
given $\mathcal F_i$ with variance proxy $c \ge 0$: $e^{s X_{i+1}}$ is integrable and
$\mathbb E[e^{s X_{i+1}} \mid \mathcal F_i] \le e^{c s^2 / 2}$ almost surely, for every
real $s$. Let $S_n = X_1 + \dots + X_n$ ($S_0 = 0$). Then for every $\lambda > 0$ and every
$\alpha > 0$,

$$P\left(\exists n \in \mathbb N,\ \frac{\lambda c n}{2} + \frac{\log(2/\alpha)}{\lambda} \le
|S_n|\right) \le \alpha.$$

The variable $X_0$ plays no role beyond its measurability.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080, DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf,
Section 2, Lemma 1, equation (2.5), p. 1061 (states the one-sided bound for sub-$\psi$ processes,
and in Section 2 that upper and lower bounds combine by a union bound into a two-sided one,
p. 1059); the source does not state this two-sided boundary. -/
theorem measureReal_exists_le_abs_sum_of_hasCondSubgaussianMGF
    (hX : StronglyAdapted ℱ X)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) c μ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n : ℕ, t * c * n / 2 + log (2 / α) / t ≤ |∑ i ∈ Finset.range n, X (i + 1) ω|}
      ≤ α := by
  have hα2 : 0 < α / 2 := by positivity
  have hlog : log (1 / (α / 2)) = log (2 / α) := by
    congr 1
    field_simp
  have hpos := measureReal_exists_le_sum_of_hasCondSubgaussianMGF hX hsubG ht hα2
  have hneg := measureReal_exists_le_sum_of_hasCondSubgaussianMGF (X := -X) hX.neg
    (fun i ↦ Kernel.HasSubgaussianMGF.neg (hsubG i)) ht hα2
  rw [hlog] at hpos hneg
  have hsub : {ω | ∃ n : ℕ, t * c * n / 2 + log (2 / α) / t ≤ |∑ i ∈ Finset.range n, X (i + 1) ω|}
      ⊆ {ω | ∃ n : ℕ, t * c * n / 2 + log (2 / α) / t ≤ ∑ i ∈ Finset.range n, X (i + 1) ω}
        ∪ {ω | ∃ n : ℕ, t * c * n / 2 + log (2 / α) / t
          ≤ ∑ i ∈ Finset.range n, (-X) (i + 1) ω} := by
    rintro ω ⟨n, hn⟩
    rcases le_abs.1 hn with h | h
    · exact Or.inl ⟨n, h⟩
    · refine Or.inr ⟨n, ?_⟩
      simpa [Finset.sum_neg_distrib] using h
  calc μ.real {ω | ∃ n : ℕ, t * c * n / 2 + log (2 / α) / t ≤ |∑ i ∈ Finset.range n, X (i + 1) ω|}
      ≤ μ.real ({ω | ∃ n : ℕ, t * c * n / 2 + log (2 / α) / t
          ≤ ∑ i ∈ Finset.range n, X (i + 1) ω}
        ∪ {ω | ∃ n : ℕ, t * c * n / 2 + log (2 / α) / t
          ≤ ∑ i ∈ Finset.range n, (-X) (i + 1) ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ n : ℕ, t * c * n / 2 + log (2 / α) / t
          ≤ ∑ i ∈ Finset.range n, X (i + 1) ω}
        + μ.real {ω | ∃ n : ℕ, t * c * n / 2 + log (2 / α) / t
          ≤ ∑ i ∈ Finset.range n, (-X) (i + 1) ω} := measureReal_union_le _ _
    _ ≤ α / 2 + α / 2 := add_le_add hpos hneg
    _ = α := add_halves α

end ProbabilityTheory
