/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Sequential.ExponentialMixture
public import MathlibExt.Probability.Statistics.Sequential.NormalMixtureIntegral
public import MathlibExt.Probability.Statistics.Sequential.Ville
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The two-sided normal mixture boundary and its confidence sequence

For a precision `ρ > 0` and a level `α > 0`, the two-sided normal mixture boundary is
`u(v) = √((v + ρ) log ((v + ρ) / (ρ α²)))`. A value `s` reaches it at intrinsic time `v ≥ 0`,
`u(v) ≤ |s|`, exactly when the normal mixture of exponential tilts at `(s, v)` reaches `1 / α`.
For partial sums `S_n` of conditionally `1`-sub-Gaussian increments, Ville's maximal inequality
applied to the mixture supermartingale of `ExponentialMixture` bounds the probability that some
`|S_n|`, `n ≥ 1`, reaches `u(n)` by `α`. For a common conditional mean `m`, the open intervals of
half-width `u(n) / n` around the sample means contain `m` at all times `n ≥ 1` simultaneously with
probability at least `1 - α`, and their width `2 u(n) / n` tends to `0`.

## Main results

* `ProbabilityTheory.normalMixtureBoundary`: the boundary `u`.
* `ProbabilityTheory.inv_le_normalMixture_iff`: the crossing equivalence.
* `ProbabilityTheory.normalMixtureBoundary_pos`: `u(v) > 0` for `0 < α < 1`.
* `ProbabilityTheory.tendsto_two_mul_normalMixtureBoundary_div`: `2 u(n) / n → 0`.
* `ProbabilityTheory.measureReal_exists_normalMixtureBoundary_le_abs_sum_le`: the crossing
  probability `P(∃ n ≥ 1, |S_n| ≥ u(n)) ≤ α`.
* `ProbabilityTheory.normalMixtureInterval`: the interval of half-width `u(n) / n` around the
  sample mean.
* `ProbabilityTheory.le_measureReal_forall_mem_normalMixtureInterval`: simultaneous coverage.
* `ProbabilityTheory.diam_normalMixtureInterval`,
  `ProbabilityTheory.tendsto_diam_normalMixtureInterval`: the diameter of the interval is
  `2 u(n) / n`, and it tends to `0`.
-/
@[expose] public section

open MeasureTheory Real Filter
open scoped NNReal Topology

namespace ProbabilityTheory

/-- **Two-sided normal mixture boundary.** For a real number $\rho \ge 0$ (the precision) and
real numbers $\alpha$ (the level) and $v$ (the intrinsic time), the real number

$$u(v) = \sqrt{(v + \rho) \log \frac{v + \rho}{\rho \alpha^2}},$$

where $\log$ is the natural logarithm with $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$,
$x / 0 = 0$, and $\sqrt{x} = 0$ for $x \le 0$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, The Annals of Statistics 49(2) (2021), 1055–1080,
DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf:
§3.2, Eq. (3.7), p. 1065 (states this boundary for the constant $l_0$ of Definition 1,
p. 1059, the level $\alpha \in (0, 1)$ of Lemma 2, p. 1064, and the tuning parameter
$\rho > 0$); here $l_0 = 1$, and the definition is total, with the conventions above. -/
noncomputable def normalMixtureBoundary (ρ : ℝ≥0) (α v : ℝ) : ℝ :=
  √((v + ρ) * log ((v + ρ) / (ρ * α ^ 2)))

/-- **Crossing the normal mixture boundary.** For real numbers $\rho > 0$, $\alpha > 0$, $v \ge 0$
and $s$, let $u(v) = \sqrt{(v + \rho) \log ((v + \rho) / (\rho \alpha^2))}$. Then

$$\frac{1}{\alpha} \le \sqrt{\frac{\rho}{v + \rho}} \exp\left(\frac{s^2}{2 (v + \rho)}\right)$$

holds if and only if $u(v) \le |s|$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, The Annals of Statistics 49(2) (2021), 1055–1080,
DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf:
§3.2, Lemma 2 and Eq. (3.6), pp. 1064–1065, and Eq. (3.7), p. 1065 (define the mixture
boundary through the level $l_0 / \alpha$ of the mixture $m(s, v)$, and state the closed form
(3.7) of the two-sided normal mixture boundary); the source does not state this equivalence. -/
theorem inv_le_normalMixture_iff {ρ : ℝ≥0} (hρ : 0 < ρ) {α : ℝ} (hα : 0 < α) {v : ℝ}
    (hv : 0 ≤ v) (s : ℝ) :
    α⁻¹ ≤ √(ρ / (v + ρ)) * exp (s ^ 2 / (2 * (v + ρ))) ↔ normalMixtureBoundary ρ α v ≤ |s| := by
  have hρr : (0 : ℝ) < ρ := NNReal.coe_pos.2 hρ
  have hc : 0 < v + ρ := by positivity
  have hA : 0 < √(ρ / (v + ρ)) := Real.sqrt_pos.2 (by positivity)
  have hk : (ρ : ℝ) * α ^ 2 ≠ 0 := by positivity
  have hkey : log (√(ρ / (v + ρ)) * exp (s ^ 2 / (2 * (v + ρ)))) - log α⁻¹ =
      (s ^ 2 - (v + ρ) * log ((v + ρ) / (ρ * α ^ 2))) / (2 * (v + ρ)) := by
    rw [log_mul hA.ne' (exp_pos _).ne', log_exp, log_sqrt (by positivity), log_inv,
      log_div hρr.ne' hc.ne', log_div hc.ne' hk, log_mul hρr.ne' (by positivity), log_pow]
    push_cast
    field_simp
    ring
  rw [normalMixtureBoundary, Real.sqrt_le_left (abs_nonneg s), sq_abs,
    ← log_le_log_iff (inv_pos.2 hα) (mul_pos hA (exp_pos _)), ← sub_nonneg, hkey,
    le_div_iff₀ (by positivity), zero_mul, sub_nonneg]

/-- **The normal mixture boundary is positive below level one.** For real numbers $\rho > 0$,
$\alpha \in (0, 1)$ and $v \ge 0$, the boundary
$u(v) = \sqrt{(v + \rho) \log ((v + \rho) / (\rho \alpha^2))}$ satisfies $u(v) > 0$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, The Annals of Statistics 49(2) (2021), 1055–1080,
DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf:
§3.2, Lemma 2, p. 1064, and Eq. (3.7), p. 1065 (state the level $\alpha \in (0, 1)$ and the
boundary (3.7)); the source does not state this inequality. -/
theorem normalMixtureBoundary_pos {ρ : ℝ≥0} (hρ : 0 < ρ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {v : ℝ} (hv : 0 ≤ v) : 0 < normalMixtureBoundary ρ α v := by
  have hρr : (0 : ℝ) < ρ := NNReal.coe_pos.2 hρ
  have hc : 0 < v + ρ := by positivity
  have hα2 : α ^ 2 < 1 := by nlinarith
  rw [normalMixtureBoundary, Real.sqrt_pos]
  refine mul_pos hc (log_pos ?_)
  rw [one_lt_div (by positivity)]
  nlinarith

/-- **The width of the normal mixture confidence interval tends to zero.** For real numbers
$\rho > 0$ and $\alpha > 0$, let $u(v) = \sqrt{(v + \rho) \log ((v + \rho) / (\rho \alpha^2))}$.
Then

$$\lim_{n \to \infty} \frac{2 u(n)}{n} = 0$$

over the natural numbers $n$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, The Annals of Statistics 49(2) (2021), 1055–1080,
DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf:
the abstract, p. 1055 (states confidence sequences whose widths go to zero), and §3.2,
p. 1065 (states the growth rate of the boundary (3.7) as $v \to \infty$); the source does not
state this limit. -/
theorem tendsto_two_mul_normalMixtureBoundary_div {ρ : ℝ≥0} (hρ : 0 < ρ) {α : ℝ}
    (hα : 0 < α) :
    Tendsto (fun n : ℕ => 2 * normalMixtureBoundary ρ α n / n) atTop (𝓝 0) := by
  have hρr : (0 : ℝ) < ρ := NNReal.coe_pos.2 hρ
  have hk : 0 < (ρ : ℝ) * α ^ 2 := by positivity
  set f : ℝ → ℝ := fun x => (x + ρ) * log ((x + ρ) / (ρ * α ^ 2)) / x ^ 2 with hf
  have hy : Tendsto (fun x : ℝ => x + ρ) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => log (x + ρ) / (x + ρ)) atTop (𝓝 0) := h1.comp hy
  have h3 : Tendsto (fun x : ℝ => log (ρ * α ^ 2) / (x + ρ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hy
  have h4 : Tendsto (fun x : ℝ => (1 + ρ / x) ^ 2) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => (ρ : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h' := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add h).pow 2
    simpa using h'
  have h5 : Tendsto f atTop (𝓝 0) := by
    have h := h4.mul (h2.sub h3)
    rw [sub_self, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : 0 < x + ρ := by positivity
    have hx0 : x ≠ 0 := hx.ne'
    have hx0' : x + ρ ≠ 0 := hx'.ne'
    simp only [hf]
    rw [log_div hx0' hk.ne']
    field_simp
  have h6 : Tendsto (fun n : ℕ => 2 * √(f n)) atTop (𝓝 0) := by
    have h := ((h5.comp tendsto_natCast_atTop_atTop).sqrt).const_mul 2
    simpa using h
  refine h6.congr fun n => ?_
  simp only [hf, normalMixtureBoundary]
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (Nat.cast_nonneg n), mul_div_assoc]

/-! ### Crossing probability and the confidence sequence -/

section Coverage

variable {Ω : Type*} {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

/-- **Two-sided normal mixture boundary crossing probability.** Let $(\mathcal{F}_i)_{i \ge 0}$
be a filtration on a standard Borel probability space and $(X_i)_{i \ge 0}$ real random variables
with each $X_i$ measurable with respect to $\mathcal{F}_i$. Assume each $X_{i+1}$ is
conditionally $1$-sub-Gaussian given $\mathcal{F}_i$: $\exp(t X_{i+1})$ is integrable for every
real $t$, and almost surely the regular conditional distribution of $X_{i+1}$ given
$\mathcal{F}_i$ has moment generating function at most $\exp(t^2 / 2)$ at every real $t$. Let
$S_n = X_1 + \dots + X_n$. For real numbers $\rho > 0$ and $\alpha > 0$, let
$u(v) = \sqrt{(v + \rho) \log ((v + \rho) / (\rho \alpha^2))}$. Then

$$\mathbb{P}(\exists n \ge 1,\ |S_n| \ge u(n)) \le \alpha.$$

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, The Annals of Statistics 49(2) (2021), 1055–1080,
DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf:
Definition 1 and Eqs. (2.2)–(2.3), p. 1059, Definition 2 and Eq. (2.4), p. 1060, and §3.2,
Lemma 2 and Eq. (3.6), pp. 1064–1065, and Eq. (3.7), p. 1065 (state that, for
$\alpha \in (0, 1)$ and processes satisfying the sub-$\psi$ condition of Definition 1, the
mixture boundary is a uniform boundary with crossing probability $\alpha$,
$\mathbb{P}(\exists t \ge 1 : S_t \ge u(V_t)) \le \alpha$, that mixing over $\lambda \in \mathbb{R}$
gives a two-sided bound directly, and the closed form (3.7) of the two-sided normal mixture
boundary); proved here for sums of conditionally $1$-sub-Gaussian increments, with $V_n = n$,
$l_0 = 1$ and every $\alpha > 0$. -/
theorem measureReal_exists_normalMixtureBoundary_le_abs_sum_le (hX : StronglyAdapted ℱ X)
    (hSG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ) {ρ : ℝ≥0} (hρ : 0 < ρ)
    {α : ℝ} (hα : 0 < α) :
    μ.real {ω | ∃ n : ℕ, 1 ≤ n ∧
      normalMixtureBoundary ρ α n ≤ |∑ i ∈ Finset.range n, X (i + 1) ω|} ≤ α := by
  set M : ℕ → Ω → ℝ := fun n ω ↦
    expTiltMixture (gaussianReal 0 ρ⁻¹) n (∑ i ∈ Finset.range n, X (i + 1) ω) with hM
  have hsup : Supermartingale M ℱ μ := supermartingale_expTiltMixture _ hX hSG
  have hnonneg : 0 ≤ M := fun n ω ↦ expTiltMixture_nonneg _ _ _
  have hM0 : ∫ ω, M 0 ω ∂μ = 1 := by simp [hM]
  have hV := hsup.ville_maximal_ineq hnonneg (inv_pos.2 hα)
  rw [hM0, inv_mul_le_iff₀ hα, mul_one] at hV
  refine (measureReal_mono ?_).trans hV
  rintro ω ⟨n, -, hn⟩
  refine ⟨n, ?_⟩
  simp only [hM, expTiltMixture]
  rw [integral_exp_mul_sub_sq_mul_div_two_gaussianReal hρ (Nat.cast_nonneg n)]
  exact (inv_le_normalMixture_iff hρ hα (Nat.cast_nonneg n) _).2 hn

/-- **Normal mixture confidence interval.** For a real number $\rho \ge 0$, a real number
$\alpha$, a sequence of real numbers $x = (x_i)_{i \ge 0}$ and a natural number $n$, the open
interval of half-width $u(n) / n$ around the sample mean $\bar{x}_n = (x_1 + \dots + x_n) / n$,

$$I_n = \left(\bar{x}_n - \frac{u(n)}{n}, \bar{x}_n + \frac{u(n)}{n}\right),$$

where $u(v) = \sqrt{(v + \rho) \log ((v + \rho) / (\rho \alpha^2))}$. The value $x_0$ is not
used. For $n = 0$ the interval is empty, as $x / 0 = 0$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, The Annals of Statistics 49(2) (2021), 1055–1080,
DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf:
Eq. (2.1), p. 1058, and the text after it, p. 1059 (state the lower confidence sequence of
radius $t^{-1} u_\alpha(V_t)$ below $\bar{X}_t$ given by a uniform boundary $u_\alpha$, and
two-sided sequences from bounds on both tails), and §3.2, Eq. (3.7), p. 1065 (states the
two-sided normal mixture boundary); the source does not state this interval. -/
noncomputable def normalMixtureInterval (ρ : ℝ≥0) (α : ℝ) (x : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  Set.Ioo ((∑ i ∈ Finset.range n, x (i + 1)) / n - normalMixtureBoundary ρ α n / n)
    ((∑ i ∈ Finset.range n, x (i + 1)) / n + normalMixtureBoundary ρ α n / n)

/-- **Normal mixture confidence sequence for a common conditional mean.** Let
$(\mathcal{F}_i)_{i \ge 0}$ be a filtration on a standard Borel probability space,
$(X_i)_{i \ge 0}$ real random variables with each $X_i$ measurable with respect to
$\mathcal{F}_i$, and $m$ a real number. Assume each $X_{i+1} - m$ is conditionally
$1$-sub-Gaussian given $\mathcal{F}_i$: $\exp(t (X_{i+1} - m))$ is integrable for every real $t$,
and almost surely the regular conditional distribution of $X_{i+1} - m$ given $\mathcal{F}_i$ has
moment generating function at most $\exp(t^2 / 2)$ at every real $t$; in particular $m$ is the
conditional mean of each $X_{i+1}$. For real numbers
$\rho > 0$ and $\alpha > 0$, let $u(v) = \sqrt{(v + \rho) \log ((v + \rho) / (\rho \alpha^2))}$,
$\bar{X}_n = (X_1 + \dots + X_n) / n$ and $I_n = (\bar{X}_n - u(n) / n, \bar{X}_n + u(n) / n)$.
Then

$$\mathbb{P}(\forall n \ge 1,\ m \in I_n) \ge 1 - \alpha.$$

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, The Annals of Statistics 49(2) (2021), 1055–1080,
DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf:
Eq. (2.1), p. 1058, and the text after it, p. 1059 (state that a uniform boundary $u_\alpha$
gives $\mathbb{P}(\forall t \ge 1 : \bar{X}_t - t^{-1} u_\alpha(V_t) \le \mu_t) \ge 1 - \alpha$,
and two-sided sequences from bounds on both tails), and §3.2, Lemma 2 and Eq. (3.6),
pp. 1064–1065, and Eq. (3.7), p. 1065 (state that the mixture boundary has crossing probability
$\alpha$, for $\alpha \in (0, 1)$, and the closed form (3.7) of the two-sided normal mixture
boundary); proved here for conditionally $1$-sub-Gaussian increments $X_{i+1} - m$, with
$V_n = n$, $l_0 = 1$, every $\alpha > 0$ and the open interval. -/
theorem le_measureReal_forall_mem_normalMixtureInterval (m : ℝ) (hX : StronglyAdapted ℱ X)
    (hSG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (fun ω ↦ X (i + 1) ω - m) 1 μ)
    {ρ : ℝ≥0} (hρ : 0 < ρ) {α : ℝ} (hα : 0 < α) :
    1 - α ≤ μ.real {ω | ∀ n : ℕ, 1 ≤ n → m ∈ normalMixtureInterval ρ α (fun i ↦ X i ω) n} := by
  set Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - m with hY
  have hYad : StronglyAdapted ℱ Y := hX.sub (stronglyAdapted_const ℱ m)
  have hcross := measureReal_exists_normalMixtureBoundary_le_abs_sum_le hYad hSG hρ hα
  set A := {ω | ∃ n : ℕ, 1 ≤ n ∧
    normalMixtureBoundary ρ α n ≤ |∑ i ∈ Finset.range n, Y (i + 1) ω|} with hA
  have hsub : Aᶜ ⊆ {ω | ∀ n : ℕ, 1 ≤ n → m ∈ normalMixtureInterval ρ α (fun i ↦ X i ω) n} := by
    intro ω hω n hn
    have hlt : |∑ i ∈ Finset.range n, Y (i + 1) ω| < normalMixtureBoundary ρ α n :=
      not_le.1 fun h ↦ hω ⟨n, hn, h⟩
    have hsum : ∑ i ∈ Finset.range n, Y (i + 1) ω =
        (∑ i ∈ Finset.range n, X (i + 1) ω) - n * m := by
      simp [hY, Finset.sum_sub_distrib]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hsum] at hlt
    obtain ⟨hl, hr⟩ := abs_lt.1 hlt
    simp only [normalMixtureInterval, Set.mem_Ioo]
    rw [← sub_div, ← add_div, div_lt_iff₀ hn', lt_div_iff₀ hn']
    constructor <;> linarith
  have hunion : (1 : ℝ) ≤ μ.real A + μ.real Aᶜ := by
    calc (1 : ℝ) = μ.real (A ∪ Aᶜ) := by simp
      _ ≤ μ.real A + μ.real Aᶜ := measureReal_union_le _ _
  linarith [measureReal_mono hsub (μ := μ)]

/-- **Width of the normal mixture confidence interval.** For a real number $\rho \ge 0$, a real
number $\alpha$, a sequence of real numbers $x$ and a natural number $n$, the interval
$I_n = (\bar{x}_n - u(n) / n, \bar{x}_n + u(n) / n)$, with
$\bar{x}_n = (x_1 + \dots + x_n) / n$ and
$u(v) = \sqrt{(v + \rho) \log ((v + \rho) / (\rho \alpha^2))}$, has diameter $2 u(n) / n$
(for $n = 0$ both are $0$, as $x / 0 = 0$).

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, The Annals of Statistics 49(2) (2021), 1055–1080,
DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf:
Eq. (2.1), p. 1058, and the text after it, p. 1059 (state the confidence sequence of radius
$t^{-1} u_\alpha(V_t)$); the source does not state this diameter. -/
theorem diam_normalMixtureInterval (ρ : ℝ≥0) (α : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    Metric.diam (normalMixtureInterval ρ α x n) = 2 * normalMixtureBoundary ρ α n / n := by
  have hu : 0 ≤ normalMixtureBoundary ρ α n / n :=
    div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n)
  have hle : (∑ i ∈ Finset.range n, x (i + 1)) / n - normalMixtureBoundary ρ α n / n ≤
      (∑ i ∈ Finset.range n, x (i + 1)) / n + normalMixtureBoundary ρ α n / n := by
    linarith
  rw [normalMixtureInterval, Real.diam_Ioo hle]
  ring

/-- **The normal mixture confidence intervals shrink to points.** For real numbers $\rho > 0$
and $\alpha > 0$ and every sequence of real numbers $x$, the diameter of the interval
$I_n = (\bar{x}_n - u(n) / n, \bar{x}_n + u(n) / n)$, with
$\bar{x}_n = (x_1 + \dots + x_n) / n$ and
$u(v) = \sqrt{(v + \rho) \log ((v + \rho) / (\rho \alpha^2))}$, tends to $0$ as $n \to \infty$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, The Annals of Statistics 49(2) (2021), 1055–1080,
DOI 10.1214/20-AOS1991,
https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf:
the abstract, p. 1055 (states confidence sequences whose widths go to zero), and §3.2,
p. 1065 (states the growth rate of the boundary (3.7) as $v \to \infty$); the source does not
state this limit. -/
theorem tendsto_diam_normalMixtureInterval {ρ : ℝ≥0} (hρ : 0 < ρ) {α : ℝ} (hα : 0 < α)
    (x : ℕ → ℝ) :
    Tendsto (fun n : ℕ => Metric.diam (normalMixtureInterval ρ α x n)) atTop (𝓝 0) := by
  simpa only [diam_normalMixtureInterval] using tendsto_two_mul_normalMixtureBoundary_div hρ hα

end Coverage

end ProbabilityTheory
