/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Exponential mixtures of conditionally sub-Gaussian increments

For a probability measure `H` on `ℝ`, the exponential mixture
`expTiltMixture H v s = ∫ exp (λ s - λ² v / 2) dH(λ)`, evaluated at the partial sums
`S_n = X_1 + ⋯ + X_n` of increments that are conditionally `1`-sub-Gaussian given the past and at
`v = n`, is a nonnegative supermartingale that starts at `1`: the method of mixtures of
S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic
confidence sequences*, Ann. Statist. 49(2) (2021), Section 3.2, pp. 1064–1065, in the sub-Gaussian
case.

## Main definitions

* `expTiltMixture H v s`: the mixture `∫ exp (λ s - λ² v / 2) dH(λ)`.

## Main statements

* `expTiltMixture_nonneg`, `expTiltMixture_zero_zero`, `measurable_expTiltMixture`: the mixture is
  nonnegative, equals `1` at `v = s = 0` for a probability measure `H`, and is measurable in `s`.
* `supermartingale_expTiltMixture`: along the partial sums of conditionally `1`-sub-Gaussian
  increments, `n ↦ expTiltMixture H n (S_n)` is a supermartingale, for every probability
  measure `H` on `ℝ`.

## Conventions

The increments are `X (i + 1)`, `i : ℕ`, so that `S_n = ∑ i ∈ range n, X (i + 1)` and `S_0 = 0`;
the increment `X (i + 1)` is conditionally sub-Gaussian with respect to `ℱ i`
(`HasCondSubgaussianMGF`), and `X` is strongly adapted to `ℱ`. The value `X 0` is not used.

## References

* S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
  nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080,
  doi:10.1214/20-AOS1991, publisher's copy
  <https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf>:
  Definition 1, (2.2) and (2.3), p. 1059; Section 3.2 and Lemma 2, (3.6), pp. 1064–1065. Also
  arXiv:1810.08240v9, whose numbering differs.
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### The exponential mixture -/

/-- **Exponential mixture.** Let $H$ be a measure on $\mathbb R$ and let $v$ and $s$ be real
numbers. The exponential mixture of $H$ at $(v, s)$ is the Bochner integral

$$\int_{\mathbb R} \exp\left(\lambda s - \frac{\lambda^2 v}{2}\right) dH(\lambda),$$

which is $0$ when the integrand is not $H$-integrable.

This is the integral of the method of mixtures in the sub-Gaussian case
$\psi(\lambda) = \lambda^2 / 2$, mixing over all of $\mathbb R$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080,
doi:10.1214/20-AOS1991 (also arXiv:1810.08240v9, numbered differently), read in the
publisher's copy
<https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf>
whose numbering and pages are given: Section 3.2,
Lemma 2, the integral $m(s, v)$ in (3.6), p. 1064 (states it as
$\int \exp\{\lambda s - \psi(\lambda) v\}\, dF(\lambda)$ for a probability distribution $F$ on
$[0, \lambda_{\max})$ and a function $\psi$, and notes on p. 1065 that mixing over all of
$\mathbb R$ gives two-sided bounds); taken here with $\psi(\lambda) = \lambda^2 / 2$ and any
measure on $\mathbb R$. -/
noncomputable def expTiltMixture (H : Measure ℝ) (v s : ℝ) : ℝ :=
  ∫ t, exp (t * s - t ^ 2 * v / 2) ∂H

/-- **Exponential mixtures are nonnegative.** Let $H$ be a measure on $\mathbb R$ and let $v$ and
$s$ be real numbers. Then the exponential mixture of $H$ at $(v, s)$ (`expTiltMixture`) is
nonnegative:

$$\int_{\mathbb R} \exp\left(\lambda s - \frac{\lambda^2 v}{2}\right) dH(\lambda) \ge 0.$$

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080,
doi:10.1214/20-AOS1991 (also arXiv:1810.08240v9, numbered differently), read in the
publisher's copy
<https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf>
whose numbering and pages are given: Section 3.2,
Lemma 2, (3.6), p. 1064 (defines the mixture as an integral of exponentials against a probability
distribution); the source does not state its nonnegativity. -/
theorem expTiltMixture_nonneg (H : Measure ℝ) (v s : ℝ) : 0 ≤ expTiltMixture H v s :=
  integral_nonneg fun _ ↦ (exp_pos _).le

/-- **Exponential mixtures start at one.** Let $H$ be a probability measure on $\mathbb R$. Then the
exponential mixture of $H$ at $(v, s) = (0, 0)$ (`expTiltMixture`) is
$\int_{\mathbb R} 1 \, dH(\lambda) = 1$. Along partial sums $S_n$ with $S_0 = 0$ and time
$v = n$, the mixture process thus starts at $1$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080,
doi:10.1214/20-AOS1991 (also arXiv:1810.08240v9, numbered differently), read in the
publisher's copy
<https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf>
whose numbering and pages are given: Definition 1,
p. 1059 (takes $S_0 = V_0 = 0$), and Section 3.2, Lemma 2, (3.6), p. 1064 (the mixture against a
probability distribution); the source does not state the value at $(0, 0)$. -/
@[simp]
theorem expTiltMixture_zero_zero (H : Measure ℝ) [IsProbabilityMeasure H] :
    expTiltMixture H 0 0 = 1 := by
  simp [expTiltMixture]

/-- **Exponential mixtures are measurable in the sum.** Let $H$ be an s-finite measure on
$\mathbb R$ and let $v$ be a real number. Then the map
$s \mapsto \int_{\mathbb R} \exp(\lambda s - \lambda^2 v / 2)\, dH(\lambda)$ (`expTiltMixture`) is
Borel measurable on $\mathbb R$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080,
doi:10.1214/20-AOS1991 (also arXiv:1810.08240v9, numbered differently), read in the
publisher's copy
<https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf>
whose numbering and pages are given: Section 3.2,
Lemma 2, p. 1064 (requires the product measurability of the supermartingales $L_t$ in the mixing
parameter and the outcome); the source does not state the measurability of the mixture in $s$. -/
theorem measurable_expTiltMixture (H : Measure ℝ) [SFinite H] (v : ℝ) :
    Measurable (expTiltMixture H v) := by
  have hf : StronglyMeasurable fun p : ℝ × ℝ ↦ exp (p.2 * p.1 - p.2 ^ 2 * v / 2) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ exp (p.2 * p.1 - p.2 ^ 2 * v / 2)).stronglyMeasurable
  exact hf.integral_prod_right'.measurable

/- For `v > 0`, the integrand is at most `exp (s² / (2 v))`, uniformly in `t`. -/
private lemma exp_tilt_le (t s v : ℝ) (hv : 0 < v) :
    exp (t * s - t ^ 2 * v / 2) ≤ exp (s ^ 2 / (2 * v)) := by
  rw [exp_le_exp]
  have h : s ^ 2 / (2 * v) - (t * s - t ^ 2 * v / 2) = (s - t * v) ^ 2 / (2 * v) := by
    field_simp
    ring
  have : 0 ≤ (s - t * v) ^ 2 / (2 * v) := by positivity
  linarith

private lemma integrable_exp_tilt (H : Measure ℝ) [IsFiniteMeasure H] (s : ℝ) {v : ℝ}
    (hv : 0 < v) : Integrable (fun t ↦ exp (t * s - t ^ 2 * v / 2)) H := by
  refine Integrable.mono' (integrable_const (exp (s ^ 2 / (2 * v)))) ?_
    (ae_of_all _ fun t ↦ ?_)
  · exact (by fun_prop : Continuous fun t : ℝ ↦ exp (t * s - t ^ 2 * v / 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_tilt_le t s v hv

/-! ### The exponential process of the partial sums -/

section Supermartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

/- The exponential process `exp (t S_n - t² n / 2)` of the partial sums
`S_n = ∑ i ∈ range n, X (i + 1)`. -/
private noncomputable def expTiltProc (X : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  exp (t * (∑ i ∈ range n, X (i + 1) ω) - t ^ 2 * n / 2)

private lemma expTiltProc_pos (X : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    0 < expTiltProc X t n ω :=
  exp_pos _

private lemma expTiltProc_succ (X : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    expTiltProc X t (n + 1) ω =
      expTiltProc X t n ω * exp (-(t ^ 2 / 2)) * exp (t * X (n + 1) ω) := by
  simp only [expTiltProc, ← exp_add, Finset.sum_range_succ]
  congr 1
  push_cast
  ring

omit [StandardBorelSpace Ω] in
private lemma measurable_sum_range_succ (hX : StronglyAdapted ℱ X) (n : ℕ) :
    Measurable[ℱ n] fun ω ↦ ∑ i ∈ range n, X (i + 1) ω :=
  Finset.measurable_fun_sum (range n) fun i hi ↦
    ((hX (i + 1)).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))).measurable

omit [StandardBorelSpace Ω] in
private lemma measurable_expTiltProc (hX : StronglyAdapted ℱ X) (t : ℝ) (n : ℕ) :
    Measurable[ℱ n] (expTiltProc X t n) :=
  Real.measurable_exp.comp (((measurable_sum_range_succ hX n).const_mul t).sub_const _)

omit [StandardBorelSpace Ω] in
private lemma measurable_exp_tilt_uncurry {S : Ω → ℝ} (hS : Measurable S) (v : ℝ) :
    Measurable fun p : Ω × ℝ ↦ exp (p.2 * S p.1 - p.2 ^ 2 * v / 2) := by
  fun_prop

omit [StandardBorelSpace Ω] in
private lemma measurable_uncurry_expTiltProc (hX : StronglyAdapted ℱ X) (n : ℕ) :
    Measurable fun p : Ω × ℝ ↦ expTiltProc X p.2 n p.1 :=
  measurable_exp_tilt_uncurry ((measurable_sum_range_succ hX n).mono (ℱ.le n) le_rfl) n

private lemma hasSubgaussianMGF_sum_range_succ (hX : StronglyAdapted ℱ X)
    (hSG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ) :
    ∀ n : ℕ, HasSubgaussianMGF (fun ω ↦ ∑ i ∈ range n, X (i + 1) ω) n μ
  | 0 => by simp
  | n + 1 => by
    have h := HasSubgaussianMGF.add_of_hasCondSubgaussianMGF (ℱ.le n)
      ((hasSubgaussianMGF_sum_range_succ hX hSG n).trim (ℱ.le n)
        (measurable_sum_range_succ hX n)) (hSG n)
    have e : (fun ω ↦ ∑ i ∈ range (n + 1), X (i + 1) ω) =
        (fun ω ↦ ∑ i ∈ range n, X (i + 1) ω) + X (n + 1) := by
      funext ω
      simp [Finset.sum_range_succ]
    rw [e]
    simpa using h

private lemma integrable_expTiltProc (hX : StronglyAdapted ℱ X)
    (hSG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ) (t : ℝ) (n : ℕ) :
    Integrable (expTiltProc X t n) μ := by
  have h := (hasSubgaussianMGF_sum_range_succ hX hSG n).integrable_exp_mul t
  have e : expTiltProc X t n =
      fun ω ↦ exp (t * (∑ i ∈ range n, X (i + 1) ω)) / exp (t ^ 2 * n / 2) := by
    funext ω
    rw [expTiltProc, exp_sub]
  rw [e]
  exact h.div_const _

/- The one-step inequality of the exponential supermartingale with parameter `t`, on the sets
of `ℱ n`. -/
private lemma setIntegral_expTiltProc_succ_le (hX : StronglyAdapted ℱ X)
    (hSG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ) (t : ℝ) (n : ℕ)
    {s : Set Ω} (hs : MeasurableSet[ℱ n] s) :
    ∫ ω in s, expTiltProc X t (n + 1) ω ∂μ ≤ ∫ ω in s, expTiltProc X t n ω ∂μ := by
  have hfg : expTiltProc X t (n + 1) =
      (fun ω ↦ expTiltProc X t n ω * exp (-(t ^ 2 / 2))) * fun ω ↦ exp (t * X (n + 1) ω) :=
    funext fun ω ↦ expTiltProc_succ X t n ω
  have hfm : StronglyMeasurable[ℱ n] fun ω ↦ expTiltProc X t n ω * exp (-(t ^ 2 / 2)) :=
    ((measurable_expTiltProc hX t n).mul_const _).stronglyMeasurable
  have hgi : Integrable (fun ω ↦ exp (t * X (n + 1) ω)) μ := (hSG n).integrable_exp_mul t
  have hfgi := integrable_expTiltProc hX hSG t (n + 1)
  rw [hfg] at hfgi
  have hle : μ[(fun ω ↦ expTiltProc X t n ω * exp (-(t ^ 2 / 2))) *
      fun ω ↦ exp (t * X (n + 1) ω) | ℱ n] ≤ᵐ[μ] expTiltProc X t n := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hfm hfgi hgi,
      (hSG n).ae_condExp_le t] with ω h1 h2
    rw [h1, Pi.mul_apply]
    have hf0 : 0 ≤ expTiltProc X t n ω * exp (-(t ^ 2 / 2)) :=
      mul_nonneg (expTiltProc_pos X t n ω).le (exp_pos _).le
    calc expTiltProc X t n ω * exp (-(t ^ 2 / 2)) *
          μ[fun ω ↦ exp (t * X (n + 1) ω) | ℱ n] ω
        ≤ expTiltProc X t n ω * exp (-(t ^ 2 / 2)) * exp (((1 : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h2 hf0
      _ = expTiltProc X t n ω := by
          rw [mul_assoc, ← exp_add]
          simp
  rw [hfg]
  calc ∫ ω in s, ((fun ω ↦ expTiltProc X t n ω * exp (-(t ^ 2 / 2))) *
        fun ω ↦ exp (t * X (n + 1) ω)) ω ∂μ
      = ∫ ω in s, μ[(fun ω ↦ expTiltProc X t n ω * exp (-(t ^ 2 / 2))) *
          fun ω ↦ exp (t * X (n + 1) ω) | ℱ n] ω ∂μ :=
        (setIntegral_condExp (ℱ.le n) hfgi hs).symm
    _ ≤ ∫ ω in s, expTiltProc X t n ω ∂μ :=
        setIntegral_mono_ae_restrict integrable_condExp.integrableOn
          (integrable_expTiltProc hX hSG t n).integrableOn (ae_restrict_of_ae hle)

private lemma integral_expTiltProc_le_one (hX : StronglyAdapted ℱ X)
    (hSG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ) (t : ℝ) :
    ∀ n, ∫ ω, expTiltProc X t n ω ∂μ ≤ 1
  | 0 => by simp [expTiltProc]
  | n + 1 => by
    have h := setIntegral_expTiltProc_succ_le hX hSG t n (s := Set.univ) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h
    exact h.trans (integral_expTiltProc_le_one hX hSG t n)

private lemma integrable_expTiltProc_param (H : Measure ℝ) [IsFiniteMeasure H]
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Integrable (fun t ↦ expTiltProc X t n ω) H := by
  rcases n with _ | n
  · simp [expTiltProc]
  · exact integrable_exp_tilt H _ (by positivity)

/-- **Exponential mixtures of conditionally sub-Gaussian increments are supermartingales.** Let
$(\Omega, \mathcal F, P)$ be a probability space whose measurable space is standard Borel, with a
filtration $(\mathcal F_n)_{n \ge 0}$, and let $X_0, X_1, X_2, \dots$ be real random variables,
each $X_n$ being $\mathcal F_n$-measurable; $X_0$ enters only through this condition. Assume that
each increment is conditionally $1$-sub-Gaussian given the past: for every $n \ge 0$, the
variable $\exp(\lambda X_{n+1})$ is $P$-integrable for every $\lambda \in \mathbb R$, and outside a
$P$-null set of $\mathcal F_n$, every $\omega$ satisfies, for every $\lambda \in \mathbb R$,
$\int \exp(\lambda X_{n+1}(\omega'))\, \kappa_n(\omega, d\omega') \le \exp(\lambda^2 / 2)$,
where $\kappa_n$ is the regular conditional distribution of $P$ given $\mathcal F_n$. Let
$S_n = X_1 + \dots + X_n$, with $S_0 = 0$, and let $H$ be a probability measure on $\mathbb R$.
For every $n \ge 0$ let

$$M_n = \int_{\mathbb R} \exp\left(\lambda S_n - \frac{\lambda^2 n}{2}\right) dH(\lambda).$$

Then $(M_n)_{n \ge 0}$ is a supermartingale with respect to $(\mathcal F_n)$: each $M_n$ is
$\mathcal F_n$-measurable and integrable, and $E[M_m \mid \mathcal F_n] \le M_n$ almost surely for
$n \le m$.

In Lean, $M_n$ is `expTiltMixture H n (∑ i ∈ Finset.range n, X (i + 1) ω)`, the increment
$X_{i+1}$ is `X (i + 1)` and the value `X 0` is not used; the conditional sub-Gaussian condition
is `HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ`, stated with the conditional
expectation kernel `condExpKernel μ (ℱ i)` as $\kappa_i$, which is why $\Omega$ is standard
Borel.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080,
doi:10.1214/20-AOS1991 (also arXiv:1810.08240v9, numbered differently), read in the
publisher's copy
<https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf>
whose numbering and pages are given: Definition 1,
(2.2), p. 1059, and Section 3.2, p. 1064, before Lemma 2 (states that under the sub-$\psi$
condition the mixture $\int \exp\{\lambda S_t - \psi(\lambda) V_t\}\, dF(\lambda)$ is bounded by
the mixture supermartingale $\int L_t(\lambda)\, dF(\lambda)$, for a probability distribution $F$
on $[0, \lambda_{\max})$), with Lemma 2, (3.6), pp. 1064–1065 (notes on p. 1065 that mixing over
all of $\mathbb R$ gives two-sided bounds); proved here for $\psi(\lambda) = \lambda^2 / 2$,
$V_n = n$, $L_n(\lambda) = \exp(\lambda S_n - \lambda^2 n / 2)$ and every probability measure on
$\mathbb R$. -/
theorem supermartingale_expTiltMixture (H : Measure ℝ) [IsProbabilityMeasure H]
    (hX : StronglyAdapted ℱ X)
    (hSG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ) :
    Supermartingale (fun (n : ℕ) ω ↦ expTiltMixture H n (∑ i ∈ Finset.range n, X (i + 1) ω))
      ℱ μ := by
  have hlin : ∀ (n : ℕ) (ω : Ω),
      ENNReal.ofReal (expTiltMixture H n (∑ i ∈ range n, X (i + 1) ω)) =
        ∫⁻ t, ENNReal.ofReal (expTiltProc X t n ω) ∂H := fun n ω ↦
    ofReal_integral_eq_lintegral_ofReal (integrable_expTiltProc_param H X n ω)
      (ae_of_all _ fun t ↦ (expTiltProc_pos X t n ω).le)
  have hswap : ∀ (n : ℕ) (s : Set Ω),
      ∫⁻ ω in s, ENNReal.ofReal (expTiltMixture H n (∑ i ∈ range n, X (i + 1) ω)) ∂μ =
        ∫⁻ t, ENNReal.ofReal (∫ ω in s, expTiltProc X t n ω ∂μ) ∂H := by
    intro n s
    rw [lintegral_congr fun ω ↦ hlin n ω,
      lintegral_lintegral_swap (f := fun ω t ↦ ENNReal.ofReal (expTiltProc X t n ω))
        ((ENNReal.measurable_ofReal.comp (measurable_uncurry_expTiltProc hX n)).aemeasurable)]
    refine lintegral_congr fun t ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_expTiltProc hX hSG t n).integrableOn
      (ae_of_all _ fun ω ↦ (expTiltProc_pos X t n ω).le)]
  have hle1 : ∀ n : ℕ,
      ∫⁻ ω, ENNReal.ofReal (expTiltMixture H n (∑ i ∈ range n, X (i + 1) ω)) ∂μ ≤ 1 := by
    intro n
    have h := hswap n Set.univ
    rw [Measure.restrict_univ] at h
    rw [h]
    refine (lintegral_mono fun t ↦
      ENNReal.ofReal_le_one.2 (integral_expTiltProc_le_one hX hSG t n)).trans ?_
    simp
  have hint : ∀ n : ℕ,
      Integrable (fun ω ↦ expTiltMixture H n (∑ i ∈ range n, X (i + 1) ω)) μ := fun n ↦
    ⟨((measurable_expTiltMixture H n).comp
        ((measurable_sum_range_succ hX n).mono (ℱ.le n) le_rfl)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ expTiltMixture_nonneg _ _ _)).2
        ((hle1 n).trans_lt ENNReal.one_lt_top)⟩
  refine supermartingale_of_setIntegral_succ_le (fun n ↦ ?_) hint fun n s hs ↦ ?_
  · exact ((measurable_expTiltMixture H n).comp (measurable_sum_range_succ hX n)).stronglyMeasurable
  · have hnn : ∀ (k : ℕ) (ω : Ω), 0 ≤ expTiltMixture H k (∑ i ∈ range k, X (i + 1) ω) :=
      fun _ _ ↦ expTiltMixture_nonneg _ _ _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hnn (n + 1)))
        (hint (n + 1)).aestronglyMeasurable.restrict,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hnn n))
        (hint n).aestronglyMeasurable.restrict]
    refine ENNReal.toReal_mono
      ((setLIntegral_le_lintegral s _).trans_lt ((hle1 n).trans_lt ENNReal.one_lt_top)).ne ?_
    rw [hswap (n + 1) s, hswap n s]
    exact lintegral_mono fun t ↦
      ENNReal.ofReal_le_ofReal (setIntegral_expTiltProc_succ_le hX hSG t n hs)

end Supermartingale

end ProbabilityTheory
