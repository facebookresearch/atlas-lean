/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.OrnsteinUhlenbeckDeterministicStart
public import Mathlib.Probability.BrownianMotion.Basic
import all MathlibExt.Probability.Distributions.GaussianSeries

/-!
# Finite-step law of the Euler–Maruyama scheme for the Ornstein–Uhlenbeck process

For real $\theta$, $\sigma$ and $y$ and a step $h \ge 0$, the Euler–Maruyama scheme for
$dX_t = -\theta X_t\,dt + \sigma\,dW_t$ from $X_0 = y$ is a sequence with $Y_0 = y$ and
$Y_{k+1} = Y_k - \theta h Y_k + \sigma \Delta W_k$, driven by independent increments $\Delta W_k$
with law $\mathcal N(0, h)$, such as the increments $W_{(k+1)h} - W_{kh}$ of a Brownian motion $W$.
With $a = 1 - \theta h$, the scheme is $Y_n = a^n y + \sigma \sum_{k<n} a^{n-1-k} \Delta W_k$.

## Main results

* `ProbabilityTheory.hasLaw_ouEuler`: for any real $\theta$ and $\sigma$, $Y_n$ has the Gaussian law
  $\mathcal N(a^n y, \sigma^2 h \sum_{j<n} a^{2j})$, a point mass when the variance is $0$;
* `ProbabilityTheory.ouEuler_variance_of_ne_two` and `ProbabilityTheory.ouEuler_of_eq_two`: for
  $\theta > 0$ and $h > 0$ with $\theta h \ne 2$, the variance is
  $\sigma^2 (1 - (1 - \theta h)^{2n}) / (\theta (2 - \theta h))$; if $\theta h = 2$, then $a = -1$,
  the mean is $(-1)^n y$ and the variance is $n \sigma^2 h$;
* `ProbabilityTheory.IsBrownianReal.ouEuler_comparison`: driven by Brownian increments and compared
  with the exact solution $X$ from $y$ at the grid times $nh$, for $\theta > 0$, the mean and
  variance errors are $((1 - \theta h)^n - e^{-\theta n h}) y$ and $v_n - s_n$, where $s_n$ is the
  exact variance; both vanish at $n = 0$, and the one-step factor $1 - \theta h$ is the first-order
  truncation of $e^{-\theta h}$, within $(\theta h)^2$ of it when $\theta h \le 1$.

## Implementation notes

The scheme enters as a hypothesis on a sequence $Y$, its recursion, so any sequence that satisfies
it qualifies. The Gaussian law comes from the unrolled recursion: $Y_n - a^n y$ is a finite linear
combination of the independent centred Gaussians $\Delta W_k$, whose law is main's
`hasLaw_partialSum`, applied to the scaled increments. The exact law of $X$ is main's
`IsBrownianReal.ouPathSolution_deterministic_start`, and Mathlib's `HasIndepIncrements.nat` and
`IsPreBrownianReal.hasLaw_sub` give the Brownian increments on the grid.

## References

* S. Särkkä and A. Solin, *Applied Stochastic Differential Equations*, Cambridge University Press,
  2019, read in the authors' copy.
* T. J. Sargent and J. Stachurski, *A First Course in Quantitative Economics with Python*,
  Chapter 39, "AR(1) Processes", online lectures (QuantEcon).
-/

@[expose] public section

open MeasureTheory Filter Finset Real
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

-- The unrolled recursion: `Y n = a ^ n * y + ∑_{k < n} σ a ^ (n - 1 - k) ΔW k` with `a = 1 - θ h`.
theorem ouEuler_eq_sum {Y ΔW : ℕ → Ω → ℝ} {θ σ y h : ℝ} (hY₀ : ∀ ω, Y 0 ω = y)
    (hY : ∀ k ω, Y (k + 1) ω = Y k ω - θ * h * Y k ω + σ * ΔW k ω) (n : ℕ) (ω : Ω) :
    Y n ω = (1 - θ * h) ^ n * y + ∑ k ∈ range n, σ * (1 - θ * h) ^ (n - 1 - k) * ΔW k ω := by
  induction n with
  | zero => simp [hY₀]
  | succ n ih =>
    have hterm : ∀ k ∈ range n, σ * (1 - θ * h) ^ (n + 1 - 1 - k) * ΔW k ω =
        (1 - θ * h) * (σ * (1 - θ * h) ^ (n - 1 - k) * ΔW k ω) := fun k hk ↦ by
      have hk' : n + 1 - 1 - k = n - 1 - k + 1 := by
        have := Finset.mem_range.1 hk
        omega
      rw [hk', pow_succ]
      ring
    rw [hY, ih, Finset.sum_range_succ, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      show n + 1 - 1 - n = 0 by omega, pow_zero]
    ring

/-- **Finite-step law of the Euler–Maruyama scheme for the Ornstein–Uhlenbeck process.** On a
probability space, let $\theta$, $\sigma$ and $y$ be real numbers and $h \ge 0$, let
$(\Delta W_k)_{k \ge 0}$ be independent random variables, each with law $\mathcal N(0, h)$, and let
$(Y_k)_{k \ge 0}$ be functions from the space to $\mathbb R$ with $Y_0 = y$ and
$Y_{k+1} = Y_k - \theta h Y_k + \sigma \Delta W_k$ for every $k$. Then for every $n \ge 0$, $Y_n$
has the Gaussian law $\mathcal N(m_n, v_n)$ with $m_n = (1 - \theta h)^n y$ and
$v_n = \sigma^2 h \sum_{j=0}^{n-1} (1 - \theta h)^{2j}$, where $\mathcal N(m, 0)$ is the point mass
at $m$; at $n = 0$ the empty sum gives $m_0 = y$ and $v_0 = 0$, the point mass at $y$.

Source: S. Särkkä and A. Solin, *Applied Stochastic Differential Equations*, Cambridge University
Press, 2019, read in the authors' copy, §3.4, Equation (3.48) (p. 39), for the Euler–Maruyama
iteration, whose case $f(x) = -\theta x$ and $L = \sigma$ with unit spectral density is the
recursion here.

Source: T. J. Sargent and J. Stachurski, *A First Course in Quantitative Economics with Python*,
Chapter 39, "AR(1) Processes", §§39.2.1–39.2.2, Equations (39.1)–(39.3), which show that
$X_{t+1} = a X_t + b + c W_{t+1}$, with independent standard normal shocks $W_t$ and a normal start
independent of them, has a normal law at every $t$, since (39.2) writes $X_t$ as
$a^t X_0 + b \sum_{j<t} a^j$ plus a linear combination of the shocks; the proof follows that route
with $a = 1 - \theta h$, $b = 0$ and $c \, W_{k+1} = \sigma \Delta W_k$, and the deterministic start
and the sum for $v_n$ are derived here. -/
theorem hasLaw_ouEuler [IsProbabilityMeasure P] {Y ΔW : ℕ → Ω → ℝ} {θ σ y : ℝ} {h : ℝ≥0}
    (hY₀ : ∀ ω, Y 0 ω = y) (hY : ∀ k ω, Y (k + 1) ω = Y k ω - θ * h * Y k ω + σ * ΔW k ω)
    (hΔW : ∀ k, HasLaw (ΔW k) (gaussianReal 0 h) P) (hind : iIndepFun ΔW P) (n : ℕ) :
    HasLaw (Y n) (gaussianReal ((1 - θ * h) ^ n * y)
      (σ ^ 2 * h * ∑ j ∈ range n, (1 - θ * h) ^ (2 * j)).toNNReal) P := by
  have hlaw (c : ℝ) (k : ℕ) :
      HasLaw (fun ω ↦ c * ΔW k ω) (gaussianReal 0 (c ^ 2 * (h : ℝ)).toNNReal) P := by
    convert gaussianReal_const_mul (hΔW k) c using 2
    · ring
    · apply NNReal.eq
      rw [Real.coe_toNNReal _ (by positivity)]
      simp
  have hsum := hasLaw_partialSum (fun k ω ↦ σ * (1 - θ * h) ^ (n - 1 - k) * ΔW k ω)
    (fun k ↦ ((σ * (1 - θ * h) ^ (n - 1 - k)) ^ 2 * (h : ℝ)).toNNReal)
    (hind.comp (fun k x ↦ σ * (1 - θ * h) ^ (n - 1 - k) * x) fun k ↦ measurable_const_mul _)
    (fun k ↦ hlaw _ k) n
  have hshift := gaussianReal_const_add hsum ((1 - θ * h) ^ n * y)
  have hYn : Y n = fun ω ↦ (1 - θ * h) ^ n * y +
      ∑ k ∈ range n, σ * (1 - θ * h) ^ (n - 1 - k) * ΔW k ω :=
    funext (ouEuler_eq_sum hY₀ hY n)
  rw [hYn]
  convert hshift using 2
  · ring
  · have hnn : 0 ≤ σ ^ 2 * h * ∑ j ∈ range n, (1 - θ * h) ^ (2 * j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by rw [pow_mul]; positivity)
    apply NNReal.eq
    have hterm : ∀ k ∈ range n,
        ((((σ * (1 - θ * h) ^ (n - 1 - k)) ^ 2 * (h : ℝ)).toNNReal : ℝ≥0) : ℝ) =
          (σ * (1 - θ * h) ^ (n - 1 - k)) ^ 2 * h := fun k _ ↦
      Real.coe_toNNReal _ (by positivity)
    rw [Real.coe_toNNReal _ hnn, NNReal.coe_sum, Finset.sum_congr rfl hterm]
    have hrefl := Finset.sum_range_reflect (fun j ↦ σ ^ 2 * (h : ℝ) * (1 - θ * h) ^ (2 * j)) n
    rw [Finset.mul_sum, ← hrefl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- **Closed form of the Euler variance when $\theta h \ne 2$.** For real numbers $\theta > 0$ and
$\sigma$, a step $h > 0$ with $\theta h \ne 2$, and every $n \ge 0$, put $a = 1 - \theta h$. Then
$a^2 \ne 1$, $1 - a^2 = \theta h (2 - \theta h)$, and
$\sigma^2 h \sum_{j=0}^{n-1} a^{2j} = \sigma^2 h \, (1 - a^{2n}) / (1 - a^2)$, which equals
$\sigma^2 (1 - (1 - \theta h)^{2n}) / (\theta (2 - \theta h))$.

Source: derived here, by the finite geometric sum with ratio $a^2$. -/
theorem ouEuler_variance_of_ne_two {θ : ℝ} {h : ℝ≥0} (hθ : 0 < θ) (hh : 0 < h)
    (hθh : θ * h ≠ 2) (σ : ℝ) (n : ℕ) :
    (1 - θ * h) ^ 2 ≠ 1 ∧ 1 - (1 - θ * h) ^ 2 = θ * h * (2 - θ * h) ∧
      σ ^ 2 * h * ∑ j ∈ range n, (1 - θ * h) ^ (2 * j) =
        σ ^ 2 * h * (1 - (1 - θ * h) ^ (2 * n)) / (1 - (1 - θ * h) ^ 2) ∧
      σ ^ 2 * h * ∑ j ∈ range n, (1 - θ * h) ^ (2 * j) =
        σ ^ 2 * (1 - (1 - θ * h) ^ (2 * n)) / (θ * (2 - θ * h)) := by
  have hid : 1 - (1 - θ * h) ^ 2 = θ * h * (2 - θ * h) := by ring
  have hh' : (0 : ℝ) < h := hh
  have h2 : (2 : ℝ) - θ * h ≠ 0 := sub_ne_zero.2 (Ne.symm hθh)
  have hne : 1 - (1 - θ * h) ^ 2 ≠ 0 := by
    rw [hid]
    exact mul_ne_zero (mul_pos hθ hh').ne' h2
  have ha1 : (1 - θ * h) ^ 2 ≠ 1 := fun h1 ↦ hne (by rw [h1]; ring)
  have hgeom : ∑ j ∈ range n, (1 - θ * h) ^ (2 * j) =
      (1 - (1 - θ * h) ^ (2 * n)) / (1 - (1 - θ * h) ^ 2) := by
    simp_rw [pow_mul]
    rw [geom_sum_eq ha1, ← neg_div_neg_eq, neg_sub, neg_sub]
  refine ⟨ha1, hid, by rw [hgeom, mul_div_assoc], ?_⟩
  rw [hgeom, hid]
  field_simp

/-- **Euler mean and variance when $\theta h = 2$.** For real numbers $\theta$, $\sigma$ and $y$, a
step $h \ge 0$ with $\theta h = 2$, and every $n \ge 0$: $1 - \theta h = -1$, so
$(1 - \theta h)^n y = (-1)^n y$ and
$\sigma^2 h \sum_{j=0}^{n-1} (1 - \theta h)^{2j} = n \sigma^2 h$; and the denominators
$1 - (1 - \theta h)^2$ and $\theta (2 - \theta h)$ of the closed form for $\theta h \ne 2$ vanish.

Source: derived here: every term of the sum is $1$. -/
theorem ouEuler_of_eq_two {θ : ℝ} {h : ℝ≥0} (hθh : θ * h = 2) (σ y : ℝ) (n : ℕ) :
    1 - θ * h = -1 ∧ (1 - θ * h) ^ n * y = (-1) ^ n * y ∧
      σ ^ 2 * h * ∑ j ∈ range n, (1 - θ * h) ^ (2 * j) = n * σ ^ 2 * h ∧
      1 - (1 - θ * h) ^ 2 = 0 ∧ θ * (2 - θ * h) = 0 := by
  have ha : 1 - θ * h = -1 := by rw [hθh]; norm_num
  refine ⟨ha, by rw [ha], ?_, by rw [ha]; norm_num, by rw [hθh]; ring⟩
  rw [ha]
  simp only [pow_mul, neg_one_sq, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  ring

-- The increments `B ((k + 1) h) - B (k h)` of a Brownian motion are independent with law `N(0, h)`.
theorem IsBrownianReal.iIndepFun_hasLaw_increments {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (h : ℝ≥0) :
    iIndepFun (fun k : ℕ ↦ fun ω ↦ B ((k + 1) * h) ω - B (k * h) ω) P ∧
      ∀ k : ℕ, HasLaw (fun ω ↦ B ((k + 1) * h) ω - B (k * h) ω) (gaussianReal 0 h) P := by
  refine ⟨?_, fun k ↦ ?_⟩
  · have hmono : Monotone fun k : ℕ ↦ (k : ℝ≥0) * h := fun a b hab ↦ by
      dsimp only
      gcongr
    simpa [Nat.cast_add, Nat.cast_one] using hB.toIsPreBrownianReal.hasIndepIncrements.nat hmono
  · convert hB.toIsPreBrownianReal.hasLaw_sub ((k + 1) * h) (k * h) using 2
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq]
    simp only [NNReal.val_eq_coe]
    push_cast
    rw [show ((k : ℝ) + 1) * h - k * h = h by ring, NNReal.abs_eq]

/-- **Finite-step Euler errors against the exact Ornstein–Uhlenbeck law.** Let $W$ be a standard
Brownian motion on a probability space, $\theta > 0$, $\sigma$ and $y$ real, and $h \ge 0$; let $X$
be the pathwise solution of $dX_t = -\theta X_t\,dt + \sigma\,dW_t$ with $X_0 = y$, namely
$X_t = e^{-\theta t} y + \sigma (W_t - e^{-\theta t} W_0 - \theta I_t)$ with
$I_t = \int_0^t e^{-\theta (t - u)} W_u\,du$, and let $(Y_k)_{k \ge 0}$ be functions from the space
to $\mathbb R$ with $Y_0 = y$ and $Y_{k+1} = Y_k - \theta h Y_k + \sigma (W_{(k+1)h} - W_{kh})$ for
every $k$. Put $m_n = (1 - \theta h)^n y$, $v_n = \sigma^2 h \sum_{j=0}^{n-1} (1 - \theta h)^{2j}$,
$\mu_n = e^{-\theta n h} y$ and $s_n = \sigma^2 (1 - e^{-2 \theta n h}) / (2 \theta)$. Then for
every $n \ge 0$, $Y_n$ has the Gaussian law $\mathcal N(m_n, v_n)$ and $X_{nh}$ has the Gaussian law
$\mathcal N(\mu_n, s_n)$, where $\mathcal N(m, 0)$ is the point mass at $m$;
$e^{-\theta n h} = (e^{-\theta h})^n$, so that $\mu_n = (e^{-\theta h})^n y$ while
$m_n = (1 - \theta h)^n y$, where $1 - \theta h = \sum_{k<2} (-\theta h)^k / k!$ is the first-order
truncation of the exponential series of $e^{-\theta h}$, with
$|e^{-\theta h} - (1 - \theta h)| \le (\theta h)^2$ when $\theta h \le 1$; and the mean and variance
errors are $\mathbb E[Y_n] - \mathbb E[X_{nh}] = ((1 - \theta h)^n - e^{-\theta n h}) y$ and
$\mathrm{Var}[Y_n] - \mathrm{Var}[X_{nh}] = v_n - s_n$. Both errors are $0$ at $n = 0$.

Source: S. Särkkä and A. Solin, *Applied Stochastic Differential Equations*, Cambridge University
Press, 2019, read in the authors' copy, Example 6.2, Equations (6.27)–(6.29) (p. 81), for the exact
law: given $x(s)$, $dx = -\lambda x\,dt + d\beta$ with $\lambda > 0$ and diffusion constant $q$ has
the Gaussian law with mean $e^{-\lambda (t - s)} x(s)$ and variance
$q (1 - e^{-2 \lambda (t - s)}) / (2 \lambda)$ at time $t$; here $s = 0$, $t = nh$,
$\lambda = \theta$ and $q = \sigma^2$.

Source: T. J. Sargent and J. Stachurski, *A First Course in Quantitative Economics with Python*,
Chapter 39, "AR(1) Processes", §§39.2.1–39.2.2, Equations (39.1)–(39.3), for the normal law of an
autoregression of order one, which the scheme is with $a = 1 - \theta h$ and $b = 0$; the
deterministic start, the sum for $v_n$, the Brownian increments, the truncation bound and the errors
are derived here. -/
theorem IsBrownianReal.ouEuler_comparison {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {θ : ℝ}
    (hθ : 0 < θ) (σ y : ℝ) (h : ℝ≥0) {Y : ℕ → Ω → ℝ} (hY₀ : ∀ ω, Y 0 ω = y)
    (hY : ∀ k ω, Y (k + 1) ω =
      Y k ω - θ * h * Y k ω + σ * (B ((k + 1) * h) ω - B (k * h) ω)) :
    let X (t : ℝ≥0) (ω : Ω) := ouPathSolution θ σ y (fun u ↦ B u.toNNReal ω) t
    let v (n : ℕ) := σ ^ 2 * h * ∑ j ∈ range n, (1 - θ * h) ^ (2 * j)
    let s (n : ℕ) := σ ^ 2 * (1 - exp (-2 * θ * (n * h))) / (2 * θ)
    (∀ n : ℕ, HasLaw (Y n) (gaussianReal ((1 - θ * h) ^ n * y) (v n).toNNReal) P ∧
      HasLaw (X (n * h)) (gaussianReal (exp (-θ * (n * h)) * y) (s n).toNNReal) P) ∧
      (∀ n : ℕ, exp (-θ * (n * h)) = exp (-θ * h) ^ n) ∧
      ∑ k ∈ range 2, (-θ * h) ^ k / k.factorial = 1 - θ * h ∧
      (θ * h ≤ 1 → |exp (-θ * h) - (1 - θ * h)| ≤ (θ * h) ^ 2) ∧
      (∀ n : ℕ, P[Y n] - P[X (n * h)] = ((1 - θ * h) ^ n - exp (-θ * (n * h))) * y ∧
        Var[Y n; P] - Var[X (n * h); P] = v n - s n) ∧
      P[Y 0] - P[X 0] = 0 ∧ Var[Y 0; P] - Var[X 0; P] = 0 := by
  intro X v s
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hind, hlaw⟩ := hB.iIndepFun_hasLaw_increments h
  have hYlaw (n : ℕ) : HasLaw (Y n) (gaussianReal ((1 - θ * h) ^ n * y) (v n).toNNReal) P :=
    hasLaw_ouEuler hY₀ hY hlaw hind n
  have hexact := hB.ouPathSolution_deterministic_start hθ σ y
  have hXlaw (n : ℕ) :
      HasLaw (X (n * h)) (gaussianReal (exp (-θ * (n * h)) * y) (s n).toNNReal) P := by
    have h1 := (hexact.2.2.1 (n * h)).1
    have hm : exp (-θ * (((n : ℝ≥0) * h : ℝ≥0) : ℝ)) * y = exp (-θ * (n * h)) * y := by
      push_cast
      ring
    have hv : σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * (((n : ℝ≥0) * h : ℝ≥0) : ℝ))) = s n := by
      simp only [s]
      push_cast
      ring
    simp only [hm, hv] at h1
    exact h1
  have hvnn (n : ℕ) : 0 ≤ v n := by
    change 0 ≤ σ ^ 2 * h * ∑ j ∈ range n, (1 - θ * h) ^ (2 * j)
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by rw [pow_mul]; positivity)
  have hsnn (n : ℕ) : 0 ≤ s n := by
    change 0 ≤ σ ^ 2 * (1 - exp (-2 * θ * (n * h))) / (2 * θ)
    have hnh : (0 : ℝ) ≤ n * h := by positivity
    have hle : exp (-2 * θ * (n * h)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  have hmean (n : ℕ) : P[Y n] - P[X (n * h)] = ((1 - θ * h) ^ n - exp (-θ * (n * h))) * y := by
    rw [(hYlaw n).integral_eq, (hXlaw n).integral_eq, integral_id_gaussianReal,
      integral_id_gaussianReal]
    ring
  have hvar (n : ℕ) : Var[Y n; P] - Var[X (n * h); P] = v n - s n := by
    rw [(hYlaw n).variance_eq, (hXlaw n).variance_eq, variance_id_gaussianReal,
      variance_id_gaussianReal, Real.coe_toNNReal _ (hvnn n), Real.coe_toNNReal _ (hsnn n)]
  have htrunc : θ * h ≤ 1 → |exp (-θ * h) - (1 - θ * h)| ≤ (θ * h) ^ 2 := fun hle ↦ by
    have hθh : 0 ≤ θ * h := mul_nonneg hθ.le h.coe_nonneg
    have := abs_exp_sub_one_sub_id_le (x := -θ * h) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [show exp (-θ * h) - 1 - -θ * h = exp (-θ * h) - (1 - θ * h) by ring,
      show (-θ * h) ^ 2 = (θ * h) ^ 2 by ring] at this
    exact this
  refine ⟨fun n ↦ ⟨hYlaw n, hXlaw n⟩, fun n ↦ ?_, by simp [Finset.sum_range_succ]; ring, htrunc,
    fun n ↦ ⟨hmean n, hvar n⟩, ?_, ?_⟩
  · rw [← exp_nat_mul]
    ring_nf
  · simpa using hmean 0
  · simpa [v, s] using hvar 0

end ProbabilityTheory
