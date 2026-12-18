/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import MathlibExt.Probability.Distributions.GaussianIndependentCombination

/-!
# Taylor smoothness classes and linear estimators in a regression-discontinuity model

In the sharp regression-discontinuity (RD) model of Armstrong and Kolesár, the running variable
takes fixed values `x i`, the outcomes are `y i = f (x i) + u i` with independent errors
`u i ~ 𝓝(0, σ² (x i))` and a known variance function `σ²`, and the target is
`Lf = f 0 - lim_{x ↑ 0} f x`, the signed size of the discontinuity of `f` at the cutoff `0`. The
function `f` is assumed to belong to the class `𝓕_{RDT,p}(C)`: its restrictions to each side of
the cutoff differ from their Taylor polynomials of degree `p - 1` at `0` by at most
`C * |x| ^ p`.

## Main definitions

* `taylorClass p C X`: the Taylor class `𝓕_{T,p}(C; X)` of functions that are `p - 1` times
  differentiable at `0` within `X` with Taylor remainder bounded by `C * |x| ^ p` on `X`.
* `rdTaylorClass p C`: the RD class `𝓕_{RDT,p}(C)`, functions equal to a member of
  `taylorClass p C (Ici 0)` on `[0, ∞)` and to a member of `taylorClass p C (Iic 0)` on `(-∞, 0)`.
* `rdJump f`: the jump `Lf = f 0 - lim_{x ↑ 0} f x`.
* `linearEstimator x w y`: the linear estimator `∑ i, w (x i) * y i`.
* `linearEstimatorBias x w f`: its bias `∑ i, w (x i) * f (x i) - Lf` at `f`.
* `worstCaseBias x w G`, `leastBias x w G`: the supremum and infimum of the bias over a class
  `G`, in `EReal`.
* `linearEstimatorSd x σsq w`: `(∑ i, w (x i) ^ 2 * σsq (x i)) ^ (1 / 2)`.

## Main results

* `tendsto_of_mem_taylorClass`: for `p ≥ 1`, the Taylor bound forces `g x → g 0` within `X`.
* `rdJump_eq_sub`: for `f` equal to `gp` on `[0, ∞)` and to `gm ∈ taylorClass p C (Iic 0)` on
  `(-∞, 0)`, with `p ≥ 1`, `Lf = gp 0 - gm 0`.
* `mem_rdTaylorClass_zero_iff`: `𝓕_{RDT,p}(0)` consists of the piecewise polynomials of degree
  less than `p` on each side of `0`.
* `hasLaw_linearEstimator`: in the RD model the linear estimator is normal with mean
  `Lf + bias` and variance `sd ^ 2`.
* `linearEstimatorBias_eq_integral_sub`: with centred integrable errors, the bias is the mean of
  the estimator minus `Lf`.

## Implementation notes

* The Taylor polynomial is written as the explicit sum of the source; for `p ≥ 1` it equals
  Mathlib's `taylorWithinEval g (p - 1) X 0 x`, by `taylor_within_apply`.
* `tendsto_nhdsLT_zero_of_eq_ite` is the left-limit lemma behind `rdJump_eq_sub`: for such an
  `f`, `f x → gm 0` as `x ↑ 0`.
* A function on `X` is represented by any function `ℝ → ℝ` that agrees with it on `X`; membership
  in `taylorClass p C X` depends only on the values on `X` when `0 ∈ X`
  (`mem_taylorClass_congr`).
* The derivatives are `iteratedDerivWithin j g X`, which is `0` where the derivative within `X`
  does not exist. Being `p - 1` times differentiable at `0` within `X` is spelled out: the
  derivatives of order at most `p - 3` are differentiable within `X` near `0`, and those of order
  at most `p - 2` are differentiable within `X` at `0`. `ContDiffWithinAt` would also ask for
  continuity of the derivatives near `0`, and is not used.
* The jump uses `Function.leftLim`, which is `f 0` when `f` has no left limit at `0`, and the
  worst-case and least bias take values in `EReal`, so that unbounded biases give `⊤` and `⊥`.
* The definitions take any `p : ℕ` and `C : ℝ`, and the Taylor class any set `X`; the source
  takes integers `p ≥ 1` and uses the Taylor class on the two half-lines.

## References

* [T. B. Armstrong and M. Kolesár, *Optimal inference in a class of regression
  models*][armstrong2017optimalv4]
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal Polynomial

namespace Domains.Economics.RegressionDiscontinuity

/-- **Taylor smoothness class.** Let $p \ge 0$ be an integer, $C$ a real number and
$X \subseteq \mathbb R$. For $g : \mathbb R \to \mathbb R$ let $g^{(0)} = g$, and let
$g^{(j+1)}(x)$ be the limit of $(g^{(j)}(y) - g^{(j)}(x))/(y - x)$ as $y \to x$ within
$X \setminus \{x\}$, read as $0$ where this limit does not exist. The Taylor class
$\mathcal F_{T,p}(C; X)$ is the set of functions $g : \mathbb R \to \mathbb R$ that are $p - 1$
times differentiable at $0$ within $X$, that is, $g^{(j)}$ is differentiable within $X$ at every
point of $X$ in some neighbourhood of $0$ for each $j$ with $j + 2 < p$, and at $0$ for each $j$
with $j + 1 < p$ (no condition when $p \le 1$), and that satisfy

$$
\Bigl| g(x) - \sum_{j=0}^{p-1} \frac{g^{(j)}(0)}{j!}\, x^j \Bigr| \le C |x|^p
\qquad \text{for all } x \in X,
$$

where the sum is empty for $p = 0$ and $|x|^0 = 1$.

Source: introduced here, for the class $\mathcal F_{T,p}(C;\mathcal X)$ of
[T. B. Armstrong and M. Kolesár, *Optimal inference in a class of regression models*
(§2, p. 5)][armstrong2017optimalv4], which is defined there by the same bound, written with the
derivatives $f^{(j)}(0)$ of the function at $0$, for integers $p \ge 1$ (§2.2, p. 10). -/
def taylorClass (p : ℕ) (C : ℝ) (X : Set ℝ) : Set (ℝ → ℝ) :=
  {g | (∀ j, j + 2 < p → ∀ᶠ x in 𝓝[X] 0,
      DifferentiableWithinAt ℝ (iteratedDerivWithin j g X) X x) ∧
    (∀ j, j + 1 < p → DifferentiableWithinAt ℝ (iteratedDerivWithin j g X) X 0) ∧
    ∀ x ∈ X, |g x - ∑ j ∈ Finset.range p, iteratedDerivWithin j g X 0 / j.factorial * x ^ j| ≤
      C * |x| ^ p}

/-- **Regression-discontinuity Taylor class.** For an integer $p \ge 0$ and a real number $C$,
$\mathcal F_{\mathrm{RDT},p}(C)$ is the set of functions $f : \mathbb R \to \mathbb R$ for which
there are $g_+ \in \mathcal F_{T,p}(C; [0, \infty))$ and $g_- \in \mathcal F_{T,p}(C; (-\infty, 0])$
with $f(x) = g_+(x)$ for $x \ge 0$ and $f(x) = g_-(x)$ for $x < 0$. Here, for
$X = [0, \infty)$ and $X = (-\infty, 0]$, $\mathcal F_{T,p}(C; X)$ is the set of functions
$g : \mathbb R \to \mathbb R$ that are $p - 1$ times differentiable at $0$ within $X$ and satisfy
$|g(x) - \sum_{j=0}^{p-1} g^{(j)}(0)\, x^j / j!| \le C|x|^p$ for all $x \in X$, where $g^{(j)}$ is
the $j$-th derivative of $g$ within $X$ (one-sided at $0$, and read as $0$ where it does not
exist).

Source: introduced here, for the class $\mathcal F_{\mathrm{RDT},p}(C)$ of
[T. B. Armstrong and M. Kolesár, *Optimal inference in a class of regression models*
(§2, p. 5)][armstrong2017optimalv4], which is defined there as the set of sums $f_+ + f_-$ of a
part $f_+ \in \mathcal F_{T,p}(C;\mathbb R_+)$ above the cutoff and a part
$f_- \in \mathcal F_{T,p}(C;\mathbb R_-)$ below it, for integers $p \ge 1$ (§2.2, p. 10). -/
def rdTaylorClass (p : ℕ) (C : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ gp ∈ taylorClass p C (Ici 0), ∃ gm ∈ taylorClass p C (Iic 0),
    ∀ x, f x = if 0 ≤ x then gp x else gm x}

/-- **Jump at the cutoff.** For $f : \mathbb R \to \mathbb R$, the jump of $f$ at $0$ is
$Lf = f(0) - \lim_{x \uparrow 0} f(x)$, where the limit is taken over $x < 0$ and is read as
$f(0)$ when $f$ has no limit from the left at $0$.

Source: introduced here, for the parameter $Lf = f_+(0) - f_-(0)$ of
[T. B. Armstrong and M. Kolesár, *Optimal inference in a class of regression models*
(§2, p. 5)][armstrong2017optimalv4], where $f_+$ and $f_-$ are the parts of $f$ on $x \ge 0$ and
on $x < 0$ and $f_-(0)$ is the limit of $f_-(x)$ as $x \uparrow 0$. -/
def rdJump (f : ℝ → ℝ) : ℝ :=
  f 0 - Function.leftLim f 0

/-- **Linear estimator.** For design points $x_1, \dots, x_n \in \mathbb R$ and a weight function
$w : \mathbb R \to \mathbb R$, the linear estimator with weight function $w$ takes outcomes
$y_1, \dots, y_n \in \mathbb R$ to $\hat L = \sum_{i=1}^n w(x_i)\, y_i$.

Source: [T. B. Armstrong and M. Kolesár, *Optimal inference in a class of regression models*
(§2.2, (10), p. 10)][armstrong2017optimalv4], with weight function
$w(x) = w_+(x, h_+) - w_-(x, h_-)$ for smoothing parameters $h_+$ and $h_-$, where $w_+$ vanishes
below the cutoff and $w_-$ at and above it. -/
def linearEstimator {n : ℕ} (x : Fin n → ℝ) (w : ℝ → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, w (x i) * y i

/-- **Bias of a linear estimator.** For design points $x_1, \dots, x_n \in \mathbb R$, a weight
function $w : \mathbb R \to \mathbb R$ and a function $f : \mathbb R \to \mathbb R$, the bias at
$f$ of the linear estimator $\hat L = \sum_i w(x_i)\, y_i$ is

$$
\mathrm{bias}_f(\hat L) = \sum_{i=1}^n w(x_i)\, f(x_i) - Lf,
$$

where $Lf = f(0) - \lim_{x \uparrow 0} f(x)$ is the jump of $f$ at $0$, the limit being read as
$f(0)$ when $f$ has no limit from the left at $0$.

Source: [T. B. Armstrong and M. Kolesár, *Optimal inference in a class of regression models*
(§3.2, p. 15)][armstrong2017optimalv4], where the bias at $f$ is the mean of $\hat L - Lf$ when
the regression function is $f$. -/
def linearEstimatorBias {n : ℕ} (x : Fin n → ℝ) (w f : ℝ → ℝ) : ℝ :=
  ∑ i, w (x i) * f (x i) - rdJump f

/-- **Worst-case bias of a linear estimator.** For design points $x_1, \dots, x_n \in \mathbb R$,
a weight function $w : \mathbb R \to \mathbb R$ and a set $\mathcal G$ of functions
$\mathbb R \to \mathbb R$, the worst-case bias over $\mathcal G$ of the linear estimator
$\hat L = \sum_i w(x_i)\, y_i$ is the supremum

$$
\overline{\mathrm{bias}}_{\mathcal G}(\hat L) = \sup_{f \in \mathcal G} \mathrm{bias}_f(\hat L)
$$

in the extended reals $[-\infty, +\infty]$, which is $-\infty$ when $\mathcal G$ is empty. Here
$\mathrm{bias}_f(\hat L) = \sum_i w(x_i)\, f(x_i) - Lf$, and $Lf = f(0) - \lim_{x \uparrow 0} f(x)$
is the jump of $f$ at $0$, the limit being read as $f(0)$ when $f$ has no limit from the left at
$0$.

Source: [T. B. Armstrong and M. Kolesár, *Optimal inference in a class of regression models*
(§3.2, p. 15)][armstrong2017optimalv4]. -/
def worstCaseBias {n : ℕ} (x : Fin n → ℝ) (w : ℝ → ℝ) (G : Set (ℝ → ℝ)) : EReal :=
  ⨆ f ∈ G, (linearEstimatorBias x w f : EReal)

/-- **Least bias of a linear estimator.** For design points $x_1, \dots, x_n \in \mathbb R$, a
weight function $w : \mathbb R \to \mathbb R$ and a set $\mathcal G$ of functions
$\mathbb R \to \mathbb R$, the least bias over $\mathcal G$ of the linear estimator
$\hat L = \sum_i w(x_i)\, y_i$ is the infimum

$$
\underline{\mathrm{bias}}_{\mathcal G}(\hat L) = \inf_{f \in \mathcal G} \mathrm{bias}_f(\hat L)
$$

in the extended reals $[-\infty, +\infty]$, which is $+\infty$ when $\mathcal G$ is empty. Here
$\mathrm{bias}_f(\hat L) = \sum_i w(x_i)\, f(x_i) - Lf$, and $Lf = f(0) - \lim_{x \uparrow 0} f(x)$
is the jump of $f$ at $0$, the limit being read as $f(0)$ when $f$ has no limit from the left at
$0$.

Source: [T. B. Armstrong and M. Kolesár, *Optimal inference in a class of regression models*
(§3.2, p. 15)][armstrong2017optimalv4]. -/
def leastBias {n : ℕ} (x : Fin n → ℝ) (w : ℝ → ℝ) (G : Set (ℝ → ℝ)) : EReal :=
  ⨅ f ∈ G, (linearEstimatorBias x w f : EReal)

/-- **Standard deviation of a linear estimator.** For design points
$x_1, \dots, x_n \in \mathbb R$, a variance function $\sigma^2 : \mathbb R \to [0, \infty)$ and a
weight function $w : \mathbb R \to \mathbb R$, the standard deviation of the linear estimator
$\hat L = \sum_i w(x_i)\, y_i$ is denoted and defined by

$$
\mathrm{sd}(\hat L) = \Bigl( \sum_{i=1}^n w(x_i)^2\, \sigma^2(x_i) \Bigr)^{1/2}.
$$

Source: [T. B. Armstrong and M. Kolesár, *Optimal inference in a class of regression models*
(§2.2, p. 10)][armstrong2017optimalv4], where $\mathrm{sd}(\hat L)^2$ is written as
$\sum_i (w_+(x_i, h_+) + w_-(x_i, h_-))^2 \sigma^2(x_i)$ for the weight function
$w = w_+ - w_-$, with smoothing parameters $h_+$ and $h_-$, $w_+$ vanishing below the cutoff and
$w_-$ at and above it, so that $(w_+ + w_-)^2 = w^2$. -/
def linearEstimatorSd {n : ℕ} (x : Fin n → ℝ) (σsq : ℝ → ℝ≥0) (w : ℝ → ℝ) : ℝ≥0 :=
  NNReal.sqrt (∑ i, NNReal.mk (w (x i) ^ 2) (sq_nonneg _) * σsq (x i))

theorem linearEstimatorSd_sq {n : ℕ} (x : Fin n → ℝ) (σsq : ℝ → ℝ≥0) (w : ℝ → ℝ) :
    (linearEstimatorSd x σsq w : ℝ) ^ 2 = ∑ i, w (x i) ^ 2 * (σsq (x i) : ℝ) := by
  rw [← NNReal.coe_pow, linearEstimatorSd, NNReal.sq_sqrt, NNReal.coe_sum]
  simp

theorem mem_taylorClass_congr {p : ℕ} {C : ℝ} {X : Set ℝ} {g g' : ℝ → ℝ} (h : EqOn g g' X)
    (h0 : (0 : ℝ) ∈ X) : g ∈ taylorClass p C X ↔ g' ∈ taylorClass p C X := by
  have hD (j : ℕ) : EqOn (iteratedDerivWithin j g X) (iteratedDerivWithin j g' X) X :=
    iteratedDerivWithin_congr h
  have hdiff (j : ℕ) {x : ℝ} (hx : x ∈ X) :
      DifferentiableWithinAt ℝ (iteratedDerivWithin j g X) X x ↔
        DifferentiableWithinAt ℝ (iteratedDerivWithin j g' X) X x :=
    ⟨fun h' => h'.congr (fun y hy => (hD j hy).symm) (hD j hx).symm,
      fun h' => h'.congr (fun y hy => hD j hy) (hD j hx)⟩
  have hsum (x : ℝ) : ∑ j ∈ Finset.range p, iteratedDerivWithin j g X 0 / j.factorial * x ^ j =
      ∑ j ∈ Finset.range p, iteratedDerivWithin j g' X 0 / j.factorial * x ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [hD j h0]
  simp only [taylorClass, mem_ofPred_eq]
  refine and_congr (forall₂_congr fun j _ => eventually_congr ?_)
    (and_congr (forall₂_congr fun j _ => hdiff j h0) (forall₂_congr fun x hx => ?_))
  · filter_upwards [self_mem_nhdsWithin] with x hx using hdiff j hx
  · rw [h hx, hsum x]

/-- **The Taylor bound forces continuity at the cutoff.** Let $p \ge 1$ be an integer, $C$ a real
number, $X \subseteq \mathbb R$, and $g \in \mathcal F_{T,p}(C; X)$, the set of functions
$g : \mathbb R \to \mathbb R$ that are $p - 1$ times differentiable at $0$ within $X$ and satisfy
$|g(x) - \sum_{j=0}^{p-1} g^{(j)}(0)\, x^j / j!| \le C|x|^p$ for all $x \in X$, where $g^{(j)}$ is
the $j$-th derivative of $g$ within $X$ (read as $0$ where it does not exist). Then $g(x) \to g(0)$
as $x \to 0$ within $X$.

Source: derived here. -/
theorem tendsto_of_mem_taylorClass {p : ℕ} {C : ℝ} {X : Set ℝ} {g : ℝ → ℝ} (hp : 1 ≤ p)
    (hg : g ∈ taylorClass p C X) : Tendsto g (𝓝[X] 0) (𝓝 (g 0)) := by
  let T : ℝ → ℝ := fun x =>
    ∑ j ∈ Finset.range p, iteratedDerivWithin j g X 0 / j.factorial * x ^ j
  have hT : Continuous T := by fun_prop
  have hT0 : T 0 = g 0 := by
    change ∑ j ∈ Finset.range p, iteratedDerivWithin j g X 0 / j.factorial * (0 : ℝ) ^ j = g 0
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [zero_pow hj])
      (fun h => absurd (Finset.mem_range.2 hp) h)]
    simp
  have hb : Tendsto (fun x : ℝ => C * |x| ^ p) (𝓝[X] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => C * |x| ^ p) := by fun_prop
    simpa [zero_pow (by omega : p ≠ 0)] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun x => g x - T x) (𝓝[X] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_eq_abs]
    exact hg.2.2 x hx
  simpa [hT0] using hR.add ((hT.tendsto 0).mono_left nhdsWithin_le_nhds)

theorem tendsto_nhdsLT_zero_of_eq_ite {p : ℕ} {C : ℝ} (hp : 1 ≤ p) {f gp gm : ℝ → ℝ}
    (hgm : gm ∈ taylorClass p C (Iic 0)) (hf : ∀ x, f x = if 0 ≤ x then gp x else gm x) :
    Tendsto f (𝓝[<] 0) (𝓝 (gm 0)) := by
  refine ((tendsto_of_mem_taylorClass hp hgm).mono_left
    (nhdsWithin_mono _ Iio_subset_Iic_self)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hf x, ite_eq_right (not_le.mpr hx)]

/-- **The jump of a function in the regression-discontinuity class.** Let $p \ge 1$ be an
integer, $C$ a real number, $g_+ : \mathbb R \to \mathbb R$ any function and
$g_- \in \mathcal F_{T,p}(C; (-\infty, 0])$, the set of functions $g : \mathbb R \to \mathbb R$
that are $p - 1$ times differentiable at $0$ within $(-\infty, 0]$ and satisfy
$|g(x) - \sum_{j=0}^{p-1} g^{(j)}(0)\, x^j / j!| \le C|x|^p$ for all $x \le 0$, where $g^{(j)}$ is
the $j$-th derivative of $g$ within $(-\infty, 0]$ (one-sided at $0$, and read as $0$ where it
does not exist). Let $f(x) = g_+(x)$ for $x \ge 0$ and $f(x) = g_-(x)$ for $x < 0$. Then the jump
of $f$ at $0$, $Lf = f(0) - \lim_{x \uparrow 0} f(x)$ (the limit read as $f(0)$ when $f$ has no
limit from the left at $0$), equals $g_+(0) - g_-(0)$, whatever the choice of $g_+$ and $g_-$.

Source: derived here. -/
theorem rdJump_eq_sub {p : ℕ} {C : ℝ} (hp : 1 ≤ p) {f gp gm : ℝ → ℝ}
    (hgm : gm ∈ taylorClass p C (Iic 0)) (hf : ∀ x, f x = if 0 ≤ x then gp x else gm x) :
    rdJump f = gp 0 - gm 0 := by
  rw [rdJump, leftLim_eq_of_tendsto (tendsto_nhdsLT_zero_of_eq_ite hp hgm hf), hf 0,
    ite_eq_left le_rfl]

section Polynomial

open Polynomial

-- The iterated derivatives within `s` of a polynomial function are those of the polynomial at
-- every point of `s` when `s` has unique derivatives. Copies of this argument in other modules
-- are private, and pinned Mathlib has no public form of it.
private lemma iteratedDerivWithin_eval_eqOn {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (q : ℝ[X])
    (j : ℕ) :
    EqOn (iteratedDerivWithin j (fun x => q.eval x) s) (fun x => (derivative^[j] q).eval x) s := by
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hx), Function.iterate_succ_apply']
    exact (derivative^[j] q).derivWithin (hs x hx)

-- A polynomial of degree less than `p` is its own Taylor polynomial of order `p - 1` at `0`.
private lemma sum_iterate_derivative_eval_zero {p : ℕ} {q : ℝ[X]} (hq : q.degree < p) (x : ℝ) :
    ∑ j ∈ Finset.range p, (derivative^[j] q).eval 0 / j.factorial * x ^ j = q.eval x := by
  have hterm (j : ℕ) : (derivative^[j] q).eval 0 / j.factorial * x ^ j = q.coeff j * x ^ j := by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · exact (eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hq0).2 hq) x).symm

-- A polynomial of degree less than `p` lies in the Taylor class with `C = 0` on a set with unique
-- derivatives that contains `0`.
private lemma eval_mem_taylorClass {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (h0 : (0 : ℝ) ∈ s)
    {p : ℕ} {q : ℝ[X]} (hq : q.degree < p) : (fun x => q.eval x) ∈ taylorClass p 0 s := by
  have hD := iteratedDerivWithin_eval_eqOn hs q
  have hdiff (j : ℕ) {x : ℝ} (hx : x ∈ s) :
      DifferentiableWithinAt ℝ (iteratedDerivWithin j (fun x => q.eval x) s) s x :=
    (derivative^[j] q).differentiableAt.differentiableWithinAt.congr (hD j) (hD j hx)
  refine ⟨fun j _ => eventually_nhdsWithin_of_forall fun x hx => hdiff j hx,
    fun j _ => hdiff j h0, fun x _ => ?_⟩
  rw [Finset.sum_congr rfl fun j _ => by rw [hD j h0], sum_iterate_derivative_eval_zero hq x]
  simp

-- With `C = 0` the Taylor bound makes a member of the Taylor class a polynomial of degree less
-- than `p` on `s`.
private lemma exists_eq_eval_of_mem_taylorClass_zero {p : ℕ} {s : Set ℝ} {g : ℝ → ℝ}
    (hg : g ∈ taylorClass p 0 s) : ∃ q : ℝ[X], q.degree < p ∧ ∀ x ∈ s, g x = q.eval x := by
  refine ⟨∑ j : Fin p, C (iteratedDerivWithin j g s 0 / (j : ℕ).factorial) * X ^ (j : ℕ),
    degree_sum_fin_lt _, fun x hx => ?_⟩
  have h := hg.2.2 x hx
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h
  rw [h, eval_finsetSum, Finset.sum_range]
  simp

/-- **Piecewise polynomials.** Let $p \ge 0$ be an integer. A function
$f : \mathbb R \to \mathbb R$ lies in $\mathcal F_{\mathrm{RDT},p}(0)$ if and only if there are real
polynomials $q_+$ and $q_-$ of degree less than $p$ (at most $p - 1$; only the zero polynomial
when $p = 0$) with $f(x) = q_+(x)$ for $x \ge 0$ and $f(x) = q_-(x)$ for $x < 0$. Here
$\mathcal F_{\mathrm{RDT},p}(0)$ is the set of functions $f$ for which there are
$g_+ \in \mathcal F_{T,p}(0; [0, \infty))$ and $g_- \in \mathcal F_{T,p}(0; (-\infty, 0])$ with
$f = g_+$ on $[0, \infty)$ and $f = g_-$ on $(-\infty, 0)$, where, for $X = [0, \infty)$ and
$X = (-\infty, 0]$, $\mathcal F_{T,p}(0; X)$ is the set of functions $g : \mathbb R \to \mathbb R$
that are $p - 1$ times differentiable at $0$ within $X$ and satisfy
$g(x) = \sum_{j=0}^{p-1} g^{(j)}(0)\, x^j / j!$ for all $x \in X$, with $g^{(j)}$ the $j$-th
derivative of $g$ within $X$ (one-sided at $0$, and read as $0$ where it does not exist).

Source: derived here; [T. B. Armstrong and M. Kolesár, *Optimal inference in a class of
regression models* (§3.3, p. 18)][armstrong2017optimalv4] refers to
$\mathcal F_{\mathrm{RDT},p}(0)$ as the piecewise polynomials. -/
theorem mem_rdTaylorClass_zero_iff {p : ℕ} {f : ℝ → ℝ} :
    f ∈ rdTaylorClass p 0 ↔ ∃ qp qm : ℝ[X], qp.degree < p ∧ qm.degree < p ∧
      ∀ x, f x = if 0 ≤ x then qp.eval x else qm.eval x := by
  constructor
  · rintro ⟨gp, hgp, gm, hgm, hf⟩
    obtain ⟨qp, hqp, hgp2⟩ := exists_eq_eval_of_mem_taylorClass_zero hgp
    obtain ⟨qm, hqm, hgm2⟩ := exists_eq_eval_of_mem_taylorClass_zero hgm
    refine ⟨qp, qm, hqp, hqm, fun x => ?_⟩
    rw [hf x]
    split_ifs with hx
    · exact hgp2 x hx
    · exact hgm2 x (le_of_lt (not_le.mp hx))
  · rintro ⟨qp, qm, hqp, hqm, hf⟩
    exact ⟨_, eval_mem_taylorClass (uniqueDiffOn_Ici 0) self_mem_Ici hqp,
      _, eval_mem_taylorClass (uniqueDiffOn_Iic 0) self_mem_Iic hqm, hf⟩

end Polynomial

/-- **Normality of linear estimators in the regression-discontinuity model.** In the RD model the
design points $x_1, \dots, x_n \in \mathbb R$ are fixed, $\sigma^2 : \mathbb R \to [0, \infty)$ is a
known variance function, and the errors $u_1, \dots, u_n$ are real random variables on a measurable
space $\Omega$ with a measure $P$, independent under $P$ (independence includes $P(\Omega) = 1$),
with $u_i$ normal with mean $0$ and variance $\sigma^2(x_i)$ under $P$ (the point mass at $0$ when
$\sigma^2(x_i) = 0$). For functions $f, w : \mathbb R \to \mathbb R$ let $y_i = f(x_i) + u_i$ and
$\hat L = \sum_{i=1}^n w(x_i)\, y_i$. Then $\hat L$ is normal under $P$ with mean
$Lf + \mathrm{bias}_f(\hat L) = \sum_i w(x_i)\, f(x_i)$ and variance
$\mathrm{sd}(\hat L)^2 = \sum_i w(x_i)^2 \sigma^2(x_i)$, in which $f$ does not appear. Here
$Lf = f(0) - \lim_{x \uparrow 0} f(x)$ is the jump of $f$ at $0$ (the limit read as $f(0)$ when $f$
has no limit from the left at $0$), $\mathrm{bias}_f(\hat L) = \sum_i w(x_i)\, f(x_i) - Lf$ is
the bias and $\mathrm{sd}(\hat L) = (\sum_i w(x_i)^2 \sigma^2(x_i))^{1/2}$ the standard
deviation of $\hat L$.

Source: [T. B. Armstrong and M. Kolesár, *Optimal inference in a class of regression models*
(§2.2, p. 10)][armstrong2017optimalv4], which states, in the model (1) (§2, p. 5) with
$f \in \mathcal F_{\mathrm{RDT},p}(C)$, that each estimator (10) is normal with variance
$\sum_i (w_+(x_i, h_+) + w_-(x_i, h_-))^2 \sigma^2(x_i)$, the same for every such $f$, for
smoothing parameters $h_+$ and $h_-$, with $w_+$ vanishing below the cutoff and $w_-$ at and
above it and the weight function $w = w_+ - w_-$, so that $(w_+ + w_-)^2 = w^2$. The mean is the
one §3.2 (p. 15) gives for affine estimators; the statement for every $f$ and every $w$ is derived
here. -/
theorem hasLaw_linearEstimator {n : ℕ} (x : Fin n → ℝ) (σsq : ℝ → ℝ≥0) (w f : ℝ → ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {u : Fin n → Ω → ℝ}
    (hu : iIndepFun u P) (hlaw : ∀ i, HasLaw (u i) (gaussianReal 0 (σsq (x i))) P) :
    HasLaw (fun ω => linearEstimator x w fun i => f (x i) + u i ω)
      (gaussianReal (rdJump f + linearEstimatorBias x w f) (linearEstimatorSd x σsq w ^ 2)) P := by
  have hy (i : Fin n) :
      HasLaw (fun ω => f (x i) + u i ω) (gaussianReal (f (x i)) (σsq (x i))) P := by
    simpa using gaussianReal_const_add (hlaw i) (f (x i))
  have hind : iIndepFun (fun i ω => f (x i) + u i ω) P :=
    hu.comp (fun i t => f (x i) + t) fun i => measurable_const_add (f (x i))
  have h := hind.hasLaw_sum_mul_gaussianReal hy fun i => w (x i)
  rw [linearEstimatorBias, add_sub_cancel, linearEstimatorSd, NNReal.sq_sqrt]
  exact h

/-- **The bias is the mean error.** Let $x_1, \dots, x_n \in \mathbb R$ be design points and
$f, w : \mathbb R \to \mathbb R$ functions, and let $u_1, \dots, u_n$ be integrable real random
variables with mean $0$ on a probability space $(\Omega, P)$. For the outcomes
$y_i = f(x_i) + u_i$ and the linear estimator $\hat L = \sum_{i=1}^n w(x_i)\, y_i$,

$$
\mathrm{bias}_f(\hat L) = E_P \hat L - Lf,
$$

where $\mathrm{bias}_f(\hat L) = \sum_i w(x_i)\, f(x_i) - Lf$ and
$Lf = f(0) - \lim_{x \uparrow 0} f(x)$ is the jump of $f$ at $0$, the limit being read as $f(0)$
when $f$ has no limit from the left at $0$.

Source: derived here. -/
theorem linearEstimatorBias_eq_integral_sub {n : ℕ} (x : Fin n → ℝ) (w f : ℝ → ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Fin n → Ω → ℝ} (hint : ∀ i, Integrable (u i) P) (hmean : ∀ i, ∫ ω, u i ω ∂P = 0) :
    linearEstimatorBias x w f =
      (∫ ω, linearEstimator x w (fun i => f (x i) + u i ω) ∂P) - rdJump f := by
  have h : ∫ ω, linearEstimator x w (fun i => f (x i) + u i ω) ∂P = ∑ i, w (x i) * f (x i) := by
    have hi (i : Fin n) : Integrable (fun ω => w (x i) * (f (x i) + u i ω)) P :=
      ((integrable_const (f (x i))).add (hint i)).const_mul (w (x i))
    simp only [linearEstimator]
    rw [integral_finsetSum Finset.univ fun i _ => hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_add (integrable_const _) (hint i), integral_const, hmean i]
    simp
  rw [h, linearEstimatorBias]

end Domains.Economics.RegressionDiscontinuity
