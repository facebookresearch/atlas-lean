/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Support
public import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# Clonal carcinogenesis and tumor growth

Formal target statements for two theorems of mathematical oncology.

1. **Two-stage clonal expansion hazard.** There are $X$ normal stem cells, each producing
   initiated cells as a Poisson process of rate $\nu_1$. Each initiated cell divides into two
   initiated cells at rate $\alpha$, dies or differentiates at rate $\beta$, and divides into one
   initiated and one malignant cell at rate $\mu$. The cancer hazard of this model has the closed
   form $h(t) = \nu_1 X \mu \, (e^{(B - A)t} - 1) / (B e^{(B - A)t} - A)$, where $A < 0 < B$ are
   the roots of $z^2 + (\alpha - \beta - \mu) z - \alpha \mu = 0$. The hazard starts at $0$ with
   slope $\nu_1 X \mu$ and increases to the plateau $\nu_1 X \mu / B$.
2. **Hele–Shaw limit of a mechanical tumor model.** A cell density $n_m \ge 0$ on
   $\mathbb{R}^d$ moves by Darcy's law with pressure $p_m = \frac{m}{m-1} n_m^{m-1}$ and grows at
   a rate $G(p_m)$ that decreases and vanishes at a homeostatic pressure $p_H > 0$:
   $\partial_t n_m - \operatorname{div}(n_m \nabla p_m) = n_m G(p_m)$. As the stiffness exponent
   $m$ tends to infinity, $n_m$ and $p_m$ converge in $L^1((0, T) \times \mathbb{R}^d)$ to a weak
   solution of a free-boundary problem of Hele–Shaw type. Perthame, Quirós and Vázquez derive
   the geometric motion of the tumor boundary with normal speed $\lvert \nabla p_\infty \rvert$
   only formally, and state that it is no longer true when the limit initial density is below
   $1$ on a set of positive measure, since the tumor may then meet such regions
   (arXiv:1301.2612v1, Section 2.1, eqs. (2.9)–(2.11), pp. 6–7). The weak formulation is what
   is stated here.

## References

- A. F. Brouwer, R. Meza and M. C. Eisenberg, *Parameter estimation for multistage clonal
  expansion models from cancer incidence data: A practical identifiability analysis*, PLoS
  Comput. Biol. 13(3) (2017), e1005431 (Methods, eq. (1), p. 3, and eq. (2), p. 4),
  https://doi.org/10.1371/journal.pcbi.1005431. The paper credits the two-stage model to
  S. H. Moolgavkar and D. J. Venzon (1979) and S. H. Moolgavkar and A. G. Knudson (1981), and its
  hazard to E. G. Luebeck and S. H. Moolgavkar (2002) and R. Meza, J. Jeon, S. H. Moolgavkar and
  E. G. Luebeck (2008).
- T. Antal and P. L. Krapivsky, *Exact solution of a two-type branching process: models of tumor
  progression*, J. Stat. Mech. (2011), read at arXiv:1105.1157v1 (eq. (10a), p. 2, and
  Appendix A, p. 9), https://arxiv.org/abs/1105.1157v1.
- B. Perthame, F. Quirós and J. L. Vázquez, *The Hele–Shaw asymptotics for mechanical models of
  tumor growth*, Arch. Ration. Mech. Anal. 212 (2014), 93–127,
  https://doi.org/10.1007/s00205-013-0704-y; read at arXiv:1301.2612v1 (eqs. (1.1)–(1.3), p. 2;
  Section 2, eqs. (2.1)–(2.4) and Theorem 2.1, p. 4; Theorem 2.3 and eq. (2.8), p. 5; Section
  2.1, eqs. (2.9)–(2.11), pp. 6–7; Theorem 2.4 and the paragraph after it, pp. 7–8),
  https://arxiv.org/abs/1301.2612v1.
-/

@[expose] public section

open Filter Topology MeasureTheory Laplacian
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)

namespace WantedExt.Biology.ClonalCarcinogenesisTumorGrowthWanted

/-! ## Two-stage clonal expansion hazard -/

/-- **Two-stage clonal expansion hazard, as a statement to prove.** Let $X > 0$ be the number of
normal stem cells and $\nu_1 > 0$ the rate at which one normal stem cell produces initiated
cells, and let each initiated cell divide into two initiated cells at rate $\alpha > 0$, die or
differentiate at rate $\beta \ge 0$, and divide into one initiated and one malignant cell at
rate $\mu > 0$. The statement takes the following as the definition of the model. The function
$P : \mathbb{R} \to \mathbb{R}$ is any function with $P(0) = 1$ such that, for every $t \ge 0$,
$P$ has derivative $\alpha P(t)^2 + \beta - (\alpha + \beta + \mu) P(t)$ at $t$ within
$[0, \infty)$ (a one-sided derivative at $t = 0$; $P$ is unconstrained for $t < 0$), and

$$S(t) = \exp\Big(-\nu_1 X \int_0^t \big(1 - P(s)\big) \, ds\Big).$$

In the stochastic model, $P(t)$ is the probability that one initiated cell has produced no
malignant cell by time $t$, and $S(t)$ is the probability of no malignant cell by age $t$ when
initiated cells arise as a Poisson process of rate $\nu_1 X$; the statement does not derive
these from the branching process. Let

$$A = \frac{-(\alpha - \beta - \mu) - \sqrt{(\alpha - \beta - \mu)^2 + 4 \alpha \mu}}{2}, \qquad
B = \frac{-(\alpha - \beta - \mu) + \sqrt{(\alpha - \beta - \mu)^2 + 4 \alpha \mu}}{2},$$

and $h(t) = \nu_1 X \mu \, (e^{(B - A)t} - 1) / (B e^{(B - A)t} - A)$ for every real $t$. Then:

1. (Roots) $A < 0 < B$, and $A$ and $B$ are roots of the quadratic equation
   $z^2 + (\alpha - \beta - \mu) z - \alpha \mu = 0$;
2. (Single clone) for every $t \ge 0$, $P(t) = 1 - h(t) / (\nu_1 X)$ and $0 < P(t) \le 1$;
3. (Survival) for every $t \ge 0$,
   $S(t) = \big((B - A) e^{Bt} / (B e^{(B - A)t} - A)\big)^{\nu_1 X / \alpha}$;
4. (Hazard) for every $t > 0$, $S$ is differentiable at $t$ with $S'(t) = -h(t) S(t)$, so
   $h(t) = -S'(t) / S(t)$ is the cancer hazard;
5. (Small ages) $h(0) = 0$, and $h$ is differentiable at $0$ with $h'(0) = \nu_1 X \mu$;
6. (Plateau) $h$ is strictly increasing on $[0, \infty)$, $h(t) < \nu_1 X \mu / B$ for every
   $t \ge 0$, and $h(t) \to \nu_1 X \mu / B$ as $t \to \infty$.

Source: A. F. Brouwer, R. Meza and M. C. Eisenberg, *Parameter estimation for multistage clonal
expansion models from cancer incidence data: A practical identifiability analysis*, PLoS
Comput. Biol. 13(3) (2017), e1005431 (Methods, eq. (1), p. 3, and eq. (2), p. 4),
https://doi.org/10.1371/journal.pcbi.1005431: the roots $p_2$ and $q_2$ (here $A$ and $B$) and
the two-stage hazard $h_2$, which equals $h$ because $p_2 q_2 = -\alpha \mu$; the paper credits
the model to Moolgavkar and Venzon (1979) and Moolgavkar and Knudson (1981), and the hazard to
Luebeck and Moolgavkar (2002) and Meza, Jeon, Moolgavkar and Luebeck (2008). The equation for
$P$ specializes the backward Kolmogorov equation of T. Antal and P. L. Krapivsky, *Exact
solution of a two-type branching process: models of tumor progression*, J. Stat. Mech. (2011),
read at arXiv:1105.1157v1 (eq. (10a), p. 2, with mutation at division as in Appendix A,
p. 9), https://arxiv.org/abs/1105.1157v1, to malignant cells that neither divide nor die, at no
malignant cell; that paper rescales time so that the division rate is $1$ (this specialization
is derived here). The sources do not prove items 2, 3, 5 and 6.
-/
theorem_wanted mvk_two_stage_clonal_expansion_hazard
    (ν₁ X α β μ : ℝ) (hν₁ : 0 < ν₁) (hX : 0 < X) (hα : 0 < α) (hβ : 0 ≤ β) (hμ : 0 < μ)
    (P : ℝ → ℝ)
    (hP : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt P (α * P t ^ 2 + β - (α + β + μ) * P t) (Set.Ici 0) t)
    (hP0 : P 0 = 1) :
    let A := (-(α - β - μ) - Real.sqrt ((α - β - μ) ^ 2 + 4 * α * μ)) / 2
    let B := (-(α - β - μ) + Real.sqrt ((α - β - μ) ^ 2 + 4 * α * μ)) / 2
    let h : ℝ → ℝ := fun t =>
      ν₁ * X * μ * (Real.exp ((B - A) * t) - 1) / (B * Real.exp ((B - A) * t) - A)
    let S : ℝ → ℝ := fun t => Real.exp (-(ν₁ * X * ∫ s in (0 : ℝ)..t, (1 - P s)))
    A < 0 ∧ 0 < B ∧
    A ^ 2 + (α - β - μ) * A - α * μ = 0 ∧ B ^ 2 + (α - β - μ) * B - α * μ = 0 ∧
    (∀ t : ℝ, 0 ≤ t → P t = 1 - h t / (ν₁ * X) ∧ 0 < P t ∧ P t ≤ 1) ∧
    (∀ t : ℝ, 0 ≤ t →
      S t = ((B - A) * Real.exp (B * t) / (B * Real.exp ((B - A) * t) - A)) ^ (ν₁ * X / α)) ∧
    (∀ t : ℝ, 0 < t → HasDerivAt S (-(h t * S t)) t) ∧
    h 0 = 0 ∧ HasDerivAt h (ν₁ * X * μ) 0 ∧
    StrictMonoOn h (Set.Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → h t < ν₁ * X * μ / B) ∧
    Tendsto h atTop (𝓝 (ν₁ * X * μ / B))

/-! ## Hele–Shaw limit of the porous-medium tumor model -/

/-- **Space-time test function.** For a dimension $d$ ($d = 0$ included), a function
$\varphi(t, x)$ of $t \in \mathbb{R}$ and $x \in \mathbb{R}^d$ is a space-time test function
when it is infinitely differentiable on $\mathbb{R} \times \mathbb{R}^d$ and has compact support
contained in $(0, \infty) \times \mathbb{R}^d$. These are the smooth functions with compact
support in the open set $(0, \infty) \times \mathbb{R}^d$, extended by $0$: the test functions
of distributions on that set.

Source: B. Perthame, F. Quirós and J. L. Vázquez, *The Hele–Shaw asymptotics for mechanical
models of tumor growth*, Arch. Ration. Mech. Anal. 212 (2014), 93–127; read at arXiv:1301.2612v1
(notation paragraph and Theorem 2.1 with eq. (2.3), p. 4; proof of Theorem 2.3, p. 13; proof of
Lemma 2.5, p. 14), https://arxiv.org/abs/1301.2612v1: the limit equation (2.3) holds in the
distributions on $Q = \mathbb{R}^N \times (0, \infty)$, the same set with the coordinates in the
other order, and the proofs test against smooth functions with compact support in $Q$, whose
support starts at a positive time.
-/
def IsSpaceTimeTestFunction {d : ℕ} (φ : ℝ → E d → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry φ) ∧ HasCompactSupport (Function.uncurry φ) ∧
    tsupport (Function.uncurry φ) ⊆ Set.Ioi 0 ×ˢ Set.univ

/-- **Bounded weak solution of the porous-medium tumor model.** Fix a dimension $d$ ($d = 0$
included), a growth rate $G : \mathbb{R} \to \mathbb{R}$, a real stiffness exponent $m$ and an
initial density $n^0 : \mathbb{R}^d \to \mathbb{R}$, and write
$p(\rho) = \frac{m}{m - 1} \rho^{m - 1}$ for the pressure at density $\rho$. A function
$n(t, x)$ of $t \in \mathbb{R}$ and $x \in \mathbb{R}^d$ is a bounded weak solution of
$\partial_t n = \Delta (n^m) + n \, G(p(n))$ with $n(0, \cdot) = n^0$ on
$[0, \infty) \times \mathbb{R}^d$ when:

1. $n(t, x) \ge 0$ for every $t \ge 0$ and $x \in \mathbb{R}^d$, and for every $T > 0$ there is
   a constant $C$ with $n(t, x) \le C$ for $0 \le t \le T$ and every $x$, and $n$ is integrable
   on $(0, T) \times \mathbb{R}^d$;
2. for every $t \ge 0$ the function $n(t, \cdot)$ is integrable on $\mathbb{R}^d$; for every
   $t_0 \ge 0$, $\int_{\mathbb{R}^d} \lvert n(t, x) - n(t_0, x) \rvert \, dx \to 0$ as $t \to t_0$
   with $t \ge 0$; and $n(0, x) = n^0(x)$ for every $x$;
3. for every infinitely differentiable function $\varphi(t, x)$ on $\mathbb{R} \times \mathbb{R}^d$
   with compact support contained in $(0, \infty) \times \mathbb{R}^d$, the integral over
   $\mathbb{R} \times \mathbb{R}^d$ of
   $n \, \partial_t \varphi + n^m \, \Delta_x \varphi + n \, G(p(n)) \, \varphi$ is $0$, where
   $\Delta_x$ is the Laplacian in $x$.

Integrals are Lebesgue integrals; the integral of a function that is not integrable is read as
$0$, and so is $\frac{m}{m - 1}$ when $m = 1$. Since $n \nabla_x p(n) = \nabla_x (n^m)$ for
smooth positive $n$, item 3 is the distributional form of
$\partial_t n - \operatorname{div}_x (n \nabla_x p) = n \, G(p)$ with $p = p(n)$.

Source: B. Perthame, F. Quirós and J. L. Vázquez, *The Hele–Shaw asymptotics for mechanical
models of tumor growth*, Arch. Ration. Mech. Anal. 212 (2014), 93–127; read at arXiv:1301.2612v1
(Section 2 with eq. (2.1), and the first paragraph of Section 2.1, p. 4),
https://arxiv.org/abs/1301.2612v1: the equation, with the source's $\Phi$ for $G$ and its
pressure law (1.3) rescaled in Section 2 to packing density $\varrho_c = 1$, and its bounded weak
solutions. The weak formulation spelled out here (test functions supported in
$(0, \infty) \times \mathbb{R}^d$, continuity into $L^1(\mathbb{R}^d)$) is this module's own
choice.
-/
def IsPorousMediumTumorSolution {d : ℕ} (G : ℝ → ℝ) (m : ℝ) (n₀ : E d → ℝ) (n : ℝ → E d → ℝ) :
    Prop :=
  let p : ℝ → ℝ := fun ρ => m / (m - 1) * ρ ^ (m - 1)
  (∀ t : ℝ, 0 ≤ t → ∀ x, 0 ≤ n t x) ∧
  (∀ T : ℝ, 0 < T → ∃ C : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x, n t x ≤ C) ∧
  (∀ T : ℝ, 0 < T → IntegrableOn (Function.uncurry n) (Set.Ioo 0 T ×ˢ Set.univ)) ∧
  (∀ t : ℝ, 0 ≤ t → Integrable (n t)) ∧
  (∀ t₀ : ℝ, 0 ≤ t₀ →
    Tendsto (fun t => ∫ x, |n t x - n t₀ x|) (𝓝[Set.Ici 0] t₀) (𝓝 0)) ∧
  n 0 = n₀ ∧
  ∀ φ : ℝ → E d → ℝ, IsSpaceTimeTestFunction φ →
    ∫ z : ℝ × E d,
      (n z.1 z.2 * deriv (fun s => φ s z.2) z.1 + n z.1 z.2 ^ m * Δ (φ z.1) z.2 +
        n z.1 z.2 * G (p (n z.1 z.2)) * φ z.1 z.2) = 0

/-- **Hele–Shaw limit of the porous-medium tumor model, as a statement to prove.** Fix a
dimension $d$ ($d = 0$ included); integrals are Lebesgue integrals, and a test function is an
infinitely differentiable function $\varphi(t, x)$ of $t \in \mathbb{R}$ and
$x \in \mathbb{R}^d$ with compact support contained in $(0, \infty) \times \mathbb{R}^d$. Let
$G : \mathbb{R} \to \mathbb{R}$ be continuously differentiable with $G'(p) < 0$ for every real
$p$, and let $p_H > 0$ satisfy $G(p_H) = 0$. For real $m > 1$ and $\rho \ge 0$ write
$P_m(\rho) = \frac{m}{m - 1} \rho^{m - 1}$. Let $n^0_m : \mathbb{R}^d \to \mathbb{R}$, one for
each real $m$, and $n^0_\infty : \mathbb{R}^d \to \mathbb{R}$ be initial densities and $C$ and
$R$ real numbers, and assume, for every $m > 1$:

- $n^0_m(x) \ge 0$ and $P_m(n^0_m(x)) \le p_H$ for every $x \in \mathbb{R}^d$;
- $n^0_m$ and $n^0_\infty$ are integrable, and
  $\int_{\mathbb{R}^d} \lvert n^0_m - n^0_\infty \rvert \, dx \to 0$ as $m \to \infty$;
- for every coordinate direction $i$ there is an integrable function $g$ on $\mathbb{R}^d$ with
  $\int \lvert g \rvert \, dx \le C$ that is a weak partial derivative of $n^0_m$ in direction
  $i$: $\int n^0_m \, \partial_i \psi \, dx = -\int g \, \psi \, dx$ for every infinitely
  differentiable $\psi$ with compact support in $\mathbb{R}^d$;
- $n^0_m(x) = 0$ whenever $\lvert x \rvert > R$.

For every $m > 1$ let $n_m(t, x)$ be a bounded weak solution of
$\partial_t n = \Delta (n^m) + n \, G(P_m(n))$ with initial density $n^0_m$: $n_m(t, x) \ge 0$
for $t \ge 0$; for every $T > 0$, $n_m$ is bounded above on $[0, T] \times \mathbb{R}^d$ and
integrable on $(0, T) \times \mathbb{R}^d$; every $n_m(t, \cdot)$ with $t \ge 0$ is integrable,
$t \mapsto n_m(t, \cdot)$ is continuous from $[0, \infty)$ into $L^1(\mathbb{R}^d)$, and
$n_m(0, x) = n^0_m(x)$ for every $x$; and for every test function $\varphi$ the integral over
$\mathbb{R} \times \mathbb{R}^d$ of
$n_m \partial_t \varphi + n_m^m \Delta_x \varphi + n_m G(P_m(n_m)) \varphi$ is $0$. Then there
are functions $n_\infty, p_\infty : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ and
$D : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$ such that:

1. (Strong convergence) for every $T > 0$, $n_\infty$ and $p_\infty$ are integrable on
   $(0, T) \times \mathbb{R}^d$, and the integrals over $(0, T) \times \mathbb{R}^d$ of
   $\lvert n_m - n_\infty \rvert$ and of $\lvert P_m(n_m) - p_\infty \rvert$ tend to $0$ as
   $m \to \infty$ through all real $m$, not only along a subsequence;
2. (Hele–Shaw graph) for almost every $(t, x) \in (0, \infty) \times \mathbb{R}^d$,
   $0 \le n_\infty(t, x) \le 1$, $0 \le p_\infty(t, x) \le p_H$ and
   $p_\infty(t, x) (1 - n_\infty(t, x)) = 0$, so $n_\infty = 1$ where $p_\infty > 0$;
3. (Initial trace) every $n_\infty(t, \cdot)$ with $t \ge 0$ is integrable,
   $n_\infty(0, x) = n^0_\infty(x)$ for every $x$, and $t \mapsto n_\infty(t, \cdot)$ is
   continuous from $[0, \infty)$ into $L^1(\mathbb{R}^d)$;
4. (Limit equation) for every test function $\varphi$, the integral over
   $\mathbb{R} \times \mathbb{R}^d$ of
   $n_\infty \partial_t \varphi + p_\infty \Delta_x \varphi + n_\infty G(p_\infty) \varphi$ is
   $0$: the equation $\partial_t n_\infty = \Delta p_\infty + n_\infty G(p_\infty)$ holds in
   distributions on $(0, \infty) \times \mathbb{R}^d$;
5. (Pressure gradient) for every $T > 0$, $D$ is square integrable on
   $(0, T) \times \mathbb{R}^d$, and $D$ is the distributional gradient of $p_\infty$ in $x$:
   $\iint p_\infty \nabla_x \varphi = -\iint \varphi D$ over $\mathbb{R} \times \mathbb{R}^d$ for
   every test function $\varphi$;
6. (Complementarity relation) for almost every $t > 0$, the functions
   $x \mapsto \lvert D(t, x) \rvert^2$ and $x \mapsto p_\infty(t, x) G(p_\infty(t, x))$ are
   integrable on $\mathbb{R}^d$, and the integral over $\mathbb{R}^d$ of
   $-\lvert D(t, x) \rvert^2 + p_\infty(t, x) G(p_\infty(t, x))$ in $x$ is $0$: the integrated
   form of $p_\infty (\Delta p_\infty + G(p_\infty)) = 0$.

Source: B. Perthame, F. Quirós and J. L. Vázquez, *The Hele–Shaw asymptotics for mechanical
models of tumor growth*, Arch. Ration. Mech. Anal. 212 (2014), 93–127; read at arXiv:1301.2612v1
(eqs. (1.2)–(1.3), p. 2; Section 2 with eqs. (2.1)–(2.2), Theorem 2.1 and eqs. (2.3)–(2.4),
p. 4; the bound $\nabla p_\infty \in L^2(Q_T)$, Theorem 2.3 and eq. (2.8), p. 5; Theorem 2.4
and the paragraph after it, pp. 7–8), https://arxiv.org/abs/1301.2612v1. The source's $\Phi$
and $p_M$ are $G$ and $p_H$ here, and Section 2 rescales the packing density to $1$. Theorem 2.1
gives convergence along subsequences; the paragraph after Theorem 2.4 gives convergence of the
whole family for uniformly compactly supported initial data. The hypothesis on the derivatives
of $n^0_m$ is a $W^{1,1}$ bound, narrower than the source's bound (2.2) on
$\lVert \partial_{x_i} \varrho^0_m \rVert_{L^1}$, read in $BV$. The weak formulations of the
solutions $n_m$ and of items 4 and 5 (test functions supported in
$(0, \infty) \times \mathbb{R}^d$) are this module's own choice.
-/
theorem_wanted perthame_quiros_vazquez_hele_shaw_limit
    {d : ℕ} (G : ℝ → ℝ) (pH : ℝ) (_hpH : 0 < pH) (hG : ContDiff ℝ 1 G)
    (hG' : ∀ p : ℝ, deriv G p < 0) (hGpH : G pH = 0)
    (n₀ : ℝ → E d → ℝ) (n₀lim : E d → ℝ)
    (hn₀_nonneg : ∀ m : ℝ, 1 < m → ∀ x, 0 ≤ n₀ m x)
    (hn₀_pressure : ∀ m : ℝ, 1 < m → ∀ x, m / (m - 1) * n₀ m x ^ (m - 1) ≤ pH)
    (hn₀_int : ∀ m : ℝ, 1 < m → Integrable (n₀ m)) (hn₀lim_int : Integrable n₀lim)
    (hn₀_lim : Tendsto (fun m => ∫ x, |n₀ m x - n₀lim x|) atTop (𝓝 0))
    (C : ℝ)
    (hn₀_grad : ∀ m : ℝ, 1 < m → ∀ i : Fin d, ∃ g : E d → ℝ,
      Integrable g ∧ IsWeakPartialDerivOn Set.univ i (n₀ m) g ∧ ∫ x, |g x| ≤ C)
    (Rsupp : ℝ) (hn₀_supp : ∀ m : ℝ, 1 < m → ∀ x, Rsupp < ‖x‖ → n₀ m x = 0)
    (n : ℝ → ℝ → E d → ℝ)
    (hn : ∀ m : ℝ, 1 < m → IsPorousMediumTumorSolution G m (n₀ m) (n m)) :
    let P : ℝ → ℝ → ℝ := fun m ρ => m / (m - 1) * ρ ^ (m - 1)
    ∃ (nInf pInf : ℝ → E d → ℝ) (Dp : ℝ → E d → E d),
      (∀ T : ℝ, 0 < T →
        IntegrableOn (Function.uncurry nInf) (Set.Ioo 0 T ×ˢ Set.univ) ∧
        IntegrableOn (Function.uncurry pInf) (Set.Ioo 0 T ×ˢ Set.univ) ∧
        Tendsto (fun m => ∫ z : ℝ × E d in Set.Ioo 0 T ×ˢ Set.univ,
          |n m z.1 z.2 - nInf z.1 z.2|) atTop (𝓝 0) ∧
        Tendsto (fun m => ∫ z : ℝ × E d in Set.Ioo 0 T ×ˢ Set.univ,
          |P m (n m z.1 z.2) - pInf z.1 z.2|) atTop (𝓝 0)) ∧
      (∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E d)))),
        0 ≤ nInf z.1 z.2 ∧ nInf z.1 z.2 ≤ 1 ∧ 0 ≤ pInf z.1 z.2 ∧ pInf z.1 z.2 ≤ pH ∧
        pInf z.1 z.2 * (1 - nInf z.1 z.2) = 0) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (nInf t)) ∧ nInf 0 = n₀lim ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ →
        Tendsto (fun t => ∫ x, |nInf t x - nInf t₀ x|) (𝓝[Set.Ici 0] t₀) (𝓝 0)) ∧
      (∀ φ : ℝ → E d → ℝ, IsSpaceTimeTestFunction φ →
        ∫ z : ℝ × E d, (nInf z.1 z.2 * deriv (fun s => φ s z.2) z.1 +
          pInf z.1 z.2 * Δ (φ z.1) z.2 + nInf z.1 z.2 * G (pInf z.1 z.2) * φ z.1 z.2) = 0) ∧
      (∀ T : ℝ, 0 < T →
        MemLp (fun z : ℝ × E d => Dp z.1 z.2) 2 (volume.restrict (Set.Ioo 0 T ×ˢ Set.univ))) ∧
      (∀ φ : ℝ → E d → ℝ, IsSpaceTimeTestFunction φ →
        ∫ z : ℝ × E d, pInf z.1 z.2 • gradient (φ z.1) z.2 =
          -∫ z : ℝ × E d, φ z.1 z.2 • Dp z.1 z.2) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Integrable (fun x => ‖Dp t x‖ ^ 2) ∧ Integrable (fun x => pInf t x * G (pInf t x)) ∧
        ∫ x, (-‖Dp t x‖ ^ 2 + pInf t x * G (pInf t x)) = 0

end WantedExt.Biology.ClonalCarcinogenesisTumorGrowthWanted
