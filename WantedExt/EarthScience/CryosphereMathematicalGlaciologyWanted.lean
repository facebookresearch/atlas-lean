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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cryosphere and mathematical glaciology

Formal target statements for four results on the standard continuum models of glacier and
ice-sheet flow:

1. **Schoof's marine ice-sheet instability theorem** (Schoof 2007): steady grounding lines of
   the leading-order boundary-layer model satisfy the flux balance `q_g(x_g) = 𝒜(x_g)`; for a
   strictly grounded steady state with a nondegenerate grounding line and positive accumulation
   inland, linear stability is decided by the sign of `q_g'(x_g) - a(x_g)`, and such a steady
   grounding line on a retrograde bed is unstable.
2. **Vialov–Nye–Halfar shallow-ice profiles** (Nye 1952; Vialov 1958; Halfar 1981; Bueler et
   al. 2005): the explicit Vialov steady profile, the Nye perfectly plastic profile, and the
   Halfar self-similar spreading solution of the isothermal shallow-ice equation.
3. **Iken's bound** (Iken 1981; Schoof 2005): with water-filled cavities, the mean basal drag
   over a periodic bed is at most `N tan β_max`.
4. **Röthlisberger's channel equilibrium** (Röthlisberger 1972): a melting and creep-closing
   subglacial channel has a unique steady state, whose effective pressure increases with
   discharge.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory

namespace WantedExt.EarthScience.CryosphereMathematicalGlaciologyWanted

noncomputable section

/-! ## Schoof's marine ice-sheet instability theorem -/

-- Marine ice-sheet parameters. Densities $0 < \rho_i < \rho_w$, gravity $g > 0$, rate factor
-- $A > 0$, flow exponent $n \ge 1$, sliding coefficient $C > 0$, sliding exponent $m > 0$, a $C^1$
-- bed depth $b$ with $b(x) > 0$ for $x \ge 0$, and a continuous accumulation rate $a$.
private structure MarineIceSheet where
  ρi : ℝ
  ρw : ℝ
  g : ℝ
  A : ℝ
  n : ℝ
  C : ℝ
  m : ℝ
  b : ℝ → ℝ
  a : ℝ → ℝ
  ρi_pos : 0 < ρi
  ρi_lt_ρw : ρi < ρw
  g_pos : 0 < g
  A_pos : 0 < A
  one_le_n : 1 ≤ n
  C_pos : 0 < C
  m_pos : 0 < m
  b_contDiff : ContDiff ℝ 1 b
  b_pos : ∀ x : ℝ, 0 ≤ x → 0 < b x
  a_continuous : Continuous a

namespace MarineIceSheet

-- Flotation thickness. $h_f(x) = (\rho_w / \rho_i)\, b(x)$.
private def flotationThickness (M : MarineIceSheet) (x : ℝ) : ℝ :=
  M.ρw / M.ρi * M.b x

-- Grounding-line flux. $q_g(x) = \kappa^{1/(m+1)} h_f(x)^{(m+n+3)/(m+1)}$ with
-- $\kappa = A (\rho_i g)^{n+1} (1 - \rho_i/\rho_w)^n / (4^n C)$.
private def groundingLineFlux (M : MarineIceSheet) (x : ℝ) : ℝ :=
  (M.A * (M.ρi * M.g) ^ (M.n + 1) * (1 - M.ρi / M.ρw) ^ M.n /
        ((4 : ℝ) ^ M.n * M.C)) ^ (1 / (M.m + 1)) *
    M.flotationThickness x ^ ((M.m + M.n + 3) / (M.m + 1))

-- Cumulative accumulation. $\mathcal{A}(x) = \int_0^x a(s)\,ds$.
private def cumulativeAccumulation (M : MarineIceSheet) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, M.a s

-- Sliding-dominated ice flux. $Q(h, s) = -(\rho_i g h / C)^{1/m}\, h\, |s|^{1/m - 1} s$.
private def slidingFlux (M : MarineIceSheet) (h s : ℝ) : ℝ :=
  -((M.ρi * M.g * h / M.C) ^ (1 / M.m) * h * |s| ^ (1 / M.m - 1) * s)

-- Steady flux of a profile. $q(x) = Q(h(x), h'(x) - b'(x))$.
private def steadyFlux (M : MarineIceSheet) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  M.slidingFlux (h x) (deriv h x - deriv M.b x)

-- Steady state with grounding line at $x_g > 0$: mass balance $q' = a$, divide condition
-- $q(0^+) = 0$, flotation $h(x_g) = h_f(x_g)$, strict grounding $h > h_f$ on $[0, x_g)$, a
-- nondegenerate grounding line $h'(x_g^-) < h_f'(x_g)$ and flux condition $q(x_g^-) = q_g(x_g)$.
private def IsSteadyState (M : MarineIceSheet) (xg : ℝ) (h : ℝ → ℝ) : Prop :=
  0 < xg ∧
  ContinuousOn h (Icc 0 xg) ∧
  (∀ x ∈ Icc 0 xg, 0 < h x) ∧
  DifferentiableOn ℝ h (Ioo 0 xg) ∧
  DifferentiableWithinAt ℝ h (Icc 0 xg) xg ∧
  (∀ x ∈ Ioo 0 xg, HasDerivAt (M.steadyFlux h) (M.a x) x) ∧
  Tendsto (M.steadyFlux h) (𝓝[>] 0) (𝓝 0) ∧
  h xg = M.flotationThickness xg ∧
  (∀ x ∈ Ico 0 xg, M.flotationThickness x < h x) ∧
  derivWithin h (Icc 0 xg) xg < deriv M.flotationThickness xg ∧
  Tendsto (M.steadyFlux h) (𝓝[<] xg) (𝓝 (M.groundingLineFlux xg))

-- Thickness flux coefficient. $Q_h = \partial Q / \partial h$ at $(h(x), h'(x) - b'(x))$.
private def fluxCoeffH (M : MarineIceSheet) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun k => M.slidingFlux k (deriv h x - deriv M.b x)) (h x)

-- Slope flux coefficient. $Q_s = \partial Q / \partial s$ at $(h(x), h'(x) - b'(x))$.
private def fluxCoeffS (M : MarineIceSheet) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun s => M.slidingFlux (h x) s) (deriv h x - deriv M.b x)

-- Linearized flux perturbation. $q_1 = Q_h h_1 + Q_s h_1'$.
private def linearizedFlux (M : MarineIceSheet) (h : ℝ → ℝ) (h₁ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (M.fluxCoeffH h x : ℂ) * h₁ x + (M.fluxCoeffS h x : ℂ) * deriv h₁ x

-- Normal mode of the linearized model: $\sigma h_1 + q_1' = 0$ on $(0, x_g)$, $q_1(0^+) = 0$,
-- $h_1(x_g^-) = (h_f'(x_g) - h'(x_g^-))\, x_1$, $q_1(x_g^-) = (q_g'(x_g) - a(x_g))\, x_1$,
-- nontrivial.
private def IsLinearMode (M : MarineIceSheet) (xg : ℝ) (h : ℝ → ℝ) (σ : ℂ) (h₁ : ℝ → ℂ)
    (x₁ : ℂ) : Prop :=
  DifferentiableOn ℝ h₁ (Ioo 0 xg) ∧
  (∀ x ∈ Ioo 0 xg, HasDerivAt (M.linearizedFlux h h₁) (-(σ * h₁ x)) x) ∧
  Tendsto (M.linearizedFlux h h₁) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto h₁ (𝓝[<] xg)
    (𝓝 (((deriv M.flotationThickness xg - derivWithin h (Icc 0 xg) xg : ℝ) : ℂ) * x₁)) ∧
  Tendsto (M.linearizedFlux h h₁) (𝓝[<] xg)
    (𝓝 (((deriv M.groundingLineFlux xg - M.a xg : ℝ) : ℂ) * x₁)) ∧
  (x₁ ≠ 0 ∨ ∃ x ∈ Ioo 0 xg, h₁ x ≠ 0)

-- Linear stability. Every normal mode has $\operatorname{Re} \sigma < 0$.
private def IsLinearlyStable (M : MarineIceSheet) (xg : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ (σ : ℂ) (h₁ : ℝ → ℂ) (x₁ : ℂ), M.IsLinearMode xg h σ h₁ x₁ → σ.re < 0

-- Linear instability. Some normal mode has $\operatorname{Re} \sigma > 0$.
private def IsLinearlyUnstable (M : MarineIceSheet) (xg : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ (σ : ℂ) (h₁ : ℝ → ℂ) (x₁ : ℂ), M.IsLinearMode xg h σ h₁ x₁ ∧ 0 < σ.re

end MarineIceSheet

/-- **Schoof's marine ice-sheet instability theorem.**
Let $\rho_i, g, A, C, m > 0$, $\rho_w > \rho_i$ and $n \ge 1$; let $b : \mathbb{R} \to \mathbb{R}$
be $C^1$ with $b(x) > 0$ for $x \ge 0$, and let $a : \mathbb{R} \to \mathbb{R}$ be continuous. Put
$h_f = (\rho_w/\rho_i)\,b$, $q_g = \kappa^{1/(m+1)} h_f^{(m+n+3)/(m+1)}$ with
$\kappa = A(\rho_i g)^{n+1}(1 - \rho_i/\rho_w)^n/(4^n C)$, $\mathcal{A}(x) = \int_0^x a(s)\,ds$ and
$Q(h, s) = -(\rho_i g h/C)^{1/m}\,h\,|s|^{1/m - 1} s$. A steady state with grounding line $x_g > 0$
is a function $h$, continuous and positive on $[0, x_g]$, differentiable on $(0, x_g)$ and
differentiable within $[0, x_g]$ at $x_g$, whose flux $q(x) = Q(h(x), h'(x) - b'(x))$ satisfies
$q' = a$ on $(0, x_g)$, $q(x) \to 0$ as $x \to 0^+$, $q(x) \to q_g(x_g)$ as $x \to x_g^-$, and
$h(x_g) = h_f(x_g)$, which is strictly grounded, $h > h_f$ on $[0, x_g)$, and has a nondegenerate
grounding line, $h'(x_g^-) < h_f'(x_g)$, where $h'(x_g^-)$ is the derivative of $h$ within
$[0, x_g]$ at $x_g$. A normal mode of it is a triple $(\sigma, h_1, x_1)$ with
$\sigma, x_1 \in \mathbb{C}$ and $h_1 : \mathbb{R} \to \mathbb{C}$ differentiable on $(0, x_g)$ such
that $q_1 = Q_h h_1 + Q_s h_1'$, with $Q_h = \partial_h Q$ and $Q_s = \partial_s Q$ taken at
$(h(x), h'(x) - b'(x))$, satisfies $q_1' = -\sigma h_1$ on $(0, x_g)$ and $q_1(x) \to 0$ as
$x \to 0^+$; as $x \to x_g^-$, $h_1(x) \to (h_f'(x_g) - h'(x_g^-))\,x_1$ and
$q_1(x) \to (q_g'(x_g) - a(x_g))\,x_1$; and $x_1 \ne 0$ or $h_1 \ne 0$ somewhere on $(0, x_g)$. The
steady state is linearly stable if every normal mode has $\operatorname{Re}\sigma < 0$, and
linearly unstable if some normal mode has $\operatorname{Re}\sigma > 0$. Then:
1. every steady state satisfies $q_g(x_g) = \mathcal{A}(x_g)$;
2. a steady state with $a > 0$ on $(0, x_g)$ is linearly stable if $q_g'(x_g) > a(x_g)$, and
   linearly unstable if $q_g'(x_g) < a(x_g)$;
3. for $x > 0$,
   $q_g'(x) = \frac{m + n + 3}{m + 1}\,\frac{\rho_w}{\rho_i}\,\frac{q_g(x)}{h_f(x)}\,b'(x)$; a
   steady state with $a > 0$ on $(0, x_g)$, $b'(x_g) < 0$ and $a(x_g) \ge 0$ is linearly unstable;
   and a linearly stable steady state with $a > 0$ on $(0, x_g)$ and $a(x_g) \ge 0$ has
   $b'(x_g) \ge 0$.

Sources:
- C. Schoof, Ice sheet grounding line dynamics: Steady states, stability, and hysteresis,
  *Journal of Geophysical Research: Earth Surface* 112 (2007), no. F3, F03S28,
  [DOI:10.1029/2006jf000664](https://doi.org/10.1029/2006jf000664), at the boundary-layer
  analysis that gives the grounding-line flux $q_g$ as a function of the flotation thickness, for
  the model and the flux formula, and the sections on steady grounding-line positions and their
  linear stability, including the instability of steady grounding lines on retrograde beds, for
  items 1-3 (not read; unverified). -/
public theorem_wanted schoof_marine_ice_sheet_instability (M : MarineIceSheet) :
    (∀ (xg : ℝ) (h : ℝ → ℝ), M.IsSteadyState xg h →
      M.groundingLineFlux xg = M.cumulativeAccumulation xg) ∧
    (∀ (xg : ℝ) (h : ℝ → ℝ), M.IsSteadyState xg h → (∀ x ∈ Ioo 0 xg, 0 < M.a x) →
      (M.a xg < deriv M.groundingLineFlux xg → M.IsLinearlyStable xg h) ∧
      (deriv M.groundingLineFlux xg < M.a xg → M.IsLinearlyUnstable xg h)) ∧
    (∀ x : ℝ, 0 < x →
      deriv M.groundingLineFlux x =
        (M.m + M.n + 3) / (M.m + 1) * (M.ρw / M.ρi) *
          (M.groundingLineFlux x / M.flotationThickness x) * deriv M.b x) ∧
    (∀ (xg : ℝ) (h : ℝ → ℝ), M.IsSteadyState xg h → (∀ x ∈ Ioo 0 xg, 0 < M.a x) →
      deriv M.b xg < 0 → 0 ≤ M.a xg → M.IsLinearlyUnstable xg h) ∧
    (∀ (xg : ℝ) (h : ℝ → ℝ), M.IsSteadyState xg h → (∀ x ∈ Ioo 0 xg, 0 < M.a x) →
      M.IsLinearlyStable xg h → 0 ≤ M.a xg → 0 ≤ deriv M.b xg)

/-! ## Vialov–Nye–Halfar shallow-ice profiles -/

-- Shallow-ice constant. $\Gamma = 2 A (\rho g)^n / (n + 2)$.
private def siaConstant (A ρ g n : ℝ) : ℝ :=
  2 * A * (ρ * g) ^ n / (n + 2)

-- One-dimensional shallow-ice flux. $-\Gamma H^{n+2} |H'|^{n-1} H'$ at $x$.
private def siaFlux1D (Γ n : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(Γ * H x ^ (n + 2) * |deriv H x| ^ (n - 1) * deriv H x)

-- Vialov steady profile.
-- $H(x) = (2^n M / \Gamma)^{1/(2n+2)} L^{1/2} (1 - (|x|/L)^{(n+1)/n})^{n/(2n+2)}$.
private def vialovProfile (Γ M L n : ℝ) (x : ℝ) : ℝ :=
  ((2 : ℝ) ^ n * M / Γ) ^ (1 / (2 * n + 2)) * Real.sqrt L *
    (1 - (|x| / L) ^ ((n + 1) / n)) ^ (n / (2 * n + 2))

-- Coordinate partial derivative. $\partial_i f(x) = Df(x)\, e_i$ on $\mathbb{R}^d$.
private def partialDeriv {d : ℕ} (f : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

-- Euclidean norm. $|x| = \sqrt{\sum_i x_i^2}$.
private def euclidNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

-- Euclidean gradient norm. $|\nabla f(x)| = \sqrt{\sum_i (\partial_i f(x))^2}$.
private def gradNorm {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, partialDeriv f i x ^ 2)

-- Shallow-ice flux against a test gradient.
-- $\Gamma H^{n+2} |\nabla H|^{n-1} \nabla H \cdot \nabla \varphi$ at $x$.
private def siaFluxDotGrad (Γ n : ℝ) {d : ℕ} (H φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  Γ * H x ^ (n + 2) * gradNorm H x ^ (n - 1) * ∑ i, partialDeriv H i x * partialDeriv φ i x

-- Weak shallow-ice solution with zero accumulation on $\mathbb{R}^d \times (0, \infty)$, tested
-- against $C^1$ functions with compact support in $\mathbb{R}^d \times (0, \infty)$.
private def IsWeakSIASolution (Γ n : ℝ) {d : ℕ} (H : (Fin d → ℝ) → ℝ → ℝ) : Prop :=
  ∀ φ : (Fin d → ℝ) × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ (univ : Set (Fin d → ℝ)) ×ˢ Ioi (0 : ℝ) →
    Integrable (fun p : (Fin d → ℝ) × ℝ =>
      H p.1 p.2 * deriv (fun s => φ (p.1, s)) p.2 -
        siaFluxDotGrad Γ n (fun y => H y p.2) (fun y => φ (y, p.2)) p.1) ∧
    ∫ p : (Fin d → ℝ) × ℝ,
      (H p.1 p.2 * deriv (fun s => φ (p.1, s)) p.2 -
        siaFluxDotGrad Γ n (fun y => H y p.2) (fun y => φ (y, p.2)) p.1) = 0

-- Halfar spreading exponent. $\beta = 1 / ((2n + 1) d + n + 1)$.
private def halfarBeta (n d : ℝ) : ℝ :=
  1 / ((2 * n + 1) * d + n + 1)

-- Halfar thinning exponent. $\alpha = d \beta$.
private def halfarAlpha (n d : ℝ) : ℝ :=
  d * halfarBeta n d

-- Halfar reference time. $t_0 = (\beta/\Gamma) ((2n+1)/(n+1))^n R_0^{n+1} / H_0^{2n+1}$.
private def halfarT0 (Γ n d H₀ R₀ : ℝ) : ℝ :=
  halfarBeta n d / Γ * ((2 * n + 1) / (n + 1)) ^ n * (R₀ ^ (n + 1) / H₀ ^ (2 * n + 1))

-- Halfar similarity solution.
-- $H(x,t) = H_0 (t_0/t)^\alpha [1 - \xi^{(n+1)/n}]_+^{n/(2n+1)}$, $\xi = (t_0/t)^\beta |x| / R_0$.
private def halfarSolution (Γ n : ℝ) (d : ℕ) (H₀ R₀ : ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  H₀ * (halfarT0 Γ n (d : ℝ) H₀ R₀ / t) ^ halfarAlpha n (d : ℝ) *
    (max 0 (1 - ((halfarT0 Γ n (d : ℝ) H₀ R₀ / t) ^ halfarBeta n (d : ℝ) *
        euclidNorm x / R₀) ^ ((n + 1) / n))) ^ (n / (2 * n + 1))

/-- **Vialov–Nye–Halfar exact shallow-ice sheet profiles.**
The isothermal shallow-ice equation on a flat bed is
$\partial_t H = \nabla \cdot (\Gamma H^{n+2}|\nabla H|^{n-1}\nabla H) + M$ with
$\Gamma = 2A(\rho g)^n/(n + 2)$. Let $A, \rho, g > 0$ and $n \ge 1$. Then:
1. (Vialov) For $M > 0$ and $L > 0$, the function
   $H(x) = (2^n M/\Gamma)^{1/(2n+2)} L^{1/2}(1 - (|x|/L)^{(n+1)/n})^{n/(2n+2)}$ is even, continuous
   on $[-L, L]$, $C^1$ on $(-L, L)$, nonnegative on $[-L, L]$, vanishes at $\pm L$, and satisfies
   $-\Gamma H^{n+2}|H'|^{n-1}H' = Mx$ on $(-L, L)$; every function with these properties equals $H$
   on $[-L, L]$.
2. (Nye) For $\tau_0 > 0$ and $L > 0$, every function $H$ that is continuous and nonnegative on
   $[-L, L]$, vanishes at $\pm L$, and at every $x$ with $0 < |x| < L$ is differentiable with
   $\rho g H |H'| = \tau_0$, equals $\sqrt{2\tau_0(L - |x|)/(\rho g)}$ on $[-L, L]$.
3. (Halfar) For $d \in \{1, 2\}$ and $H_0, R_0 > 0$, let $\beta = 1/((2n + 1)d + n + 1)$,
   $\alpha = d\beta$, $t_0 = (\beta/\Gamma)((2n + 1)/(n + 1))^n R_0^{n+1}/H_0^{2n+1}$, and
   $H(x, t) = H_0 (t_0/t)^\alpha \max(0, 1 - \xi^{(n+1)/n})^{n/(2n+1)}$ with
   $\xi = (t_0/t)^\beta |x|/R_0$ for $x \in \mathbb{R}^d$. Then $H$ is a weak solution with $M = 0$
   on $\mathbb{R}^d \times (0, \infty)$: for every $C^1$ function $\varphi$ with compact support in
   $\mathbb{R}^d \times (0, \infty)$,
   $H\,\partial_t\varphi - \Gamma H^{n+2}|\nabla H|^{n-1}\nabla H \cdot \nabla\varphi$ is integrable
   over $\mathbb{R}^d \times \mathbb{R}$ with integral $0$. Moreover, for every $t > 0$:
   $H(\cdot, t)$ is integrable with $\int H(x, t)\,dx = \int H(x, t_0)\,dx$; $H(x, t) > 0$ if and
   only if $|x| < R_0(t/t_0)^\beta$; and $\Gamma H^{n+2}|\nabla H|^n \to 0$ as $x \to x_0$ for every
   $x_0$ with $|x_0| = R_0(t/t_0)^\beta$. Finally $H(0, t_0) = H_0$, and if $n = 3$ and $d = 2$,
   then $\alpha = 1/9$ and $\beta = 1/18$.

Sources:
- S. S. Vialov, Regularities of glacial shields movement and the theory of plastic viscous flow,
  *International Association of Scientific Hydrology Publication* 47 (Symposium of Chamonix, Physics
  of the Movement of the Ice) (1958), pp. 266-275, at the derivation of the steady profile of an ice
  sheet under uniform accumulation with a power flow law, for item 1 (not read; unverified).
- J. F. Nye, A method of calculating the thicknesses of the ice-sheets, *Nature* 169 (1952), no.
  4300, pp. 529-530, [DOI:10.1038/169529a0](https://doi.org/10.1038/169529a0), at the parabolic
  profile of a perfectly plastic ice sheet with yield stress $\tau_0$ on a flat bed, for item 2 (not
  read; unverified).
- P. Halfar, On the dynamics of the ice sheets, *Journal of Geophysical Research: Oceans* 86 (1981),
  no. C11, pp. 11065-11072, [DOI:10.1029/jc086ic11p11065](https://doi.org/10.1029/jc086ic11p11065),
  at the similarity solution of the plane ($d=1$) shallow-ice equation without accumulation, for
  item 3 with $d=1$ (not read; unverified).
- P. Halfar, On the dynamics of the ice sheets 2, *Journal of Geophysical Research: Oceans* 88
  (1983), no. C10, pp. 6043-6051,
  [DOI:10.1029/jc088ic10p06043](https://doi.org/10.1029/jc088ic10p06043), at the similarity solution
  of the radially symmetric ($d=2$) shallow-ice equation without accumulation, for item 3 with $d=2$
  (not read; unverified).
- E. Bueler, C. S. Lingle, J. A. Kallen-Brown, D. N. Covey and L. N. Bowman, Exact solutions and
  verification of numerical models for isothermal ice sheets, *Journal of Glaciology* 51 (2005), no.
  173, pp. 291-306, [DOI:10.3189/172756505781829449](https://doi.org/10.3189/172756505781829449), at
  the statement of the isothermal shallow-ice equation with $\Gamma=2A(\rho g)^n/(n+2)$ and at test
  B, the Halfar similarity solution with its time $t_0$ and exponents $\alpha=1/9$, $\beta=1/18$ for
  $n=3$, for the preamble and item 3 (not read; unverified).
- R. Greve and H. Blatter, *Dynamics of Ice Sheets and Glaciers*, Springer (2009),
  [DOI:10.1007/978-3-642-03415-2](https://doi.org/10.1007/978-3-642-03415-2), Chapter 5,
  Large-Scale Dynamics of Ice Sheets, pp. 61-109, for the shallow-ice equation in the preamble
  (not read; unverified). -/
public theorem_wanted vialov_nye_halfar_shallow_ice_sheet
    (A ρ g n : ℝ) (hA : 0 < A) (hρ : 0 < ρ) (hg : 0 < g) (hn : 1 ≤ n) :
    let Γ := siaConstant A ρ g n
    (∀ M L : ℝ, 0 < M → 0 < L →
      let H := vialovProfile Γ M L n
      ((∀ x : ℝ, H (-x) = H x) ∧
        ContinuousOn H (Icc (-L) L) ∧
        ContDiffOn ℝ 1 H (Ioo (-L) L) ∧
        (∀ x ∈ Icc (-L) L, 0 ≤ H x) ∧
        H L = 0 ∧ H (-L) = 0 ∧
        (∀ x ∈ Ioo (-L) L, siaFlux1D Γ n H x = M * x)) ∧
      ∀ G : ℝ → ℝ,
        (∀ x : ℝ, G (-x) = G x) →
        ContinuousOn G (Icc (-L) L) →
        ContDiffOn ℝ 1 G (Ioo (-L) L) →
        (∀ x ∈ Icc (-L) L, 0 ≤ G x) →
        G L = 0 → G (-L) = 0 →
        (∀ x ∈ Ioo (-L) L, siaFlux1D Γ n G x = M * x) →
        ∀ x ∈ Icc (-L) L, G x = H x) ∧
    (∀ τ₀ L : ℝ, 0 < τ₀ → 0 < L → ∀ H : ℝ → ℝ,
      ContinuousOn H (Icc (-L) L) →
      (∀ x ∈ Icc (-L) L, 0 ≤ H x) →
      H L = 0 → H (-L) = 0 →
      (∀ x : ℝ, 0 < |x| → |x| < L →
        DifferentiableAt ℝ H x ∧ ρ * g * H x * |deriv H x| = τ₀) →
      ∀ x ∈ Icc (-L) L, H x = Real.sqrt (2 * τ₀ * (L - |x|) / (ρ * g))) ∧
    (∀ (d : ℕ) (H₀ R₀ : ℝ), (d = 1 ∨ d = 2) → 0 < H₀ → 0 < R₀ →
      let t₀ := halfarT0 Γ n (d : ℝ) H₀ R₀
      let β := halfarBeta n (d : ℝ)
      let H := halfarSolution Γ n d H₀ R₀
      IsWeakSIASolution Γ n H ∧
      (∀ t : ℝ, 0 < t → Integrable (fun x => H x t) ∧ ∫ x, H x t = ∫ x, H x t₀) ∧
      (∀ t : ℝ, 0 < t → ∀ x : Fin d → ℝ, (0 < H x t ↔ euclidNorm x < R₀ * (t / t₀) ^ β)) ∧
      (∀ t : ℝ, 0 < t → ∀ x₀ : Fin d → ℝ, euclidNorm x₀ = R₀ * (t / t₀) ^ β →
        Tendsto (fun x => Γ * H x t ^ (n + 2) * gradNorm (fun y => H y t) x ^ n)
          (𝓝 x₀) (𝓝 0)) ∧
      H 0 t₀ = H₀ ∧
      (n = 3 → d = 2 → halfarAlpha n (d : ℝ) = 1 / 9 ∧ β = 1 / 18))

/-! ## Iken's bound on basal drag with cavitation -/

-- Overburden ice pressure. $p_i = \frac{1}{\ell} \int_0^\ell P(x)\,dx$.
private def overburdenPressure (ℓ : ℝ) (P : ℝ → ℝ) : ℝ :=
  (1 / ℓ) * ∫ x in (0 : ℝ)..ℓ, P x

-- Mean basal drag. $\tau_b = \frac{1}{\ell} \int_0^\ell P(x)\, s'(x)\,dx$.
private def meanBasalDrag (ℓ : ℝ) (P s : ℝ → ℝ) : ℝ :=
  (1 / ℓ) * ∫ x in (0 : ℝ)..ℓ, P x * deriv s x

/-- **Iken's bound on basal drag with cavitation.**
Let $\ell > 0$ and $p_w \in \mathbb{R}$, and let $b, s, P : \mathbb{R} \to \mathbb{R}$ be the bed,
the lower ice surface and the normal pressure, with $b$ and $s$ Lipschitz and $\ell$-periodic,
$b \le s$, $P \ge 0$ and integrable on $[0, \ell]$, $P = p_w$ wherever $b < s$, and $P \ge p_w$
wherever $s = b$. Let $\tan\beta_{\max}$ be the essential supremum of $b'$ over $\mathbb{R}$, and
assume $\tan\beta_{\max} > 0$. Put $p_i = \frac{1}{\ell}\int_0^\ell P$ and $N = p_i - p_w$, and
assume $N \ge 0$. Then the mean basal drag $\tau_b = \frac{1}{\ell}\int_0^\ell P\,s'$ satisfies
$\tau_b \le N\tan\beta_{\max}$.

Sources:
- A. Iken, The effect of the subglacial water pressure on the sliding velocity of a glacier in an
  idealized numerical model, *Journal of Glaciology* 27 (1981), no. 97, pp. 407-421,
  [DOI:10.3189/s0022143000011448](https://doi.org/10.3189/s0022143000011448), at the derivation of
  the upper bound on the basal shear stress of a glacier sliding over a bed with water-filled
  cavities, the effective pressure times the tangent of the steepest stoss-side bed slope, for the
  bound $\tau_b\leq N\tan\beta_{\max}$ (not read; unverified).
- C. Schoof, The effect of cavitation on glacier sliding, *Proceedings of the Royal Society A*
  461 (2005), no. 2055, pp. 609-627,
  [DOI:10.1098/rspa.2004.1350](https://doi.org/10.1098/rspa.2004.1350), at the formulation of
  steady frictionless sliding with cavitation over a periodic bed and the section proving that
  the steady drag obeys Iken's bound at every sliding speed, for the setup, the bound and the
  last sentence (not read; unverified). -/
public theorem_wanted iken_bound_subglacial_basal_cavitation
    (ℓ pw tanβmax : ℝ) (b s P : ℝ → ℝ)
    (hℓ : 0 < ℓ)
    (hb : ∃ K, LipschitzWith K b) (hs : ∃ K, LipschitzWith K s)
    (hbper : Function.Periodic b ℓ) (hsper : Function.Periodic s ℓ)
    (hsb : ∀ x : ℝ, b x ≤ s x)
    (htan : tanβmax = essSup (deriv b) volume) (htan_pos : 0 < tanβmax)
    (hPint : IntervalIntegrable P volume 0 ℓ)
    (hPnonneg : ∀ x : ℝ, 0 ≤ P x)
    (hcavity : ∀ x : ℝ, b x < s x → P x = pw)
    (hcontact : ∀ x : ℝ, s x = b x → pw ≤ P x)
    (hN : 0 ≤ overburdenPressure ℓ P - pw) :
    meanBasalDrag ℓ P s ≤ (overburdenPressure ℓ P - pw) * tanβmax

/-! ## Röthlisberger subglacial channel equilibrium -/

-- Channel area rate. $dS/dt = Q \Psi / (\rho_i L) - 2 A (N/n)^n S$.
private def channelAreaRate (ρi Lf A n Q Ψ N S : ℝ) : ℝ :=
  Q * Ψ / (ρi * Lf) - 2 * A * (N / n) ^ n * S

-- Equilibrium channel area. $S_* = (Q / (k \Psi^{1/2}))^{1/\alpha}$.
private def channelEqArea (k α Q Ψ : ℝ) : ℝ :=
  (Q / (k * Real.sqrt Ψ)) ^ (1 / α)

-- Equilibrium effective pressure.
-- $N_* = c_N\, Q^{(\alpha-1)/(n\alpha)} \Psi^{(2\alpha+1)/(2n\alpha)}$ with
-- $c_N = (n^n k^{1/\alpha} / (2 A \rho_i L))^{1/n}$.
private def channelEqPressure (ρi Lf A n k α Q Ψ : ℝ) : ℝ :=
  (n ^ n * k ^ (1 / α) / (2 * A * ρi * Lf)) ^ (1 / n) * Q ^ ((α - 1) / (n * α)) *
    Ψ ^ ((2 * α + 1) / (2 * n * α))

/-- **Röthlisberger subglacial channel equilibrium.**
Let $\rho_i, L, A, k > 0$, $n \ge 1$ and $\alpha > 1$. The channel area $S$ evolves by
$dS/dt = R(Q, \Psi, N, S)$, where $R(Q, \Psi, N, S) = Q\Psi/(\rho_i L) - 2A(N/n)^n S$, for discharge
$Q$, hydraulic gradient $\Psi$ and effective pressure $N$. For $Q, \Psi > 0$ put
$S_* = (Q/(k\Psi^{1/2}))^{1/\alpha}$ and
$N_* = c_N Q^{(\alpha-1)/(n\alpha)} \Psi^{(2\alpha+1)/(2n\alpha)}$ with
$c_N = (n^n k^{1/\alpha}/(2A\rho_i L))^{1/n}$.
Then for all $Q, \Psi > 0$:
1. for all real $S$ and $N$, the conditions $S > 0$, $N \ge 0$, $R(Q, \Psi, N, S) = 0$ and
   $Q = kS^\alpha\Psi^{1/2}$ hold if and only if $S = S_*$ and $N = N_*$;
2. the derivative of $N_*$ with respect to $Q$ is positive;
3. $S \mapsto R(Q, \Psi, N_*, S)$ is strictly decreasing, and every function
   $S : \mathbb{R} \to \mathbb{R}$ with $S'(t) = R(Q, \Psi, N_*, S(t))$ for every $t$ tends to $S_*$
   as $t \to \infty$;
4. the function $G(S) = k\Psi^{3/2}S^\alpha/(\rho_i L) - 2A(N_*/n)^n S$ satisfies $G(S_*) = 0$ and
   $G'(S_*) = (\alpha - 1)\,2A(N_*/n)^n > 0$.

Sources:
- H. Röthlisberger, Water pressure in intra- and subglacial channels, *Journal of Glaciology* 11
  (1972), no. 62, pp. 177-203,
  [DOI:10.3189/s0022143000022188](https://doi.org/10.3189/s0022143000022188), at the derivation of
  the steady channel balance between wall melting by dissipated heat and creep closure, with Manning
  friction, and of the resulting relation between water pressure and discharge, for the evolution
  law, the steady state and the monotonicity of $N_*$ (not read; unverified).
- J. F. Nye, The flow law of ice from measurements in glacier tunnels, laboratory experiments and
  the Jungfraufirn borehole experiment, *Proceedings of the Royal Society A* 219 (1953), no.
  1139, pp. 477-489, [DOI:10.1098/rspa.1953.0161](https://doi.org/10.1098/rspa.1953.0161), at the
  analysis of the closure of a cylindrical tunnel in ice obeying a power flow law, for the
  creep-closure term $2A(N/n)^nS$ (not read; unverified). -/
public theorem_wanted rothlisberger_subglacial_channel_equilibrium
    (ρi Lf A n k α : ℝ) (hρi : 0 < ρi) (hLf : 0 < Lf) (hA : 0 < A) (hn : 1 ≤ n)
    (hk : 0 < k) (hα : 1 < α) :
    (∀ Q Ψ : ℝ, 0 < Q → 0 < Ψ → ∀ S N : ℝ,
      (0 < S ∧ 0 ≤ N ∧ channelAreaRate ρi Lf A n Q Ψ N S = 0 ∧
          Q = k * S ^ α * Real.sqrt Ψ) ↔
        (S = channelEqArea k α Q Ψ ∧ N = channelEqPressure ρi Lf A n k α Q Ψ)) ∧
    (∀ Q Ψ : ℝ, 0 < Q → 0 < Ψ →
      0 < deriv (fun q => channelEqPressure ρi Lf A n k α q Ψ) Q) ∧
    (∀ Q Ψ : ℝ, 0 < Q → 0 < Ψ →
      let N := channelEqPressure ρi Lf A n k α Q Ψ
      StrictAnti (fun S => channelAreaRate ρi Lf A n Q Ψ N S) ∧
      ∀ S : ℝ → ℝ, (∀ t : ℝ, HasDerivAt S (channelAreaRate ρi Lf A n Q Ψ N (S t)) t) →
        Tendsto S atTop (𝓝 (channelEqArea k α Q Ψ))) ∧
    (∀ Q Ψ : ℝ, 0 < Q → 0 < Ψ →
      let N := channelEqPressure ρi Lf A n k α Q Ψ
      let G := fun S : ℝ => k * Ψ ^ (3 / 2 : ℝ) / (ρi * Lf) * S ^ α - 2 * A * (N / n) ^ n * S
      G (channelEqArea k α Q Ψ) = 0 ∧
      HasDerivAt G ((α - 1) * (2 * A * (N / n) ^ n)) (channelEqArea k α Q Ψ) ∧
      0 < (α - 1) * (2 * A * (N / n) ^ n))

end

end WantedExt.EarthScience.CryosphereMathematicalGlaciologyWanted
