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
   the leading-order boundary-layer model satisfy the flux balance `q_g(x_g) = 𝒜(x_g)`, their
   linear stability is decided by the sign of `q_g'(x_g) - a(x_g)`, and a steady grounding line
   on a retrograde bed with nonnegative accumulation is unstable.
2. **Vialov–Nye–Halfar shallow-ice profiles** (Nye 1952; Vialov 1958; Halfar 1981; Bueler et
   al. 2005): the explicit Vialov steady profile, the Nye perfectly plastic profile, and the
   Halfar self-similar spreading solution of the isothermal shallow-ice equation.
3. **Iken's bound** (Iken 1981; Schoof 2005): with water-filled cavities, the mean basal drag of
   steady frictionless sliding over a periodic bed is at most `N tan β_max`.
4. **Röthlisberger's channel equilibrium** (Röthlisberger 1972): a melting and creep-closing
   subglacial channel has a unique steady state, whose effective pressure increases with
   discharge; it is stable at fixed discharge and unstable when discharge follows the channel.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set Topology MeasureTheory

namespace WantedExt.EarthScience.CryosphereMathematicalGlaciologyWanted

noncomputable section

/-! ## Schoof's marine ice-sheet instability theorem -/

/-- **Marine ice-sheet parameters.** Parameters of Schoof's leading-order flowline marine
ice-sheet model on $0 < x < x_g(t)$: ice density $\rho_i > 0$, sea-water density
$\rho_w > \rho_i$, gravity $g > 0$, Glen rate factor $A > 0$, flow exponent $n \ge 1$, sliding
coefficient $C > 0$, sliding exponent $m > 0$, a $C^1$ bed depth $b(x) > 0$ below sea level for
$x \ge 0$, and a continuous accumulation rate $a(x)$. -/
structure MarineIceSheet where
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

/-- **Flotation thickness.** The thickness $h_f(x) = (\rho_w / \rho_i)\, b(x)$ at which grounded
ice over bed depth $b(x)$ begins to float. -/
def flotationThickness (M : MarineIceSheet) (x : ℝ) : ℝ :=
  M.ρw / M.ρi * M.b x

/-- **Grounding-line flux.** The boundary-layer grounding-line flux
$q_g(x) = \kappa^{1/(m+1)} h_f(x)^{(m+n+3)/(m+1)}$, where
$\kappa = A (\rho_i g)^{n+1} (1 - \rho_i/\rho_w)^n / (4^n C)$. -/
def groundingLineFlux (M : MarineIceSheet) (x : ℝ) : ℝ :=
  (M.A * (M.ρi * M.g) ^ (M.n + 1) * (1 - M.ρi / M.ρw) ^ M.n /
        ((4 : ℝ) ^ M.n * M.C)) ^ (1 / (M.m + 1)) *
    M.flotationThickness x ^ ((M.m + M.n + 3) / (M.m + 1))

/-- **Cumulative accumulation.** The integrated accumulation
$\mathcal{A}(x) = \int_0^x a(s)\,ds$. -/
def cumulativeAccumulation (M : MarineIceSheet) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, M.a s

/-- **Sliding-dominated ice flux.** The flux
$Q(h, s) = -(\rho_i g h / C)^{1/m}\, h\, |s|^{1/m - 1} s$, as a function of the thickness $h$ and
the surface slope $s = \partial_x (h - b)$. -/
def slidingFlux (M : MarineIceSheet) (h s : ℝ) : ℝ :=
  -((M.ρi * M.g * h / M.C) ^ (1 / M.m) * h * |s| ^ (1 / M.m - 1) * s)

/-- **Steady flux of a profile.** The flux $q(x) = Q(h(x), h'(x) - b'(x))$ of a thickness profile
$h$. -/
def steadyFlux (M : MarineIceSheet) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  M.slidingFlux (h x) (deriv h x - deriv M.b x)

/-- **Steady state with grounding line.** A steady state of the leading-order model with
grounding line at $x_g > 0$: a thickness $h$, continuous and positive on $[0, x_g]$,
differentiable on $(0, x_g)$ and left-differentiable at $x_g$, whose flux
$q = Q(h, \partial_x(h - b))$ satisfies the steady mass balance $\partial_x q = a$ on $(0, x_g)$,
the no-flux divide condition $q(0^+) = 0$, flotation $h(x_g) = h_f(x_g)$ and the boundary-layer
flux condition $q(x_g^-) = q_g(x_g)$. -/
def IsSteadyState (M : MarineIceSheet) (xg : ℝ) (h : ℝ → ℝ) : Prop :=
  0 < xg ∧
  ContinuousOn h (Icc 0 xg) ∧
  (∀ x ∈ Icc 0 xg, 0 < h x) ∧
  DifferentiableOn ℝ h (Ioo 0 xg) ∧
  DifferentiableWithinAt ℝ h (Icc 0 xg) xg ∧
  (∀ x ∈ Ioo 0 xg, HasDerivAt (M.steadyFlux h) (M.a x) x) ∧
  Tendsto (M.steadyFlux h) (𝓝[>] 0) (𝓝 0) ∧
  h xg = M.flotationThickness xg ∧
  Tendsto (M.steadyFlux h) (𝓝[<] xg) (𝓝 (M.groundingLineFlux xg))

/-- **Thickness flux coefficient.** The linearized flux coefficient
$Q_h(x) = \partial Q / \partial h$ evaluated at the steady state $(h(x), h'(x) - b'(x))$. -/
def fluxCoeffH (M : MarineIceSheet) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun k => M.slidingFlux k (deriv h x - deriv M.b x)) (h x)

/-- **Slope flux coefficient.** The linearized flux coefficient
$Q_s(x) = \partial Q / \partial s$ evaluated at the steady state $(h(x), h'(x) - b'(x))$. -/
def fluxCoeffS (M : MarineIceSheet) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun s => M.slidingFlux (h x) s) (deriv h x - deriv M.b x)

/-- **Linearized flux perturbation.** The flux perturbation $q_1 = Q_h h_1 + Q_s h_1'$ of a
complex thickness perturbation $h_1$ about the steady profile $h$ (the bed $b$ is not perturbed). -/
def linearizedFlux (M : MarineIceSheet) (h : ℝ → ℝ) (h₁ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (M.fluxCoeffH h x : ℂ) * h₁ x + (M.fluxCoeffS h x : ℂ) * deriv h₁ x

/-- **Normal mode of the linearized model.** A normal mode
$h = h^\star + \varepsilon e^{\sigma t} h_1$, $x_g = x_g^\star + \varepsilon e^{\sigma t} x_1$ of
the model linearized about the steady state $h^\star = h$ with grounding line $x_g$: on
$(0, x_g)$ the perturbation obeys $\sigma h_1 + \partial_x q_1 = 0$ with
$q_1 = Q_h h_1 + Q_s h_1'$; the divide condition is $q_1(0^+) = 0$; the linearized flotation and
flux conditions are $h_1(x_g^-) = (h_f'(x_g) - (h^\star)'(x_g))\, x_1$ and
$q_1(x_g^-) = (q_g'(x_g) - a(x_g))\, x_1$ (using $\partial_x q^\star = a$); and $(h_1, x_1)$ is
nontrivial. -/
def IsLinearMode (M : MarineIceSheet) (xg : ℝ) (h : ℝ → ℝ) (σ : ℂ) (h₁ : ℝ → ℂ) (x₁ : ℂ) :
    Prop :=
  DifferentiableOn ℝ h₁ (Ioo 0 xg) ∧
  (∀ x ∈ Ioo 0 xg, HasDerivAt (M.linearizedFlux h h₁) (-(σ * h₁ x)) x) ∧
  Tendsto (M.linearizedFlux h h₁) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto h₁ (𝓝[<] xg)
    (𝓝 (((deriv M.flotationThickness xg - derivWithin h (Icc 0 xg) xg : ℝ) : ℂ) * x₁)) ∧
  Tendsto (M.linearizedFlux h h₁) (𝓝[<] xg)
    (𝓝 (((deriv M.groundingLineFlux xg - M.a xg : ℝ) : ℂ) * x₁)) ∧
  (x₁ ≠ 0 ∨ ∃ x ∈ Ioo 0 xg, h₁ x ≠ 0)

/-- **Linear stability.** A steady state is linearly stable when every normal mode has growth
rate with $\operatorname{Re} \sigma < 0$. -/
def IsLinearlyStable (M : MarineIceSheet) (xg : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ (σ : ℂ) (h₁ : ℝ → ℂ) (x₁ : ℂ), M.IsLinearMode xg h σ h₁ x₁ → σ.re < 0

/-- **Linear instability.** A steady state is linearly unstable when some normal mode has growth
rate with $\operatorname{Re} \sigma > 0$. -/
def IsLinearlyUnstable (M : MarineIceSheet) (xg : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ (σ : ℂ) (h₁ : ℝ → ℂ) (x₁ : ℂ), M.IsLinearMode xg h σ h₁ x₁ ∧ 0 < σ.re

end MarineIceSheet

/-- **Schoof's marine ice-sheet instability theorem.**
For the leading-order flowline marine ice-sheet model with sliding-dominated flux
$q = -(\rho_i g h / C)^{1/m} h\, |\partial_x(h - b)|^{1/m - 1} \partial_x(h - b)$, mass balance
$\partial_t h + \partial_x q = a$, divide condition $q(0, t) = 0$ and grounding-line conditions
$h(x_g) = h_f(x_g)$, $q(x_g) = q_g(x_g)$:
1. a steady state with grounding line at $x_g > 0$ exists only if $q_g(x_g) = \mathcal{A}(x_g)$,
   where $\mathcal{A}(x) = \int_0^x a$;
2. a steady state is linearly stable if $q_g'(x_g) > a(x_g)$ and linearly unstable if
   $q_g'(x_g) < a(x_g)$;
3. for $x > 0$,
   $q_g'(x) = \frac{m + n + 3}{m + 1} \frac{\rho_w}{\rho_i} \frac{q_g(x)}{h_f(x)} b'(x)$, so a
   steady grounding line with $b'(x_g) < 0$ (a retrograde bed deepening inland) and $a(x_g) \ge 0$
   is unstable; hence with nonnegative accumulation a stable steady grounding line has
   $b'(x_g) \ge 0$.

Sources: C. Schoof, *Ice sheet grounding line dynamics: Steady states, stability, and
hysteresis*, Journal of Geophysical Research 112, F03S28 (2007); K. M. Cuffey and
W. S. B. Paterson, *The Physics of Glaciers*, 4th ed., Academic Press (2010); R. Greve and
H. Blatter, *Dynamics of Ice Sheets and Glaciers*, Springer (2009). -/
public theorem_wanted schoof_marine_ice_sheet_instability (M : MarineIceSheet) :
    (∀ (xg : ℝ) (h : ℝ → ℝ), M.IsSteadyState xg h →
      M.groundingLineFlux xg = M.cumulativeAccumulation xg) ∧
    (∀ (xg : ℝ) (h : ℝ → ℝ), M.IsSteadyState xg h →
      (M.a xg < deriv M.groundingLineFlux xg → M.IsLinearlyStable xg h) ∧
      (deriv M.groundingLineFlux xg < M.a xg → M.IsLinearlyUnstable xg h)) ∧
    (∀ x : ℝ, 0 < x →
      deriv M.groundingLineFlux x =
        (M.m + M.n + 3) / (M.m + 1) * (M.ρw / M.ρi) *
          (M.groundingLineFlux x / M.flotationThickness x) * deriv M.b x) ∧
    (∀ (xg : ℝ) (h : ℝ → ℝ), M.IsSteadyState xg h → deriv M.b xg < 0 → 0 ≤ M.a xg →
      M.IsLinearlyUnstable xg h) ∧
    (∀ (xg : ℝ) (h : ℝ → ℝ), M.IsSteadyState xg h → M.IsLinearlyStable xg h →
      0 ≤ M.a xg → 0 ≤ deriv M.b xg)

/-! ## Vialov–Nye–Halfar shallow-ice profiles -/

/-- **Shallow-ice constant.** The rate constant $\Gamma = 2 A (\rho g)^n / (n + 2)$. -/
def siaConstant (A ρ g n : ℝ) : ℝ :=
  2 * A * (ρ * g) ^ n / (n + 2)

/-- **One-dimensional shallow-ice flux.** The flux $-\Gamma H^{n+2} |H'|^{n-1} H'$ of a profile
$H$ at $x$. -/
def siaFlux1D (Γ n : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(Γ * H x ^ (n + 2) * |deriv H x| ^ (n - 1) * deriv H x)

/-- **Vialov steady profile.** The profile
$H(x) = (2^n M / \Gamma)^{1/(2n+2)} L^{1/2} (1 - (|x|/L)^{(n+1)/n})^{n/(2n+2)}$ on $|x| \le L$. -/
def vialovProfile (Γ M L n : ℝ) (x : ℝ) : ℝ :=
  ((2 : ℝ) ^ n * M / Γ) ^ (1 / (2 * n + 2)) * Real.sqrt L *
    (1 - (|x| / L) ^ ((n + 1) / n)) ^ (n / (2 * n + 2))

/-- **Coordinate partial derivative.** The partial derivative $\partial_i f(x) = Df(x)\, e_i$ of
$f : \mathbb{R}^d \to \mathbb{R}$ in the $i$-th coordinate direction. -/
def partialDeriv {d : ℕ} (f : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

/-- **Euclidean norm.** The norm $|x| = \sqrt{\sum_i x_i^2}$ on $\mathbb{R}^d$. -/
def euclidNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

/-- **Euclidean gradient norm.** The norm $|\nabla f(x)| = \sqrt{\sum_i (\partial_i f(x))^2}$. -/
def gradNorm {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, partialDeriv f i x ^ 2)

/-- **Shallow-ice flux against a test gradient.** The shallow-ice flux paired with a
test-function gradient, $\Gamma H^{n+2} |\nabla H|^{n-1} \nabla H \cdot \nabla \varphi$ at $x$. -/
def siaFluxDotGrad (Γ n : ℝ) {d : ℕ} (H φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  Γ * H x ^ (n + 2) * gradNorm H x ^ (n - 1) * ∑ i, partialDeriv H i x * partialDeriv φ i x

/-- **Weak shallow-ice solution.** A weak solution of the shallow-ice equation
$\partial_t H = \nabla \cdot (\Gamma H^{n+2} |\nabla H|^{n-1} \nabla H)$ (zero accumulation) on
$\mathbb{R}^d \times (0, \infty)$: for every $C^1$ test function $\varphi$ with compact support
in $\mathbb{R}^d \times (0, \infty)$, the integrand
$H \partial_t \varphi - \Gamma H^{n+2} |\nabla H|^{n-1} \nabla H \cdot \nabla \varphi$ is
integrable with integral $0$. -/
def IsWeakSIASolution (Γ n : ℝ) {d : ℕ} (H : (Fin d → ℝ) → ℝ → ℝ) : Prop :=
  ∀ φ : (Fin d → ℝ) × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ (univ : Set (Fin d → ℝ)) ×ˢ Ioi (0 : ℝ) →
    Integrable (fun p : (Fin d → ℝ) × ℝ =>
      H p.1 p.2 * deriv (fun s => φ (p.1, s)) p.2 -
        siaFluxDotGrad Γ n (fun y => H y p.2) (fun y => φ (y, p.2)) p.1) ∧
    ∫ p : (Fin d → ℝ) × ℝ,
      (H p.1 p.2 * deriv (fun s => φ (p.1, s)) p.2 -
        siaFluxDotGrad Γ n (fun y => H y p.2) (fun y => φ (y, p.2)) p.1) = 0

/-- **Halfar spreading exponent.** The exponent $\beta = 1 / ((2n + 1) d + n + 1)$. -/
def halfarBeta (n d : ℝ) : ℝ :=
  1 / ((2 * n + 1) * d + n + 1)

/-- **Halfar thinning exponent.** The exponent $\alpha = d \beta$. -/
def halfarAlpha (n d : ℝ) : ℝ :=
  d * halfarBeta n d

/-- **Halfar reference time.** The time
$t_0 = (\beta/\Gamma) ((2n+1)/(n+1))^n R_0^{n+1} / H_0^{2n+1}$. -/
def halfarT0 (Γ n d H₀ R₀ : ℝ) : ℝ :=
  halfarBeta n d / Γ * ((2 * n + 1) / (n + 1)) ^ n * (R₀ ^ (n + 1) / H₀ ^ (2 * n + 1))

/-- **Halfar similarity solution.** The function
$H(x,t) = H_0 (t_0/t)^\alpha [1 - \xi^{(n+1)/n}]_+^{n/(2n+1)}$ on $\mathbb{R}^d$, where
$\xi = (t_0/t)^\beta |x| / R_0$. -/
def halfarSolution (Γ n : ℝ) (d : ℕ) (H₀ R₀ : ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  H₀ * (halfarT0 Γ n (d : ℝ) H₀ R₀ / t) ^ halfarAlpha n (d : ℝ) *
    (max 0 (1 - ((halfarT0 Γ n (d : ℝ) H₀ R₀ / t) ^ halfarBeta n (d : ℝ) *
        euclidNorm x / R₀) ^ ((n + 1) / n))) ^ (n / (2 * n + 1))

/-- **Vialov–Nye–Halfar exact shallow-ice sheet profiles.**
For the isothermal shallow-ice equation
$\partial_t H = \nabla \cdot (\Gamma H^{n+2} |\nabla H|^{n-1} \nabla H) + M$ on a flat bed, with
$\Gamma = 2A(\rho g)^n/(n+2)$, $A > 0$, $\rho, g > 0$ and $n \ge 1$, and nonnegative thickness $H$:
1. (Vialov) for $d = 1$, constant $M > 0$ and $L > 0$, the Vialov profile is even, continuous on
   $[-L, L]$, $C^1$ on $(-L, L)$, nonnegative, vanishes at $\pm L$, has steady flux
   $-\Gamma H^{n+2} |H'|^{n-1} H' = M x$ on $(-L, L)$, and is the unique such function;
2. (Nye) a nonnegative profile, continuous on $[-L, L]$, vanishing at $\pm L$, differentiable with
   $\rho g H |H'| = \tau_0$ on $0 < |x| < L$ equals $\sqrt{2 \tau_0 (L - |x|)/(\rho g)}$;
3. (Halfar) for $M = 0$, $d \in \{1, 2\}$ and $H_0, R_0 > 0$, the Halfar function is a weak solution
   on $\mathbb{R}^d \times (0, \infty)$, conserves volume $\int H\,dx$, has support the ball of
   radius $R(t) = R_0 (t/t_0)^\beta$, has flux $\Gamma H^{n+2} |\nabla H|^n \to 0$ at the margin,
   satisfies $H(0, t_0) = H_0$, and for $d = 2$, $n = 3$ has $\alpha = 1/9$, $\beta = 1/18$.

Sources: J. F. Nye, *A method of calculating the thicknesses of the ice-sheets*, Nature 169
(1952); S. S. Vialov, *Regularities of glacial shields movement and the theory of plastic
viscous flow*, IASH Publication 47 (1958); P. Halfar, *On the dynamics of the ice sheets*,
Journal of Geophysical Research 86 (1981); E. Bueler, C. S. Lingle, J. A. Kallen-Brown,
D. N. Covey and L. N. Bowman, *Exact solutions and verification of numerical models for
isothermal ice sheets*, Journal of Glaciology 51 (2005); R. Greve and H. Blatter, *Dynamics of
Ice Sheets and Glaciers*, Springer (2009). -/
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

/-- **Overburden ice pressure.** The overburden pressure from vertical force balance over one bed
period: $p_i = \frac{1}{\ell} \int_0^\ell P(x)\,dx$. -/
def overburdenPressure (ℓ : ℝ) (P : ℝ → ℝ) : ℝ :=
  (1 / ℓ) * ∫ x in (0 : ℝ)..ℓ, P x

/-- **Mean basal drag.** The mean basal drag over one bed period,
$\tau_b = \frac{1}{\ell} \int_0^\ell P(x)\, s'(x)\,dx$, where $s$ is the lower ice surface and
$P$ the normal pressure exerted by bed or cavity water. -/
def meanBasalDrag (ℓ : ℝ) (P s : ℝ → ℝ) : ℝ :=
  (1 / ℓ) * ∫ x in (0 : ℝ)..ℓ, P x * deriv s x

/-- **Iken's bound on basal drag with cavitation.**
Let the rigid bed $z = b(x)$ and the lower ice surface $z = s(x) \ge b(x)$ be Lipschitz and
$\ell$-periodic, with $\tan \beta_{\max} = \operatorname{ess\,sup} b' > 0$. Suppose contact is
frictionless, the normal pressure $P \ge 0$ equals the cavity water pressure $p_w$ wherever $s > b$,
and $P \ge p_w$ on the contact set $s = b$. With overburden $p_i = \frac{1}{\ell} \int_0^\ell P$ and
effective pressure $N = p_i - p_w \ge 0$, the mean basal drag
$\tau_b = \frac{1}{\ell} \int_0^\ell P s'$ satisfies $\tau_b \le N \tan \beta_{\max}$; in particular
no steady cavitating sliding state has $\tau_b > N \tan \beta_{\max}$.

Sources: A. Iken, *The effect of the subglacial water pressure on the sliding velocity of a
glacier in an idealized numerical model*, Journal of Glaciology 27 (1981); C. Schoof, *The
effect of cavitation on glacier sliding*, Proceedings of the Royal Society A 461 (2005);
K. M. Cuffey and W. S. B. Paterson, *The Physics of Glaciers*, 4th ed., Academic Press
(2010). -/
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

/-- **Channel area rate.** The rate $dS/dt = Q \Psi / (\rho_i L) - 2 A (N/n)^n S$: wall melting
by viscous dissipation minus Glen-law creep closure of a cylindrical cavity. -/
def channelAreaRate (ρi Lf A n Q Ψ N S : ℝ) : ℝ :=
  Q * Ψ / (ρi * Lf) - 2 * A * (N / n) ^ n * S

/-- **Equilibrium channel area.** The area $S^\star = (Q / (k \Psi^{1/2}))^{1/\alpha}$. -/
def channelEqArea (k α Q Ψ : ℝ) : ℝ :=
  (Q / (k * Real.sqrt Ψ)) ^ (1 / α)

/-- **Equilibrium effective pressure.** The pressure
$N^\star = c_N\, Q^{(\alpha-1)/(n\alpha)} \Psi^{(2\alpha+1)/(2n\alpha)}$, where
$c_N = (n^n k^{1/\alpha} / (2 A \rho_i L))^{1/n}$. -/
def channelEqPressure (ρi Lf A n k α Q Ψ : ℝ) : ℝ :=
  (n ^ n * k ^ (1 / α) / (2 * A * ρi * Lf)) ^ (1 / n) * Q ^ ((α - 1) / (n * α)) *
    Ψ ^ ((2 * α + 1) / (2 * n * α))

/-- **Röthlisberger subglacial channel equilibrium.**
For a channel of area $S > 0$ carrying discharge $Q > 0$ under hydraulic gradient $\Psi > 0$, with
$dS/dt = Q \Psi/(\rho_i L) - 2A (N/n)^n S$ and turbulent resistance law $Q = k S^\alpha \Psi^{1/2}$
($k > 0$, $\alpha > 1$), and ice density $\rho_i > 0$, latent heat $L > 0$, $A > 0$, $n \ge 1$:
1. the steady states $(S, N)$ with $S > 0$, $N \ge 0$ are exactly $(S^\star, N^\star)$;
2. $\partial N^\star / \partial Q > 0$;
3. at fixed $Q$, $\Psi$ and $N = N^\star$, the area rate is strictly decreasing in $S$ and every
   solution of the area ODE tends to $S^\star$;
4. at fixed $\Psi$ and $N = N^\star$ with $Q = k S^\alpha \Psi^{1/2}$ following the channel, the
   rate $G(S) = k \Psi^{3/2} S^\alpha/(\rho_i L) - 2A (N/n)^n S$ vanishes at $S^\star$ with
   $G'(S^\star) = (\alpha - 1)\, 2A (N/n)^n > 0$, so the equilibrium is unstable.

Sources: H. Röthlisberger, *Water pressure in intra- and subglacial channels*, Journal of
Glaciology 11 (1972); J. F. Nye, *The flow law of ice from measurements in glacier tunnels,
laboratory experiments and the Jungfraufirn borehole experiment*, Proceedings of the Royal
Society A 219 (1953); K. M. Cuffey and W. S. B. Paterson, *The Physics of Glaciers*, 4th ed.,
Academic Press (2010). -/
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
