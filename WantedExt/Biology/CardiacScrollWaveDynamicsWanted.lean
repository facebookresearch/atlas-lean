/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cardiac scroll-wave filaments: tension, collapse and lengthening

A scroll wave in a three-dimensional excitable medium, such as a model of cardiac tissue, rotates
around a curve called its filament. Two statements to prove concern a filament that moves by
Keener's law for an untwisted filament: the part of the filament velocity normal to the filament
equals $\alpha K + \beta\,(T \times K)$, where $T$ is the unit tangent, $K$ the curvature vector,
$\times$ the cross product of $\mathbb{R}^3$, $\alpha$ a real coefficient called the filament
tension and $\beta$ a second real coefficient.

1. **Filament tension law.** The length $L(t)$ of a closed filament that moves by the law
   satisfies $L'(t) = -\alpha \int \kappa^2\,ds$, where $\kappa = |K|$ is the curvature and $s$
   is arc length; $L$ decreases strictly when $\alpha > 0$ and increases strictly when
   $\alpha < 0$; for $t \le t'$, $L(t')^2 \le L(t)^2 - 8\pi^2\alpha\,(t' - t)$ when $\alpha > 0$
   and the reverse inequality holds when $\alpha < 0$; and when $\alpha > 0$ the time interval
   on which the hypotheses hold ends at most $L(t)^2/(8\pi^2\alpha)$ after $t$.
2. **Collapse and drift of scroll rings.** A circular ring of radius $\rho(t)$ at height
   $\zeta(t)$ moves by the law exactly when $\rho' = -\alpha/\rho$ and $\zeta' = \beta/\rho$;
   then $\rho(t')^2 = \rho(t)^2 - 2\alpha\,(t' - t)$, and when $\alpha > 0$ the time interval
   on which the hypotheses hold ends at most $\rho(t)^2/(2\alpha)$ after $t$.

Twist of the scroll wave around its filament is not modeled. The derivation of the law from a
reaction–diffusion equation, and any formula for the coefficients $\alpha$ and $\beta$, are not
stated here.

## References

- J. P. Keener, *The dynamics of three-dimensional scroll waves in excitable media*, Physica D
  31 (1988), 269–276 (not read; unverified).
- V. N. Biktashev, A. V. Holden and H. Zhang, *Tension of organizing filaments of scroll waves*,
  Phil. Trans. R. Soc. Lond. A 347 (1994), 611–630 (not read; unverified).
- W. Fenchel, *Über Krümmung und Windung geschlossener Raumkurven*, Math. Ann. 101 (1929),
  238–252 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.CardiacScrollWaveDynamicsWanted

/-! ## Keener's law -/

/-- **Keener's filament-motion law for an untwisted filament.**

Let $\gamma(t, u) \in \mathbb{R}^3$ be the point with parameter $u \in \mathbb{R}$ of a curve
that moves with time $t \in \mathbb{R}$, and let $\alpha$ and $\beta$ be real numbers. Write
$\partial_u$ and $\partial_t$ for the derivatives with respect to the parameter and to time,
$|\cdot|$ for the Euclidean norm, $\cdot$ for the dot product and $\times$ for the cross product
of $\mathbb{R}^3$. At a time $t$ and a parameter $u$ put
$$T(v) = \frac{\partial_u \gamma(t, v)}{|\partial_u \gamma(t, v)|} \quad (v \in \mathbb{R}),
\qquad K = \frac{\partial_u T(u)}{|\partial_u \gamma(t, u)|}, \qquad
V = \partial_t \gamma(t, u),$$
the unit tangent at time $t$, pointing in the direction of increasing parameter, the curvature
vector at $u$ and the velocity at $u$. A derivative that does not exist is taken to be $0$, and
a vector divided by $0$ is taken to be $0$. The curve satisfies Keener's law with coefficients
$\alpha$ and $\beta$ at time $t$ and parameter $u$ when
$$V - (V \cdot T(u))\,T(u) = \alpha K + \beta\,(T(u) \times K).$$

Source: derived here. The law is meant as the zero-twist filament-motion law of J. P. Keener,
*The dynamics of three-dimensional scroll waves in excitable media*, Physica D 31 (1988),
269–276 (not read; unverified), with $\alpha$ the filament tension and with the parametrization
meant to orient the filament by the sense of rotation of the scroll wave.
-/
def SatisfiesKeenerLaw (α β : ℝ) (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t u : ℝ) : Prop :=
  let T : ℝ → EuclideanSpace ℝ (Fin 3) := fun v => ‖deriv (γ t) v‖⁻¹ • deriv (γ t) v
  let K : EuclideanSpace ℝ (Fin 3) := ‖deriv (γ t) u‖⁻¹ • deriv T u
  let B : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (crossProduct (WithLp.ofLp (T u)) (WithLp.ofLp K))
  let V : EuclideanSpace ℝ (Fin 3) := deriv (fun s => γ s u) t
  V - inner ℝ V (T u) • T u = α • K + β • B

/-! ## Filament tension: shortening, lengthening and collapse -/

/-- **Filament tension law for closed untwisted filaments, as a statement to prove.**

Let $a, b, \alpha, \beta$ be real numbers and let $\gamma(t, u) \in \mathbb{R}^3$ be the point
with parameter $u \in \mathbb{R}$ of a curve that moves with time $t$. Write $\partial_u$ and
$\partial_t$ for the derivatives with respect to the parameter and to time, $|\cdot|$ for the
Euclidean norm, $\cdot$ for the dot product and $\times$ for the cross product of
$\mathbb{R}^3$, and put
$$T(t, u) = \frac{\partial_u \gamma(t, u)}{|\partial_u \gamma(t, u)|}, \qquad
K(t, u) = \frac{\partial_u T(t, u)}{|\partial_u \gamma(t, u)|}, \qquad
V(t, u) = \partial_t \gamma(t, u),$$
the unit tangent, the curvature vector and the velocity, and
$$L(t) = \int_0^1 |\partial_u \gamma(t, u)|\,du,$$
the length of the curve over one period at time $t$. Assume that:

- $\gamma$ is twice continuously differentiable as a function of $(t, u)$ on the set
  $(a, b) \times \mathbb{R}$;
- for every $t \in (a, b)$ the curve is closed with period $1$, that is
  $\gamma(t, u + 1) = \gamma(t, u)$ for every $u$, and regular, that is
  $\partial_u \gamma(t, u) \neq 0$ for every $u$;
- the curve moves by Keener's law with coefficients $\alpha$ and $\beta$: for every
  $t \in (a, b)$ and every $u$,
  $$V - (V \cdot T)\,T = \alpha K + \beta\,(T \times K),$$
  with every term evaluated at $(t, u)$.

Then:

1. for every $t \in (a, b)$, $L$ is differentiable at $t$ with
   $$L'(t) = -\alpha \int_0^1 |K(t, u)|^2\,|\partial_u \gamma(t, u)|\,du;$$
2. if $\alpha > 0$, $L$ is strictly decreasing on $(a, b)$;
3. if $\alpha < 0$, $L$ is strictly increasing on $(a, b)$;
4. if $\alpha > 0$, then $L(t')^2 \le L(t)^2 - 8\pi^2\alpha\,(t' - t)$ for all $t \le t'$ in
   $(a, b)$;
5. if $\alpha < 0$, then $L(t)^2 - 8\pi^2\alpha\,(t' - t) \le L(t')^2$ for all $t \le t'$ in
   $(a, b)$;
6. if $\alpha > 0$, then $b - t \le L(t)^2/(8\pi^2\alpha)$ for every $t \in (a, b)$.

Source: the law of motion is attributed to J. P. Keener, *The dynamics of three-dimensional
scroll waves in excitable media*, Physica D 31 (1988), 269–276 (not read; unverified), and the
length law with its sign dichotomy (clauses 1 to 3) to V. N. Biktashev, A. V. Holden and
H. Zhang, *Tension of organizing filaments of scroll waves*, Phil. Trans. R. Soc. Lond. A 347
(1994), 611–630 (not read; unverified). The hypotheses, the parametrization with period $1$ and
clauses 4 to 6 are formulated here and are not attributed to these works. Fenchel's theorem,
that the integral of the curvature of a closed space curve with respect to arc length is at
least $2\pi$, is cited as background for clauses 4 to 6: W. Fenchel, *Über Krümmung und Windung
geschlossener Raumkurven*, Math. Ann. 101 (1929), 238–252 (not read; unverified).
-/
theorem_wanted filament_tension_length_law
    (α β a b : ℝ) (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ : ContDiffOn ℝ 2 (Function.uncurry γ) (Set.Ioo a b ×ˢ Set.univ))
    (hper : ∀ t ∈ Set.Ioo a b, Function.Periodic (γ t) 1)
    (hreg : ∀ t ∈ Set.Ioo a b, ∀ u : ℝ, deriv (γ t) u ≠ 0)
    (hlaw : ∀ t ∈ Set.Ioo a b, ∀ u : ℝ, SatisfiesKeenerLaw α β γ t u) :
    let T : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t u =>
      ‖deriv (γ t) u‖⁻¹ • deriv (γ t) u
    let K : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t u =>
      ‖deriv (γ t) u‖⁻¹ • deriv (T t) u
    let L : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..1, ‖deriv (γ t) u‖
    (∀ t ∈ Set.Ioo a b, HasDerivAt L
      (-(α * ∫ u in (0 : ℝ)..1, ‖K t u‖ ^ 2 * ‖deriv (γ t) u‖)) t) ∧
    (0 < α → StrictAntiOn L (Set.Ioo a b)) ∧
    (α < 0 → StrictMonoOn L (Set.Ioo a b)) ∧
    (0 < α → ∀ t ∈ Set.Ioo a b, ∀ t' ∈ Set.Ioo a b, t ≤ t' →
      L t' ^ 2 ≤ L t ^ 2 - 8 * Real.pi ^ 2 * α * (t' - t)) ∧
    (α < 0 → ∀ t ∈ Set.Ioo a b, ∀ t' ∈ Set.Ioo a b, t ≤ t' →
      L t ^ 2 - 8 * Real.pi ^ 2 * α * (t' - t) ≤ L t' ^ 2) ∧
    (0 < α → ∀ t ∈ Set.Ioo a b, b - t ≤ L t ^ 2 / (8 * Real.pi ^ 2 * α))

/-! ## Scroll rings -/

/-- **Collapse and drift of untwisted scroll rings, as a statement to prove.**

Let $a, b, \alpha, \beta$ be real numbers and let $\rho$ and $\zeta$ be real functions of a
real variable, differentiable at every point of $(a, b)$, with $\rho(t) > 0$ for every
$t \in (a, b)$. Consider the circular ring of radius $\rho(t)$ in the horizontal plane at height
$\zeta(t)$, centered on the vertical axis and parametrized counterclockwise with period $1$:
$$R(t, u) = \bigl(\rho(t) \cos 2\pi u,\ \rho(t) \sin 2\pi u,\ \zeta(t)\bigr) \in \mathbb{R}^3
\qquad (t, u \in \mathbb{R}).$$
Write $\partial_u$ and $\partial_t$ for the derivatives with respect to the parameter $u$ and
to time $t$, $|\cdot|$ for the Euclidean norm, $\cdot$ for the dot product and $\times$ for the
cross product of $\mathbb{R}^3$, and put
$$T = \frac{\partial_u R}{|\partial_u R|}, \qquad K = \frac{\partial_u T}{|\partial_u R|},
\qquad V = \partial_t R,$$
the unit tangent, the curvature vector and the velocity of the ring, all functions of $(t, u)$.
Say that the ring moves by Keener's law with coefficients $\alpha$ and $\beta$ at $(t, u)$ when
$$V - (V \cdot T)\,T = \alpha K + \beta\,(T \times K)$$
with every term evaluated at $(t, u)$. Then:

1. the ring moves by Keener's law at every $t \in (a, b)$ and every $u \in \mathbb{R}$ if and
   only if $\rho'(t) = -\alpha/\rho(t)$ and $\zeta'(t) = \beta/\rho(t)$ for every
   $t \in (a, b)$;
2. if $\rho'(t) = -\alpha/\rho(t)$ and $\zeta'(t) = \beta/\rho(t)$ for every $t \in (a, b)$,
   then:
   - for all $t, t' \in (a, b)$, $\rho(t')^2 = \rho(t)^2 - 2\alpha\,(t' - t)$ and
     $\alpha\,(\zeta(t') - \zeta(t)) = \beta\,(\rho(t) - \rho(t'))$;
   - if $\alpha > 0$, $\rho$ is strictly decreasing on $(a, b)$ and
     $b - t \le \rho(t)^2/(2\alpha)$ for every $t \in (a, b)$;
   - if $\alpha < 0$, $\rho$ is strictly increasing on $(a, b)$.

Source: the ring equations $\rho' = -\alpha/\rho$ and $\zeta' = \beta/\rho$ of clause 1 are
attributed to J. P. Keener, *The dynamics of three-dimensional scroll waves in excitable media*,
Physica D 31 (1988), 269–276 (not read; unverified). The parametrization of the ring and
clause 2 are formulated here and are not attributed to that work.
-/
theorem_wanted scroll_ring_collapse_and_drift
    (α β a b : ℝ) (ρ ζ : ℝ → ℝ) (hρ : ∀ t ∈ Set.Ioo a b, 0 < ρ t)
    (hρd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ ρ t)
    (hζd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ ζ t) :
    let R : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t u =>
      !₂[ρ t * Real.cos (2 * Real.pi * u), ρ t * Real.sin (2 * Real.pi * u), ζ t]
    ((∀ t ∈ Set.Ioo a b, ∀ u : ℝ, SatisfiesKeenerLaw α β R t u) ↔
      ∀ t ∈ Set.Ioo a b, HasDerivAt ρ (-α / ρ t) t ∧ HasDerivAt ζ (β / ρ t) t) ∧
    ((∀ t ∈ Set.Ioo a b, HasDerivAt ρ (-α / ρ t) t ∧ HasDerivAt ζ (β / ρ t) t) →
      (∀ t ∈ Set.Ioo a b, ∀ t' ∈ Set.Ioo a b,
        ρ t' ^ 2 = ρ t ^ 2 - 2 * α * (t' - t) ∧ α * (ζ t' - ζ t) = β * (ρ t - ρ t')) ∧
      (0 < α → StrictAntiOn ρ (Set.Ioo a b) ∧
        ∀ t ∈ Set.Ioo a b, b - t ≤ ρ t ^ 2 / (2 * α)) ∧
      (α < 0 → StrictMonoOn ρ (Set.Ioo a b)))

end WantedExt.Biology.CardiacScrollWaveDynamicsWanted
