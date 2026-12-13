/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.ReversingMyxobacteriaWanted

open MeasureTheory Filter Topology Set

abbrev Position := ℝ × ℝ
abbrev Distribution := Position → ℝ → ℝ → ℝ → ℝ
abbrev Density := Position → ℝ → ℝ → ℝ
abbrev Direction := Position → ℝ → ℝ

/-- The unit gliding direction. -/
noncomputable def velocity (θ : ℝ) : Position := (Real.cos θ, Real.sin θ)

/-- The directional derivative in the plane. -/
noncomputable def along (u : Position → ℝ) (w x : Position) : ℝ :=
  w.1 * deriv (fun z => u (z, x.2)) x.1 + w.2 * deriv (fun z => u (x.1, z)) x.2

/-- Divergence in Cartesian coordinates. -/
noncomputable def divergence (u : Position → Position) (x : Position) : ℝ :=
  deriv (fun z => (u (z, x.2)).1) x.1 + deriv (fun z => (u (x.1, z)).2) x.2

/-- The reversal rate $\Lambda(\sigma, s)$: $\mathrm{rate}(\sigma)$ for age $s > 1$ and $0$ for
$s \le 1$; age is physical time since reversal divided by $T$. -/
noncomputable def reversalRate (rate : ℝ → ℝ) (σ s : ℝ) : ℝ :=
  if 1 < s then rate σ else 0

/-- The angular weight $w_d(\theta) = \exp(-1/(d\,|\cos\theta|))$ for $\cos\theta \ne 0$, and $0$
where $\cos\theta = 0$. -/
noncomputable def weight (d θ : ℝ) : ℝ :=
  if Real.cos θ = 0 then 0 else Real.exp (-1 / (d * |Real.cos θ|))

/-- The normalization $Z_d = \int_{-\pi/2}^{\pi/2} w_d(\theta)\,d\theta$. -/
noncomputable def normalization (d : ℝ) : ℝ :=
  ∫ θ in -(Real.pi / 2)..(Real.pi / 2), weight d θ

/-- The generalized von Mises distribution $M(\theta) = w_d(\theta - \theta_0)/Z_d$ of Lemma 2.1. -/
noncomputable def vonMises (d θ₀ θ : ℝ) : ℝ := weight d (θ - θ₀) / normalization d

/-- The first-quadrant integral defining the angular GCI: for $\theta$ in the first quadrant,
$g(\theta) = -\int_0^\theta N(\beta) / (\cos^2\beta\, \exp(-1/(d\cos\beta)))\,d\beta$, where
$N(\beta) = \int_\beta^{\pi/2} \sin 2\alpha\, \exp(-1/(d\cos\alpha))\,d\alpha$. -/
noncomputable def gQuadrant (d θ : ℝ) : ℝ :=
  -(∫ β in (0 : ℝ)..θ,
    (∫ α in β..(Real.pi / 2),
      Real.sin (2 * α) * Real.exp (-1 / (d * Real.cos α))) /
      (Real.cos β ^ 2 * Real.exp (-1 / (d * Real.cos β))))

/-- The odd, nematically periodic extension of the angular GCI. Values on the singular
rays are set to zero; its first-quadrant integral and all weighted averages are unaffected. -/
noncomputable def g (d θ : ℝ) : ℝ :=
  (SignType.sign (Real.cos θ) : ℝ) * (SignType.sign (Real.sin θ) : ℝ) *
    gQuadrant d (Real.arcsin |Real.sin θ|)

/-- Average over the first quadrant with respect to the generalized von Mises weight. -/
noncomputable def average (d : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(Real.pi / 2), φ θ * weight d θ) /
    (∫ θ in (0 : ℝ)..(Real.pi / 2), weight d θ)

/-- The transport coefficient $d_1 = \langle\cos\theta\rangle$ of equation (2.16), the average of
$\cos\theta$ over the first quadrant with respect to the weight $w_d$. -/
noncomputable def d₁ (d : ℝ) : ℝ := average d Real.cos

/-- The orientation transport coefficient
$d_2 = \langle g \sin\theta/\cos\theta\rangle / \langle g \sin\theta/\cos^2\theta\rangle$ of
equation (2.16), with first-quadrant averages with respect to the weight $w_d$. -/
noncomputable def d₂ (d : ℝ) : ℝ :=
  average d (fun θ => gQuadrant d θ * Real.sin θ / Real.cos θ) /
    average d (fun θ => gQuadrant d θ * Real.sin θ / Real.cos θ ^ 2)

/-- The orientation pressure coefficient
$\mu = d\,\langle g\sin\theta\rangle / \langle g \sin\theta/\cos^2\theta\rangle$ of equation (2.16),
with first-quadrant averages with respect to the weight $w_d$. -/
noncomputable def μ (d : ℝ) : ℝ :=
  d * average d (fun θ => gQuadrant d θ * Real.sin θ) /
    average d (fun θ => gQuadrant d θ * Real.sin θ / Real.cos θ ^ 2)

/-- The positive (`a = 1`) or negative (`a = -1`) angular half-circle. -/
def halfCircle (a θ₀ : ℝ) : Set ℝ :=
  {θ | θ ∈ Ioc (-Real.pi) Real.pi ∧ 0 < a * Real.cos (θ - θ₀)}

/-- A half-circle mass at a fixed age. -/
noncomputable def angularMass (a : ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (s t : ℝ) : ℝ := ∫ θ in halfCircle a (Θ x t), f x θ s t

/-- The local mass of one of the counter-moving populations. -/
noncomputable def kineticMass (a : ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (t : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), angularMass a f Θ x s t

/-- Nematic current, integrated over age and one full angular period. -/
noncomputable def nematicCurrent (f : Distribution) (x : Position) (t : ℝ) : Position :=
  (∫ s in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, Real.cos (2 * θ) * f x θ s t,
   ∫ s in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, Real.sin (2 * θ) * f x θ s t)

/-- A real local lift of the nematic mean axis, defined by the nonzero current.
Adding `π` gives the same axis and exchanges the labels of its two populations. -/
def IsNematicDirection (f : Distribution) (Θ : Direction) : Prop :=
  ∀ x t, 0 < t →
    let J := nematicCurrent f x t
    let r := Real.sqrt (J.1 ^ 2 + J.2 ^ 2)
    0 < r ∧ r * Real.cos (2 * Θ x t) = J.1 ∧ r * Real.sin (2 * Θ x t) = J.2

/-- The angular alignment flux
$\varsigma \sin(\theta - \Theta)\, f + d\cos^2(\theta - \Theta)\,\partial_\theta f$ with
$\varsigma = \operatorname{sign}\cos(\theta - \Theta)$, the bracket of equation (2.10). -/
noncomputable def alignmentFlux (d : ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (θ s t : ℝ) : ℝ :=
  (SignType.sign (Real.cos (θ - Θ x t)) : ℝ) * Real.sin (θ - Θ x t) * f x θ s t +
    d * Real.cos (θ - Θ x t) ^ 2 * deriv (fun α => f x α s t) θ

/-- The alignment collision operator: the $\theta$-derivative of the angular alignment flux. -/
noncomputable def alignment (d : ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (θ s t : ℝ) : ℝ := deriv (fun α => alignmentFlux d f Θ x α s t) θ

/-- Reversal is a loss at positive age; its gain is the age-zero renewal boundary. -/
noncomputable def reversal (rate : ℝ → ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (θ s t : ℝ) : ℝ :=
  -((if 0 < Real.cos (θ - Θ x t) then
      reversalRate rate (kineticMass (-1) f Θ x t) s else 0) +
    (if Real.cos (θ - Θ x t) < 0 then
      reversalRate rate (kineticMass 1 f Θ x t) s else 0)) * f x θ s t

/-- Transport and ageing in physical coordinates. Taking `v₀ = 1` gives (2.10). -/
noncomputable def transport (T v₀ : ℝ) (f : Distribution)
    (x : Position) (θ s t : ℝ) : ℝ :=
  deriv (fun τ => f x θ s τ) t +
    v₀ * divergence (fun y => (f y θ s t * Real.cos θ, f y θ s t * Real.sin θ)) x +
    deriv (fun a => f x θ a t) s / T

/-- The nonsingular transport-minus-reversal residual. -/
noncomputable def residual (T v₀ : ℝ) (rate : ℝ → ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (θ s t : ℝ) : ℝ := transport T v₀ f x θ s t - reversal rate f Θ x θ s t

/-- The age-zero renewal value at angle $\theta$:
$T \int_0^\infty \Lambda(m, s)\, f(x, \theta + \pi, s, t)\,ds$, where $m$ is the kinetic mass of the
negative population when $\cos(\theta - \Theta) < 0$ and of the positive population when
$\cos(\theta - \Theta) > 0$, and the rate term is $0$ on the singular rays; cells reverse to the
opposite angle at age zero. -/
noncomputable def incoming (T : ℝ) (rate : ℝ → ℝ) (f : Distribution) (Θ : Direction)
    (x : Position) (θ t : ℝ) : ℝ :=
  T * ∫ s in Ioi (0 : ℝ),
    ((if Real.cos (θ - Θ x t) < 0 then
        reversalRate rate (kineticMass (-1) f Θ x t) s else 0) +
      (if 0 < Real.cos (θ - Θ x t) then
        reversalRate rate (kineticMass 1 f Θ x t) s else 0)) * f x (θ + Real.pi) s t

/-- The scaled kinetic equation and its renewal boundary: $\Theta$ is a nematic direction of $f$;
for $s > 0$, $s \ne 1$, $t > 0$ and $\cos(\theta - \Theta) \ne 0$,
$\varepsilon\,\mathrm{transport}(f) = \mathrm{alignment}(f) + \varepsilon\,\mathrm{reversal}(f)$;
and for $t > 0$, $f$ at age zero equals the incoming renewal value. -/
def SolvesKinetic (d T v₀ ε : ℝ) (rate : ℝ → ℝ) (f : Distribution) (Θ : Direction) : Prop :=
  IsNematicDirection f Θ ∧
    (∀ x θ s t, 0 < s → s ≠ 1 → 0 < t → Real.cos (θ - Θ x t) ≠ 0 →
      ε * transport T v₀ f x θ s t =
        alignment d f Θ x θ s t + ε * reversal rate f Θ x θ s t) ∧
    ∀ x θ t, 0 < t → f x θ 0 t = incoming T rate f Θ x θ t

/-- Angular/age projection against the orientation GCI. -/
noncomputable def orientationMoment (d : ℝ) (u : Distribution) (Θ : Direction)
    (x : Position) (t : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), ∫ θ in (-Real.pi)..Real.pi, g d (θ - Θ x t) * u x θ s t

/-- Regularity of a family member: $f \ge 0$ for $s \ge 0$, $t > 0$; $f$ is $2\pi$-periodic in
$\theta$; $\Theta$ is $C^2$ for $t > 0$; for each $s \ge 0$, $f$ is $C^2$ in $(x, \theta, t)$ for
$t > 0$; $f$ is $C^1$ in $(x, \theta, s, t)$ for $s > 0$, $s \ne 1$, $t > 0$; $f$ is continuous in
age on $[0, \infty)$; the alignment flux is continuous in $\theta$; and near every $(x, t)$ with
$t > 0$ the sum $|f| + |\partial_t f| + |\partial_{x_1} f| + |\partial_{x_2} f|$ is bounded by a
function of $s$ integrable on $(0, \infty)$. -/
def Regular (d : ℝ) (f : Distribution) (Θ : Direction) : Prop :=
  (∀ x θ s t, 0 ≤ s → 0 < t → 0 ≤ f x θ s t) ∧
    (∀ x s t, 0 ≤ s → 0 < t → Function.Periodic (fun θ => f x θ s t) (2 * Real.pi)) ∧
    ContDiffOn ℝ 2 (fun p : Position × ℝ => Θ p.1 p.2) {p | 0 < p.2} ∧
    (∀ s, 0 ≤ s → ContDiffOn ℝ 2
      (fun p : (Position × ℝ) × ℝ => f p.1.1 p.1.2 s p.2) {p | 0 < p.2}) ∧
    ContDiffOn ℝ 1
      (fun p : ((Position × ℝ) × ℝ) × ℝ => f p.1.1.1 p.1.1.2 p.1.2 p.2)
      {p | 0 < p.1.2 ∧ p.1.2 ≠ 1 ∧ 0 < p.2} ∧
    (∀ x θ t, 0 < t → ContinuousOn (fun s => f x θ s t) (Ici 0)) ∧
    (∀ x s t, 0 ≤ s → 0 < t → Continuous (fun θ => alignmentFlux d f Θ x θ s t)) ∧
    ∀ x t, 0 < t → ∃ U : Set (Position × ℝ), IsOpen U ∧ (x, t) ∈ U ∧
      ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
        ∀ p ∈ U, 0 < p.2 → ∀ s, 0 ≤ s → ∀ θ,
          |f p.1 θ s p.2| + |deriv (fun τ => f p.1 θ s τ) p.2| +
            |deriv (fun z => f (z, p.1.2) θ s p.2) p.1.1| +
            |deriv (fun z => f (p.1.1, z) θ s p.2) p.1.2| ≤ B s

/-- Integrability needed to project the kinetic equation: for $t > 0$ and $s > 0$, $s \ne 1$, the
alignment term, the residual, and their products with the angular GCI are integrable in $\theta$
over a period; their GCI projections are integrable in $s$ on $(0, \infty)$; and the incoming
renewal integrand is integrable in $s$. -/
def ProjectionIntegrable (d T v₀ : ℝ) (rate : ℝ → ℝ)
    (f : Distribution) (Θ : Direction) : Prop :=
  ∀ x t, 0 < t →
    (∀ s, 0 < s → s ≠ 1 →
      IntegrableOn (fun θ => alignment d f Θ x θ s t) (Ioc (-Real.pi) Real.pi) ∧
      IntegrableOn (fun θ => residual T v₀ rate f Θ x θ s t) (Ioc (-Real.pi) Real.pi) ∧
      IntegrableOn (fun θ => g d (θ - Θ x t) * alignment d f Θ x θ s t)
        (Ioc (-Real.pi) Real.pi) ∧
      IntegrableOn (fun θ => g d (θ - Θ x t) * residual T v₀ rate f Θ x θ s t)
        (Ioc (-Real.pi) Real.pi)) ∧
    IntegrableOn (fun s => ∫ θ in (-Real.pi)..Real.pi,
      g d (θ - Θ x t) * alignment d f Θ x θ s t) (Ioi 0) ∧
    IntegrableOn (fun s => ∫ θ in (-Real.pi)..Real.pi,
      g d (θ - Θ x t) * residual T v₀ rate f Θ x θ s t) (Ioi 0) ∧
    ∀ θ, IntegrableOn (fun s =>
      ((if Real.cos (θ - Θ x t) < 0 then
          reversalRate rate (kineticMass (-1) f Θ x t) s else 0) +
        (if 0 < Real.cos (θ - Θ x t) then
          reversalRate rate (kineticMass 1 f Θ x t) s else 0)) * f x (θ + Real.pi) s t) (Ioi 0)

/-- The formal limit passages of Proposition 2.3, as $\varepsilon \to 0^+$ at every $(x, t)$ with
$t > 0$: $\Theta^\varepsilon \to \theta_0$; $f^\varepsilon \to F$ for $s \ge 0$; for $s > 0$,
$s \ne 1$ off the singular rays, $\mathrm{alignment}(f^\varepsilon) \to \mathrm{alignment}(F)$ and
$\varepsilon\,\mathrm{residual}(f^\varepsilon) \to 0$; for $s > 0$, $s \ne 1$, the half-circle
masses of the residual converge to those of $F$; the orientation moment of the residual converges
to that of $F$; and the incoming renewal values converge. -/
def IsFormalLimit (d T v₀ : ℝ) (rate : ℝ → ℝ) (f : ℝ → Distribution)
    (Θ : ℝ → Direction) (F : Distribution) (θ₀ : Direction) : Prop :=
  ∀ x t, 0 < t →
    Tendsto (fun ε => Θ ε x t) (𝓝[>] 0) (𝓝 (θ₀ x t)) ∧
    (∀ θ s, 0 ≤ s → Tendsto (fun ε => f ε x θ s t) (𝓝[>] 0) (𝓝 (F x θ s t))) ∧
    (∀ θ s, 0 < s → s ≠ 1 → Real.cos (θ - θ₀ x t) ≠ 0 →
      Tendsto (fun ε => alignment d (f ε) (Θ ε) x θ s t)
        (𝓝[>] 0) (𝓝 (alignment d F θ₀ x θ s t)) ∧
      Tendsto (fun ε => ε * residual T v₀ rate (f ε) (Θ ε) x θ s t) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ a ∈ ({-1, 1} : Set ℝ), ∀ s, 0 < s → s ≠ 1 →
      Tendsto (fun ε => angularMass a (residual T v₀ rate (f ε) (Θ ε)) (Θ ε) x s t)
        (𝓝[>] 0) (𝓝 (angularMass a (residual T v₀ rate F θ₀) θ₀ x s t))) ∧
    Tendsto (fun ε => orientationMoment d (residual T v₀ rate (f ε) (Θ ε)) (Θ ε) x t)
      (𝓝[>] 0) (𝓝 (orientationMoment d (residual T v₀ rate F θ₀) θ₀ x t)) ∧
    ∀ θ, Tendsto (fun ε => incoming T rate (f ε) (Θ ε) x θ t)
      (𝓝[>] 0) (𝓝 (incoming T rate F θ₀ x θ t))

/-- The two-population equilibrium: $\rho_+(x, s, t)\, M_\Theta(\theta)$ where
$\cos(\theta - \Theta) > 0$, $\rho_-(x, s, t)\, M_\Theta(\theta)$ where $\cos(\theta - \Theta) < 0$,
and $0$ on the singular rays, with $M_\Theta$ the generalized von Mises distribution centred at
$\Theta$. -/
noncomputable def equilibrium (d : ℝ) (rhoPlus rhoMinus : Density) (Θ : Direction)
    (x : Position) (θ s t : ℝ) : ℝ :=
  (if 0 < Real.cos (θ - Θ x t) then rhoPlus x s t else
    if Real.cos (θ - Θ x t) < 0 then rhoMinus x s t else 0) * vonMises d (Θ x t) θ

/-- The total mass of an age density. -/
noncomputable def totalMass (ρ : Density) (x : Position) (t : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), ρ x s t

/-- The hydrodynamic system (2.17a–c) with the renewals (2.18): $\rho_\pm \ge 0$, continuous in age
on $[0, \infty)$ and integrable in age for $t > 0$; for $s > 0$, $s \ne 1$, $t > 0$,
$\partial_t \rho_\pm \pm d_1 v_0 \nabla_x \cdot (\rho_\pm v(\Theta)) + \partial_s \rho_\pm / T$
equals $-\Lambda(\bar\rho_\mp, s)\,\rho_\pm$, where $\bar\rho_\pm$ is the total mass over age; the
sum of $(\bar\rho_+ + \bar\rho_-)\,\partial_t \Theta$,
$d_2 v_0 (\bar\rho_+ - \bar\rho_-)\,(v(\Theta)\cdot\nabla_x)\Theta$ and
$\mu v_0\, (v(\Theta)^\perp \cdot \nabla_x)(\bar\rho_+ - \bar\rho_-)$ is $0$; and at age zero
$\rho_\pm = T\int_0^\infty \Lambda(\bar\rho_\pm, s)\,\rho_\mp\,ds$. -/
def SolvesHydrodynamics (d T v₀ : ℝ) (rate : ℝ → ℝ)
    (rhoPlus rhoMinus : Density) (Θ : Direction) : Prop :=
  (∀ x s t, 0 ≤ s → 0 < t → 0 ≤ rhoPlus x s t ∧ 0 ≤ rhoMinus x s t) ∧
    (∀ x t, 0 < t → ContinuousOn (fun s => rhoPlus x s t) (Ici 0) ∧
      ContinuousOn (fun s => rhoMinus x s t) (Ici 0)) ∧
    (∀ x t, 0 < t → IntegrableOn (fun s => rhoPlus x s t) (Ioi 0) ∧
      IntegrableOn (fun s => rhoMinus x s t) (Ioi 0)) ∧
    (∀ x s t, 0 < s → s ≠ 1 → 0 < t →
      deriv (fun τ => rhoPlus x s τ) t + d₁ d * v₀ *
        divergence (fun y => (rhoPlus y s t * Real.cos (Θ y t),
          rhoPlus y s t * Real.sin (Θ y t))) x + deriv (fun a => rhoPlus x a t) s / T =
          -reversalRate rate (totalMass rhoMinus x t) s * rhoPlus x s t) ∧
    (∀ x s t, 0 < s → s ≠ 1 → 0 < t →
      deriv (fun τ => rhoMinus x s τ) t - d₁ d * v₀ *
        divergence (fun y => (rhoMinus y s t * Real.cos (Θ y t),
          rhoMinus y s t * Real.sin (Θ y t))) x + deriv (fun a => rhoMinus x a t) s / T =
          -reversalRate rate (totalMass rhoPlus x t) s * rhoMinus x s t) ∧
    (∀ x t, 0 < t →
      (totalMass rhoPlus x t + totalMass rhoMinus x t) * deriv (fun τ => Θ x τ) t +
        d₂ d * v₀ * (totalMass rhoPlus x t - totalMass rhoMinus x t) *
          along (fun y => Θ y t) (velocity (Θ x t)) x +
        μ d * v₀ * along (fun y => totalMass rhoPlus y t - totalMass rhoMinus y t)
          (-Real.sin (Θ x t), Real.cos (Θ x t)) x = 0) ∧
    ∀ x t, 0 < t →
      rhoPlus x 0 t = T * ∫ s in Ioi (0 : ℝ),
        reversalRate rate (totalMass rhoPlus x t) s * rhoMinus x s t ∧
      rhoMinus x 0 t = T * ∫ s in Ioi (0 : ℝ),
        reversalRate rate (totalMass rhoMinus x t) s * rhoPlus x s t

/-- **Formal age-structured hydrodynamic limit of reversing myxobacteria.** Let `d = D/ν > 0`,
`T > 0` and `v₀ > 0`, and let the nonnegative, continuous density response `rate` be bounded.
Reversal is forbidden for ages in `[0,1]` and equals `rate` of the opposing mass thereafter. For a
regular family solving the locally interacting kinetic equation and its age-zero boundary, assume a
regular limit exists, has nonzero nematic current, and permits the collision, GCI, and renewal limit
passages specified in `IsFormalLimit`, including `ε * residual (f ε) → 0`. The GCI cancellations are
the half-circle and orientation identities of Lemma 2.2. Then this limit is the two-population
generalized von Mises equilibrium, the family converges to it, and its nonnegative, finite age
densities solve all three physical-unit equations and both age-zero renewals.

This is conditional limit identification, recording the source's formal calculation rather than
asserting existence or compactness of a kinetic limit. `Regular` makes smoothness and domination
explicit; `ProjectionIntegrable` excludes divergent moments. The positive normalizations and the
nonzero coefficient denominator make the divisions defined. Directions are real local lifts of axes
modulo `π`; singular angular rays are interpreted by continuous equilibrium values. The age
equations are classical away from `s = 1`, where the refractory gate jumps, with continuity in age
and the renewal trace at zero.

Source: P. Degond, A. Manhart and H. Yu, "An age-structured continuum model for myxobacteria"
(2017), equations (2.9)–(2.10), Lemmas 2.1–2.2, Proposition 2.3, coefficients (2.16), physical-unit
equations (2.17) and renewals (2.18), https://doi.org/10.48550/arXiv.1702.06939. The source prints
the denominator of the angular GCI with `exp (1 / (d cos β))`; the statement here uses
`exp (-1 / (d cos β))`. -/
public theorem_wanted hydrodynamicLimit (d T v₀ : ℝ) (hd : 0 < d) (hT : 0 < T)
    (hv₀ : 0 < v₀) (rate : ℝ → ℝ) (hrate : Continuous rate)
    (hratenonneg : ∀ σ, 0 ≤ σ → 0 ≤ rate σ)
    (hratebounded : ∃ L : ℝ, ∀ σ, 0 ≤ σ → rate σ ≤ L)
    (hZ : 0 < normalization d)
    (hAverage : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), weight d θ)
    (hDenominator : average d (fun θ => gQuadrant d θ * Real.sin θ / Real.cos θ ^ 2) ≠ 0)
    (f : ℝ → Distribution) (Θ : ℝ → Direction) (F : Distribution) (θ₀ : Direction)
    (hKinetic : ∀ ε, 0 < ε → SolvesKinetic d T v₀ ε rate (f ε) (Θ ε))
    (hRegular : ∀ ε, 0 < ε → Regular d (f ε) (Θ ε))
    (hIntegrable : ∀ ε, 0 < ε → ProjectionIntegrable d T v₀ rate (f ε) (Θ ε))
    (hRegularLimit : Regular d F θ₀) (hAxis : IsNematicDirection F θ₀)
    (hIntegrableLimit : ProjectionIntegrable d T v₀ rate F θ₀)
    (hGCI : ∀ ε, 0 < ε → ∀ x t, 0 < t →
      (∀ a ∈ ({-1, 1} : Set ℝ), ∀ s, 0 < s → s ≠ 1 →
        angularMass a (alignment d (f ε) (Θ ε)) (Θ ε) x s t = 0) ∧
      orientationMoment d (alignment d (f ε) (Θ ε)) (Θ ε) x t = 0)
    (hLimit : IsFormalLimit d T v₀ rate f Θ F θ₀) :
    ∃ rhoPlus rhoMinus : Density,
      (∀ x s t, 0 ≤ s → 0 < t →
        rhoPlus x s t = angularMass 1 F θ₀ x s t ∧
        rhoMinus x s t = angularMass (-1) F θ₀ x s t) ∧
      (∀ x θ s t, 0 ≤ s → 0 < t → F x θ s t = equilibrium d rhoPlus rhoMinus θ₀ x θ s t) ∧
      (∀ x θ s t, 0 ≤ s → 0 < t →
        Tendsto (fun ε => f ε x θ s t) (𝓝[>] 0) (𝓝 (equilibrium d rhoPlus rhoMinus θ₀ x θ s t))) ∧
      SolvesHydrodynamics d T v₀ rate rhoPlus rhoMinus θ₀

end WantedExt.Biology.ReversingMyxobacteriaWanted
