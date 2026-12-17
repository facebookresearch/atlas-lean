/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Vascular branching and pulsatile flow

Formal target statements for two foundational theorems of cardiovascular fluid mechanics:

1. **Murray's law of optimal vascular branching (1926):** minimizing the combined Poiseuille
   viscous pumping power and metabolic blood-volume maintenance cost of a cylindrical vessel yields
   the unique optimal radius scaling $Q = \frac{\pi}{4}\sqrt{b/\mu}\,r^3$, the bifurcation cube
   law $r_0^3 = r_1^3 + r_2^3$ under volumetric flow conservation, and Murray's optimal planar
   branching angle formulas at a local minimum of total vessel cost.
2. **Womersley's exact oscillatory arterial blood flow theorem (1955):** the complex Bessel-function
   profile parameterized by the Womersley number $\alpha = R\sqrt{\omega/\nu}$ uniquely solves the
   axisymmetric pulsatile Navier–Stokes radial ODE among solutions continuous on $[0, R]$ with
   no-slip boundary condition, integrates to Womersley's closed-form volumetric flow, and converges
   to parabolic Poiseuille flow as $\omega \to 0^+$.

The model quantities (the vascular power cost, the optimal radius, the cost per unit length, the
Womersley number and phase factor, and the velocity and flow amplitudes) are written out inside
the statements that use them. Each statement's Source paragraph gives the exact place of each
credit and names the clauses that its credits do not cover.

## References

- C. D. Murray, *The physiological principle of minimum work. I. The vascular system and the cost of
  blood volume*, Proc. Natl. Acad. Sci. USA 12 (1926), 207–214.
- C. D. Murray, *The physiological principle of minimum work applied to the angle of branching of
  arteries*, J. Gen. Physiol. 9 (1926), 835–841.
- J. R. Womersley, *Method for the calculation of velocity, rate of flow and viscous drag in
  arteries when the pressure gradient is known*, J. Physiol. 127 (1955), 553–563 (not read;
  unverified).
- P. R. Painter, P. Edén and H.-U. Bengtsson, *Pulsatile blood flow, shear force, energy
  dissipation and Murray's Law*, Theor. Biol. Med. Model. 3 (2006), 31.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.VascularBranchingPulsatileFlowWanted

/-! ## Murray's law of optimal vascular branching -/

/-- **Murray's optimal radius and cube law, as a statement to prove.** Let $\mu, b, L, Q > 0$.
For real $r$ let
$$P(r) = \frac{8 \mu L Q^2}{\pi r^4} + b \pi r^2 L,$$
the viscous dissipation of Poiseuille flow of rate $Q$ in a cylindrical vessel of length $L$ and
radius $r$ for a fluid of dynamic viscosity $\mu$, plus the metabolic cost, at $b$ per unit
volume, of the vessel's volume (at $r = 0$ the first term takes the value $0$). For real $q$ let
$$r^*(q) = \left(\frac{16 \mu q^2}{\pi^2 b}\right)^{1/6},$$
the nonnegative sixth root. Then:
1. $r^*(Q) > 0$, and $P(r^*(Q)) \le P(r)$ for every $r > 0$, with equality only for
   $r = r^*(Q)$;
2. $Q = \frac{\pi}{4}\sqrt{b/\mu}\,r^*(Q)^3$;
3. for all real $Q_0, Q_1, Q_2$ with $Q_1, Q_2 > 0$ and $Q_0 = Q_1 + Q_2$, the radii
   $r_i = r^*(Q_i)$ satisfy $r_0^3 = r_1^3 + r_2^3$.

Source: C. D. Murray, *The physiological principle of minimum work. I. The vascular system and
the cost of blood volume*, Proc. Natl. Acad. Sci. USA 12 (1926), 207–214, p. 210, eqs. (2)–(4),
for 1 (the paper finds the minimizer by setting the derivative in $r$ to zero), and p. 212,
eq. (7), for 2; in the paper's notation $f$, $\eta$, $l$ and $E$ stand for $Q$, $\mu$, $L$ and
$P(r)$. For 3: C. D. Murray, *The physiological principle of minimum work applied to the angle
of branching of arteries*, J. Gen. Physiol. 9 (1926), 835–841, p. 837, which derives
$r_0^3 = r_1^3 + r_2^3$ from conservation of flow and $f = k' r^3$. -/
theorem_wanted murray_optimal_radius_and_cube_law
    (μ b L Q : ℝ) (hμ : 0 < μ) (hb : 0 < b) (hL : 0 < L) (hQ : 0 < Q) :
    let vascularPower : ℝ → ℝ := fun r =>
      8 * μ * L * Q ^ 2 / (Real.pi * r ^ 4) + b * Real.pi * r ^ 2 * L
    let murrayOptimalRadius : ℝ → ℝ := fun q =>
      (16 * μ * q ^ 2 / (Real.pi ^ 2 * b)) ^ ((1 : ℝ) / 6)
    let rStar := murrayOptimalRadius Q
    0 < rStar ∧
    (∀ r : ℝ, 0 < r → vascularPower rStar ≤ vascularPower r) ∧
    (∀ r : ℝ, 0 < r → vascularPower r = vascularPower rStar → r = rStar) ∧
    Q = (Real.pi / 4) * Real.sqrt (b / μ) * rStar ^ 3 ∧
    ∀ Q₀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ → Q₀ = Q₁ + Q₂ →
      (murrayOptimalRadius Q₀) ^ 3 =
        (murrayOptimalRadius Q₁) ^ 3 + (murrayOptimalRadius Q₂) ^ 3

/-- **Murray's optimal branching angles, as a statement to prove.** Let $b > 0$ and
$r_0, r_1, r_2 > 0$ with $r_0^3 = r_1^3 + r_2^3$, let $p_0, p_1, p_2$ be points of the
Euclidean plane, and let $x$, distinct from $p_0, p_1, p_2$, be a local minimizer of
$y \mapsto \sum_{i=0}^{2} c(r_i)\,|y - p_i|$, where $c(r) = \frac{3}{2} b \pi r^2$ is the cost
per unit length of a Murray vessel of radius $r$. Write $e_i = (p_i - x)/|p_i - x|$, let
$\theta_1$ and $\theta_2$ be the angles between $x - p_0$ and $p_1 - x$, and between $x - p_0$
and $p_2 - x$, and let $\varphi$ be the angle between $p_1 - x$ and $p_2 - x$ (all in
$[0, \pi]$). Then:
1. $r_0^2 e_0 + r_1^2 e_1 + r_2^2 e_2 = 0$;
2. $\cos\theta_1 = \dfrac{r_0^4 + r_1^4 - r_2^4}{2 r_0^2 r_1^2}$,
   $\cos\theta_2 = \dfrac{r_0^4 + r_2^4 - r_1^4}{2 r_0^2 r_2^2}$ and
   $\cos\varphi = \dfrac{r_0^4 - r_1^4 - r_2^4}{2 r_1^2 r_2^2}$;
3. $r_0^2 < r_1^2 + r_2^2$, and each of the three right-hand sides in 2 has absolute value
   less than $1$.

Source: C. D. Murray, *The physiological principle of minimum work applied to the angle of
branching of arteries*, J. Gen. Physiol. 9 (1926), 835–841, p. 837: 1 appears there as the
three virtual-work equations (its inner products with $-e_0$, $e_1$ and $e_2$), and 2 as the
three equations for $\cos x$, $\cos y$ and $\cos(x + y)$ just before eqs. (5)–(7), where $x$,
$y$ and $x + y$ are $\theta_1$, $\theta_2$ and $\varphi$. This credit does not cover 3. -/
theorem_wanted murray_optimal_branching_angles
    (b : ℝ) (hb : 0 < b) (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i)
    (hcube : r 0 ^ 3 = r 1 ^ 3 + r 2 ^ 3)
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (hsep : ∀ i, x ≠ p i)
    (hmin :
      let murrayUnitLengthCost : ℝ → ℝ := fun s => 3 / 2 * b * Real.pi * s ^ 2
      IsLocalMin (fun y => ∑ i : Fin 3, murrayUnitLengthCost (r i) * dist y (p i)) x) :
    (∑ i : Fin 3, (r i ^ 2) • (‖p i - x‖⁻¹ • (p i - x))) = 0 ∧
    Real.cos (InnerProductGeometry.angle (x - p 0) (p 1 - x)) =
      (r 0 ^ 4 + r 1 ^ 4 - r 2 ^ 4) / (2 * r 0 ^ 2 * r 1 ^ 2) ∧
    Real.cos (InnerProductGeometry.angle (x - p 0) (p 2 - x)) =
      (r 0 ^ 4 + r 2 ^ 4 - r 1 ^ 4) / (2 * r 0 ^ 2 * r 2 ^ 2) ∧
    Real.cos (InnerProductGeometry.angle (p 1 - x) (p 2 - x)) =
      (r 0 ^ 4 - r 1 ^ 4 - r 2 ^ 4) / (2 * r 1 ^ 2 * r 2 ^ 2) ∧
    r 0 ^ 2 < r 1 ^ 2 + r 2 ^ 2 ∧
    |(r 0 ^ 4 + r 1 ^ 4 - r 2 ^ 4) / (2 * r 0 ^ 2 * r 1 ^ 2)| < 1 ∧
    |(r 0 ^ 4 + r 2 ^ 4 - r 1 ^ 4) / (2 * r 0 ^ 2 * r 2 ^ 2)| < 1 ∧
    |(r 0 ^ 4 - r 1 ^ 4 - r 2 ^ 4) / (2 * r 1 ^ 2 * r 2 ^ 2)| < 1

/-! ## Womersley's exact oscillatory arterial blood flow theorem -/

/-- **Womersley's oscillatory flow in a rigid artery, as a statement to prove.** Let
$R, \rho, \mu > 0$ and $A$ be real, let $\nu = \mu/\rho$, let
$i^{3/2} = \dfrac{-1 + i}{\sqrt{2}}$, and let $J_0$ and $J_1$ be the Bessel functions of the
first kind of orders $0$ and $1$. For real $\omega$ let $\alpha = R\sqrt{\omega/\nu}$ (the real
square root, equal to $0$ for a negative argument) and $z = i^{3/2}\alpha$, and let
$$\hat u(r) = \frac{A}{i\omega\rho}\left(1 - \frac{J_0(z\, r/R)}{J_0(z)}\right)$$
for real $r$ and
$$\hat Q = \frac{\pi R^2 A}{i\omega\rho}\left(1 - \frac{2 J_1(z)}{z\, J_0(z)}\right),$$
all depending on $\omega$, where a quotient by $0$ is $0$. Then:
1. $J_0(i^{3/2} s) \ne 0$ for every real $s > 0$;
2. for every $\omega > 0$, the function $u = \hat u$ of real $r$ is continuous on $[0, R]$,
   satisfies $u(R) = 0$ and has derivative $0$ at $r = 0$; for every $r \in (0, R)$, $u$ and
   $u'$ are differentiable at $r$ and
   $u''(r) + \frac{1}{r} u'(r) - \frac{i\omega}{\nu} u(r) = -\frac{A}{\mu}$; (uniqueness) every
   $v : \mathbb{R} \to \mathbb{C}$ continuous on $[0, R]$ with $v(R) = 0$ such that, for every
   $r \in (0, R)$, $v$ and $v'$ are differentiable at $r$ and $v$ satisfies the same equation
   at $r$, equals $u$ on $[0, R]$; and $\int_0^R 2\pi r\, u(r)\,dr = \hat Q$;
3. as $\omega \to 0^+$, $\hat u(r) \to \frac{A}{4\mu}(R^2 - r^2)$ for every $r \in [0, R]$, and
   $\hat Q \to \frac{\pi R^4 A}{8\mu}$.

Source: P. R. Painter, P. Edén and H.-U. Bengtsson, *Pulsatile blood flow, shear force, energy
dissipation and Murray's Law*, Theor. Biol. Med. Model. 3 (2006), 31, section "The rigid tube
model", for the axial velocity and volumetric flow amplitudes in a rigid tube of radius $R$
under the pressure gradient $-\partial_z p = A e^{i\omega t}$, for density $\rho$ and dynamic
viscosity $\mu$ (the paper's $\alpha$ is $\alpha/R$ in the notation here): the equation in 2 is
the amplitude equation displayed after eq. (9), $\hat u$ is eq. (10) with its boundary condition
at $r = R$, and the flow integral in 2 is the display just before eq. (11). The paper attributes
eq. (10) to J. R. Womersley, *Method for the calculation of velocity, rate of flow and viscous
drag in arteries when the pressure gradient is known*, J. Physiol. 127 (1955), 553–563 (not read;
unverified). This credit does not cover 1, the uniqueness part of 2, or 3. -/
theorem_wanted womersley_oscillatory_arterial_flow
    (R A ρ μ : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hμ : 0 < μ) :
    let womersleyNumber : ℝ → ℝ := fun ω => R * Real.sqrt (ω / (μ / ρ))
    let womersleyPhase : ℂ := ((-1 : ℂ) + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)
    let womersleyVelocity : ℝ → ℝ → ℂ := fun ω r =>
      let α : ℂ := ((womersleyNumber ω : ℝ) : ℂ)
      ((A : ℂ) / (Complex.I * (ω : ℂ) * (ρ : ℂ))) *
        (1 - MetaMathlibExt.besselJ 0 (womersleyPhase * α * ((r / R : ℝ) : ℂ)) /
          MetaMathlibExt.besselJ 0 (womersleyPhase * α))
    let womersleyFlow : ℝ → ℂ := fun ω =>
      let α : ℂ := ((womersleyNumber ω : ℝ) : ℂ)
      let z : ℂ := womersleyPhase * α
      (((Real.pi * R ^ 2 * A : ℝ) : ℂ) / (Complex.I * (ω : ℂ) * (ρ : ℂ))) *
        (1 - 2 * MetaMathlibExt.besselJ 1 z / (z * MetaMathlibExt.besselJ 0 z))
    (∀ α : ℝ, 0 < α → MetaMathlibExt.besselJ 0 (womersleyPhase * (α : ℂ)) ≠ 0) ∧
    (∀ ω : ℝ, 0 < ω →
      let u : ℝ → ℂ := fun r => womersleyVelocity ω r
      ContinuousOn u (Set.Icc 0 R) ∧
      u R = 0 ∧
      HasDerivAt u 0 0 ∧
      (∀ r : ℝ, 0 < r → r < R →
        DifferentiableAt ℝ u r ∧
        DifferentiableAt ℝ (deriv u) r ∧
        deriv (deriv u) r + ((1 / r : ℝ) : ℂ) * deriv u r -
          (Complex.I * (ω : ℂ) / ((μ / ρ : ℝ) : ℂ)) * u r = -((A / μ : ℝ) : ℂ)) ∧
      (∀ v : ℝ → ℂ, ContinuousOn v (Set.Icc 0 R) → v R = 0 →
        (∀ r : ℝ, 0 < r → r < R →
          DifferentiableAt ℝ v r ∧
          DifferentiableAt ℝ (deriv v) r ∧
          deriv (deriv v) r + ((1 / r : ℝ) : ℂ) * deriv v r -
            (Complex.I * (ω : ℂ) / ((μ / ρ : ℝ) : ℂ)) * v r = -((A / μ : ℝ) : ℂ)) →
        ∀ r : ℝ, 0 ≤ r → r ≤ R → v r = u r) ∧
      (∫ r in (0 : ℝ)..R, ((2 * Real.pi * r : ℝ) : ℂ) * u r) = womersleyFlow ω) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ R →
      Tendsto (fun ω : ℝ => womersleyVelocity ω r) (𝓝[>] 0)
        (𝓝 (((A / (4 * μ)) * (R ^ 2 - r ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun ω : ℝ => womersleyFlow ω) (𝓝[>] 0)
      (𝓝 (((Real.pi * R ^ 4 * A / (8 * μ) : ℝ) : ℂ)))

end WantedExt.Biology.VascularBranchingPulsatileFlowWanted
