/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tidal disruption, spin–orbit and obliquity dynamics

Formal target statements for five theorems on tides and rotation:

1. **Roche limit**: Roche ellipsoids exist iff `GM/(πGρₛa³) ≤ μ_R ≈ 0.0901`, i.e.
   `a ≥ a_R ≈ 2.455 R_p (ρ_p/ρₛ)^{1/3}`.
2. **Brouwer–Kozai**: first-order `J₂` secular rates and the critical inclination
   `arccos (1/√5)`.
3. **Colombo–Peale**: Cassini states, their number (two or four) and stability.
4. **Goldreich–Peale**: spin–orbit resonance capture probability.
5. **Darwin–Counselman**: existence and stability of tidal equilibria of a binary.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set Matrix MeasureTheory

namespace WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted

noncomputable section

/-! ## Roche limit -/

/-- **Roche index integrand.** Integrand of Chandrasekhar's index symbol after the
substitution $u = t/(1 - t)$:
$\frac{1}{(a_i^2 + u)\sqrt{(a_1^2 + u)(a_2^2 + u)(a_3^2 + u)}}\cdot\frac{1}{(1 - t)^2}$. -/
def rocheIntegrand (a₁ a₂ a₃ aᵢ t : ℝ) : ℝ :=
  1 / ((aᵢ ^ 2 + t / (1 - t)) *
    Real.sqrt ((a₁ ^ 2 + t / (1 - t)) * (a₂ ^ 2 + t / (1 - t)) * (a₃ ^ 2 + t / (1 - t)))) *
    (1 / (1 - t) ^ 2)

/-- **Ellipsoid index symbol.** Index symbol of a homogeneous ellipsoid with semi-axes
$a_1, a_2, a_3$: $A_i = a_1 a_2 a_3\int_0^\infty\frac{du}{(a_i^2 + u)\Delta(u)}$, where
$\Delta(u) = \sqrt{(a_1^2 + u)(a_2^2 + u)(a_3^2 + u)}$, written over $t \in [0, 1]$ with
$u = t/(1 - t)$; the self-gravity potential inside is $-\pi G\rho(I_0 - \sum_i A_i x_i^2)$. -/
def rocheIndex (a₁ a₂ a₃ aᵢ : ℝ) : ℝ :=
  a₁ * a₂ * a₃ * ∫ t in (0 : ℝ)..1, rocheIntegrand a₁ a₂ a₃ aᵢ t

/-- **Roche ellipsoid condition.** At tidal parameter $\mu = GM/(\pi G\rho_s a^3)$, the
surface $x^2/a_1^2 + y^2/a_2^2 + z^2/a_3^2 = 1$ is an equipotential of
$\pi G\rho_s(A_1 x^2 + A_2 y^2 + A_3 z^2) - \frac{GM}{2a^3}(3x^2 - z^2)$ iff
$(A_1 - 3\mu/2)a_1^2 = A_2 a_2^2 = (A_3 + \mu/2)a_3^2$, with $x$ toward the primary and $z$
along the orbit normal. -/
def IsRocheEllipsoid (μ a₁ a₂ a₃ : ℝ) : Prop :=
  0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
    (rocheIndex a₁ a₂ a₃ a₁ - 3 * μ / 2) * a₁ ^ 2 = rocheIndex a₁ a₂ a₃ a₂ * a₂ ^ 2 ∧
    rocheIndex a₁ a₂ a₃ a₂ * a₂ ^ 2 = (rocheIndex a₁ a₂ a₃ a₃ + μ / 2) * a₃ ^ 2

/-- **Roche limit tidal-disruption theorem.**
There is a critical value $\mu_R \approx 0.0901$ such that a synchronously rotating
homogeneous fluid satellite of density $\rho_s$ on a circular orbit of radius $a$ about a
spherical primary of mass $M = \frac{4}{3}\pi R_p^3\rho_p$ has a Roche ellipsoid equilibrium
iff $GM/(\pi G\rho_s a^3) \le \mu_R$, equivalently iff
$a \ge a_R = (4/(3\mu_R))^{1/3} R_p(\rho_p/\rho_s)^{1/3}$, where
$(4/(3\mu_R))^{1/3} \approx 2.455$; inside $a_R$ no equilibrium exists and the satellite is
tidally disrupted.

Sources: É. Roche, *La figure d'une masse fluide soumise à l'attraction d'un point
éloigné*, Mémoires de l'Académie des Sciences de Montpellier (1849); C. D. Murray and
S. F. Dermott, *Solar System Dynamics*, Cambridge University Press (1999). -/
public theorem_wanted roche_limit_tidal_disruption_theorem :
    ∃ μR : ℝ, 0.0900 < μR ∧ μR < 0.0902 ∧
      2.453 < (4 / (3 * μR)) ^ ((1 : ℝ) / 3) ∧ (4 / (3 * μR)) ^ ((1 : ℝ) / 3) < 2.456 ∧
      (∀ μ : ℝ, 0 < μ → ((∃ a₁ a₂ a₃ : ℝ, IsRocheEllipsoid μ a₁ a₂ a₃) ↔ μ ≤ μR)) ∧
      ∀ G Rp ρp ρs a : ℝ, 0 < G → 0 < Rp → 0 < ρp → 0 < ρs → 0 < a →
        ((∃ a₁ a₂ a₃ : ℝ, IsRocheEllipsoid
            (G * (4 / 3 * Real.pi * Rp ^ 3 * ρp) / (Real.pi * G * ρs * a ^ 3)) a₁ a₂ a₃) ↔
          (4 / (3 * μR)) ^ ((1 : ℝ) / 3) * Rp * (ρp / ρs) ^ ((1 : ℝ) / 3) ≤ a)

/-! ## Brouwer–Kozai -/

/-- **$J_2$ disturbing function.**
$\mathcal{R} = -(U + GM/r) = -GMJ_2R^2P_2(\sin\varphi)/r^3$ with $P_2(x) = (3x^2 - 1)/2$,
for $U = -\frac{GM}{r}\left[1 - J_2(R/r)^2P_2(\sin\varphi)\right]$. -/
def j2Disturbing (GM J₂ R r sφ : ℝ) : ℝ :=
  -(GM * J₂ * R ^ 2 / r ^ 3) * ((3 * sφ ^ 2 - 1) / 2)

/-- **Orbit-averaged $J_2$ disturbing function.** Average over the mean anomaly,
written over the eccentric anomaly $E$ (with $d\mathcal{M} = (1 - e\cos E)\,dE$):
$r = a(1 - e\cos E)$, $\cos f = (\cos E - e)/(1 - e\cos E)$,
$\sin f = \sqrt{1 - e^2}\sin E/(1 - e\cos E)$ and latitude
$\sin\varphi = \sin i\sin(\omega + f)$. It depends only on $(a, e, i, \omega)$ (axisymmetry
removes $\Omega$). -/
def j2Averaged (GM J₂ R a e i ω : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ E in (0 : ℝ)..(2 * Real.pi),
    j2Disturbing GM J₂ R (a * (1 - e * Real.cos E))
      (Real.sin i * (Real.sin ω * ((Real.cos E - e) / (1 - e * Real.cos E)) +
        Real.cos ω * (Real.sqrt (1 - e ^ 2) * Real.sin E / (1 - e * Real.cos E)))) *
      (1 - e * Real.cos E)

/-- **Mean motion.** $n = \sqrt{GM/a^3}$. -/
def meanMotion (GM a : ℝ) : ℝ := Real.sqrt (GM / a ^ 3)

/-- **Nodal rate.** Lagrange's equation for the node, with
$\bar R = \langle\mathcal{R}\rangle$:
$\dot\Omega = \frac{1}{na^2\sqrt{1 - e^2}\sin i}\partial_i\bar R$. -/
def j2NodeRate (GM J₂ R a e i ω : ℝ) : ℝ :=
  deriv (fun x => j2Averaged GM J₂ R a e x ω) i /
    (meanMotion GM a * a ^ 2 * Real.sqrt (1 - e ^ 2) * Real.sin i)

/-- **Pericenter rate.** Lagrange's equation for the pericenter, with
$\bar R = \langle\mathcal{R}\rangle$ and $\eta = \sqrt{1 - e^2}$:
$\dot\omega = \frac{\eta}{na^2e}\partial_e\bar R - \frac{\cot i}{na^2\eta}\partial_i\bar R$. -/
def j2PericenterRate (GM J₂ R a e i ω : ℝ) : ℝ :=
  Real.sqrt (1 - e ^ 2) / (meanMotion GM a * a ^ 2 * e) *
      deriv (fun x => j2Averaged GM J₂ R a x i ω) e -
    Real.cos i / (meanMotion GM a * a ^ 2 * Real.sqrt (1 - e ^ 2) * Real.sin i) *
      deriv (fun x => j2Averaged GM J₂ R a e x ω) i

/-- **Mean-anomaly rate.** Lagrange's equation for the mean anomaly, with
$\bar R = \langle\mathcal{R}\rangle$:
$\dot{\mathcal{M}} = n - \frac{2}{na}\partial_a\bar R - \frac{1 - e^2}{na^2e}\partial_e\bar R$. -/
def j2MeanAnomalyRate (GM J₂ R a e i ω : ℝ) : ℝ :=
  meanMotion GM a - 2 / (meanMotion GM a * a) * deriv (fun x => j2Averaged GM J₂ R x e i ω) a -
    (1 - e ^ 2) / (meanMotion GM a * a ^ 2 * e) * deriv (fun x => j2Averaged GM J₂ R a x i ω) e

/-- **Brouwer–Kozai $J_2$ nodal regression and critical-inclination theorem.**
For $GM, R > 0$, $a > 0$, $0 < e < 1$, $0 < i < \pi$ and $p = a(1 - e^2)$, to first order
in $J_2$ the orbit-averaged rates from Lagrange's planetary equations are:
$\partial\langle\mathcal{R}\rangle/\partial\omega = 0$ (so $\dot e = \dot i = 0$; $\dot a = 0$
since $\langle\mathcal{R}\rangle$ is independent of $\mathcal{M}$),
$\dot\Omega = -\frac{3}{2}nJ_2(R/p)^2\cos i$,
$\dot\omega = \frac{3}{4}nJ_2(R/p)^2(5\cos^2 i - 1)$, and
$\dot{\mathcal{M}} = n + \frac{3}{4}nJ_2(R/p)^2\sqrt{1 - e^2}(3\cos^2 i - 1)$. Hence for
$J_2 > 0$ the node regresses for prograde and advances for retrograde orbits, and for
$J_2 \ne 0$ the pericenter is stationary iff $\cos^2 i = 1/5$, i.e.
$i = \arccos(1/\sqrt{5})$ or $i = \pi - \arccos(1/\sqrt{5})$ (where $1 - 5\cos^2 i$ becomes
a second-order small divisor).

Sources: D. Brouwer, *Solution of the problem of artificial satellite theory without
drag*, The Astronomical Journal (1959); Y. Kozai, *The motion of a close earth
satellite*, The Astronomical Journal (1959); C. D. Murray and S. F. Dermott,
*Solar System Dynamics* (1999). -/
public theorem_wanted brouwer_kozai_j2_critical_inclination (GM J₂ R a e i ω : ℝ)
    (hGM : 0 < GM) (hR : 0 < R) (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1)
    (hi0 : 0 < i) (hipi : i < Real.pi) :
    deriv (fun x => j2Averaged GM J₂ R a e i x) ω = 0 ∧
    j2NodeRate GM J₂ R a e i ω =
      -(3 / 2) * meanMotion GM a * J₂ * (R / (a * (1 - e ^ 2))) ^ 2 * Real.cos i ∧
    j2PericenterRate GM J₂ R a e i ω =
      3 / 4 * meanMotion GM a * J₂ * (R / (a * (1 - e ^ 2))) ^ 2 *
        (5 * Real.cos i ^ 2 - 1) ∧
    j2MeanAnomalyRate GM J₂ R a e i ω =
      meanMotion GM a + 3 / 4 * meanMotion GM a * J₂ * (R / (a * (1 - e ^ 2))) ^ 2 *
        Real.sqrt (1 - e ^ 2) * (3 * Real.cos i ^ 2 - 1) ∧
    (0 < J₂ → (0 < Real.cos i → j2NodeRate GM J₂ R a e i ω < 0) ∧
      (Real.cos i < 0 → 0 < j2NodeRate GM J₂ R a e i ω)) ∧
    (J₂ ≠ 0 →
      (j2PericenterRate GM J₂ R a e i ω = 0 ↔ Real.cos i ^ 2 = 1 / 5) ∧
      (Real.cos i ^ 2 = 1 / 5 ↔
        i = Real.arccos (1 / Real.sqrt 5) ∨ i = Real.pi - Real.arccos (1 / Real.sqrt 5)))

/-! ## Colombo–Peale Cassini states -/

/-- **Orbit normal.** Unit orbit normal $n = (0, 0, 1)$ in the frame rotating with the
orbital node. -/
def orbitNormal : Fin 3 → ℝ := ![0, 0, 1]

/-- **Precession axis.** Unit precession axis $k = (\sin I, 0, \cos I)$, at inclination
$I$ from $n$. -/
def precessionAxis (I : ℝ) : Fin 3 → ℝ := ![Real.sin I, 0, Real.cos I]

/-- **Cassini spin field.** Spin field in the frame rotating with the node at rate $g$
about $k$: $\dot s = \alpha(s\cdot n)(s\times n) + g(s\times k)$ (the inertial equation
$\dot s = \alpha(s\cdot n)(s\times n)$ minus the frame rotation $g\,k\times s$). -/
def cassiniField (α g I : ℝ) (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (α * (s ⬝ᵥ orbitNormal)) • crossProduct s orbitNormal + g • crossProduct s (precessionAxis I)

/-- **Cassini Hamiltonian.** Rotating-frame Hamiltonian
$\mathcal{H}(s) = -\frac{\alpha}{2}(s\cdot n)^2 - g(s\cdot k)$ on the unit sphere. -/
def cassiniHamiltonian (α g I : ℝ) (s : Fin 3 → ℝ) : ℝ :=
  -(α / 2) * (s ⬝ᵥ orbitNormal) ^ 2 - g * (s ⬝ᵥ precessionAxis I)

/-- **Gradient of the Cassini Hamiltonian.** $\nabla\mathcal{H} = -\alpha(s\cdot n)\,n - g\,k$. -/
def cassiniGrad (α g I : ℝ) (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (-(α * (s ⬝ᵥ orbitNormal))) • orbitNormal - g • precessionAxis I

/-- **Spin direction at a given obliquity.** Spin direction at signed obliquity
$\theta$ in the plane of $n$ and $k$: $(\sin\theta, 0, \cos\theta)$. -/
def spinAt (θ : ℝ) : Fin 3 → ℝ := ![Real.sin θ, 0, Real.cos θ]

/-- **Strict local extremum on the sphere.** $s$ is a strict local extremum of
$\mathcal{H}$ on the unit sphere. -/
def IsStrictSphereExtr (α g I : ℝ) (s : Fin 3 → ℝ) : Prop :=
  ∃ δ > 0,
    (∀ s' : Fin 3 → ℝ, s' ⬝ᵥ s' = 1 → s' ≠ s → dist s' s < δ →
      cassiniHamiltonian α g I s' < cassiniHamiltonian α g I s) ∨
    (∀ s' : Fin 3 → ℝ, s' ⬝ᵥ s' = 1 → s' ≠ s → dist s' s < δ →
      cassiniHamiltonian α g I s < cassiniHamiltonian α g I s')

/-- **Saddle on the sphere.** $s$ is a saddle of $\mathcal{H}$ on the unit sphere: not
even a non-strict local extremum. -/
def IsSphereSaddle (α g I : ℝ) (s : Fin 3 → ℝ) : Prop :=
  ¬ ∃ δ > 0,
    (∀ s' : Fin 3 → ℝ, s' ⬝ᵥ s' = 1 → dist s' s < δ →
      cassiniHamiltonian α g I s' ≤ cassiniHamiltonian α g I s) ∨
    (∀ s' : Fin 3 → ℝ, s' ⬝ᵥ s' = 1 → dist s' s < δ →
      cassiniHamiltonian α g I s ≤ cassiniHamiltonian α g I s')

/-- **Cassini obliquities.** The angles $\theta \in (-\pi, \pi]$ with
$\alpha\sin\theta\cos\theta + g\sin(\theta - I) = 0$. -/
def cassiniObliquities (α g I : ℝ) : Set ℝ :=
  {θ | θ ∈ Ioc (-Real.pi) Real.pi ∧
    α * Real.sin θ * Real.cos θ + g * Real.sin (θ - I) = 0}

/-- **Colombo–Peale Cassini-state obliquity equilibrium theorem.**
Let $\alpha > 0$, $g \ne 0$ and $0 < I < \pi/2$. In the frame rotating with the node, the
spin equation is Hamiltonian on the sphere, $\dot s = -(s\times\nabla\mathcal{H})$, and
conserves $\mathcal{H}$. Its equilibria (Cassini states) satisfy:
1. $s$, $n$, $k$ are coplanar;
2. $s = (\sin\theta, 0, \cos\theta)$ is a Cassini state iff
   $\alpha\sin\theta\cos\theta + g\sin(\theta - I) = 0$;
3. there are exactly four solutions $\theta \in (-\pi, \pi]$ if
   $|g/\alpha|^{2/3}(\sin^{2/3} I + \cos^{2/3} I) < 1$ and exactly two if the reverse
   strict inequality holds; with four, three are strict extrema of $\mathcal{H}$ (Lyapunov
   stable) and one is a saddle; with two, both are strict extrema.

Sources: G. Colombo, *Cassini's second and third laws*, The Astronomical Journal (1966);
S. J. Peale, *Generalized Cassini's laws*, The Astronomical Journal (1969);
S. Tremaine, *Dynamics of Planetary Systems* (2023). -/
public theorem_wanted colombo_peale_cassini_state_obliquity (α g I : ℝ) (hα : 0 < α)
    (hg : g ≠ 0) (hI0 : 0 < I) (hI1 : I < Real.pi / 2) :
    (∀ s, cassiniField α g I s = -crossProduct s (cassiniGrad α g I s)) ∧
    (∀ s : ℝ → Fin 3 → ℝ, (∀ t, HasDerivAt s (cassiniField α g I (s t)) t) →
      ∀ t, cassiniHamiltonian α g I (s t) = cassiniHamiltonian α g I (s 0)) ∧
    (∀ s : Fin 3 → ℝ, s ⬝ᵥ s = 1 → cassiniField α g I s = 0 →
      s ⬝ᵥ crossProduct orbitNormal (precessionAxis I) = 0) ∧
    (∀ θ : ℝ, cassiniField α g I (spinAt θ) = 0 ↔
      α * Real.sin θ * Real.cos θ + g * Real.sin (θ - I) = 0) ∧
    (|g / α| ^ ((2 : ℝ) / 3) *
        (Real.sin I ^ ((2 : ℝ) / 3) + Real.cos I ^ ((2 : ℝ) / 3)) < 1 →
      (cassiniObliquities α g I).ncard = 4 ∧
      (∀ θ ∈ cassiniObliquities α g I,
        IsStrictSphereExtr α g I (spinAt θ) ∨ IsSphereSaddle α g I (spinAt θ)) ∧
      {θ | θ ∈ cassiniObliquities α g I ∧ IsSphereSaddle α g I (spinAt θ)}.ncard = 1) ∧
    (1 < |g / α| ^ ((2 : ℝ) / 3) *
        (Real.sin I ^ ((2 : ℝ) / 3) + Real.cos I ^ ((2 : ℝ) / 3)) →
      (cassiniObliquities α g I).ncard = 2 ∧
      ∀ θ ∈ cassiniObliquities α g I, IsStrictSphereExtr α g I (spinAt θ))

/-! ## Goldreich–Peale spin–orbit capture -/

/-- **Hansen-type coefficient.**
$H(p, e) = \frac{1}{2\pi}\int_0^{2\pi}(a/r)^3\cos(2f - 2p\mathcal{M})\,d\mathcal{M}$, written
over the eccentric anomaly: $a/r = 1/(1 - e\cos E)$, $\mathcal{M} = E - e\sin E$,
$d\mathcal{M} = (1 - e\cos E)\,dE$, $\cos f = (\cos E - e)/(1 - e\cos E)$,
$\sin f = \sqrt{1 - e^2}\sin E/(1 - e\cos E)$. -/
def spinOrbitH (p e : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ E in (0 : ℝ)..(2 * Real.pi),
    (1 / (1 - e * Real.cos E)) ^ 3 *
      ((((Real.cos E - e) / (1 - e * Real.cos E)) ^ 2 -
          (Real.sqrt (1 - e ^ 2) * Real.sin E / (1 - e * Real.cos E)) ^ 2) *
          Real.cos (2 * p * (E - e * Real.sin E)) +
        2 * (Real.sqrt (1 - e ^ 2) * Real.sin E / (1 - e * Real.cos E)) *
          ((Real.cos E - e) / (1 - e * Real.cos E)) *
          Real.sin (2 * p * (E - e * Real.sin E))) *
      (1 - e * Real.cos E)

/-- **Capture into libration.** Every solution of the averaged equation
$\ddot\gamma + \frac{\omega_0^2}{2}\sin 2\gamma = -a_0 - b\dot\gamma$ reaching the separatrix
crossing $\gamma = -\pi/2$ with energy $\dot\gamma^2/2 - \frac{\omega_0^2}{4}\cos 2\gamma$
exceeding the separatrix level $\omega_0^2/4$ by $\delta$ (so $\dot\gamma(0) = \sqrt{2\delta} > 0$)
stays bounded for $t \ge 0$. -/
def IsCapturedAt (ω₀ a₀ b δ : ℝ) : Prop :=
  ∀ γ w : ℝ → ℝ, γ 0 = -(Real.pi / 2) → w 0 = Real.sqrt (2 * δ) →
    (∀ t, HasDerivAt γ (w t) t) →
    (∀ t, HasDerivAt w (-(ω₀ ^ 2 / 2) * Real.sin (2 * γ t) - a₀ - b * w t) t) →
    ∃ B, ∀ t ≥ 0, |γ t| ≤ B

/-- **Capture fraction.** Fraction of energy offsets $\delta \in (0, \pi a_0 + 2b\omega_0]$
(one separatrix passage, i.e. a uniformly distributed crossing phase) that lead to
capture. -/
def captureFraction (ω₀ a₀ b : ℝ) : ℝ :=
  (volume {δ | δ ∈ Ioc 0 (Real.pi * a₀ + 2 * b * ω₀) ∧ IsCapturedAt ω₀ a₀ b δ}).toReal /
    (Real.pi * a₀ + 2 * b * ω₀)

/-- **Goldreich–Peale spin–orbit resonance capture probability theorem.**
For a satellite with $A < B < C$, mean motion $n > 0$, resonance $\dot\theta \approx pn$ with
$2p$ a positive integer and $H(p, e) > 0$, set $\omega_0^2 = 3\frac{B - A}{C}n^2H(p, e)$;
then $H(1, e) = 1 - \frac{5}{2}e^2 + O(e^4)$ and $H(3/2, e) = \frac{7}{2}e + O(e^3)$. For the
averaged equation $\ddot\gamma + \frac{\omega_0^2}{2}\sin 2\gamma = -a_0 - b\dot\gamma$ with
uniformly distributed separatrix phase, in the limit $a_0/\omega_0^2 \to 0$,
$b/\omega_0 \to 0$ with $a_0/(b\omega_0) = r$ fixed, the capture probability tends to $1$ if
$\pi a_0 \le 2b\omega_0$ and to $2/(1 + \pi a_0/(2b\omega_0))$ otherwise; with $b = 0$
capture has probability zero.

Sources: P. Goldreich and S. Peale, *Spin-orbit coupling in the solar system*,
The Astronomical Journal (1966); C. D. Murray and S. F. Dermott, *Solar System
Dynamics* (1999). -/
public theorem_wanted goldreich_peale_spin_orbit_resonance_capture
    (A B C n p e : ℝ) (hAB : A < B) (hBC : B < C) (hA : 0 < A) (hn : 0 < n)
    (hp : ∃ k : ℕ, 0 < k ∧ 2 * p = k) (he : 0 ≤ e ∧ e < 1) (hH : 0 < spinOrbitH p e) :
    (∃ K δ : ℝ, 0 < δ ∧ ∀ x ∈ Ioo 0 δ,
      |spinOrbitH 1 x - (1 - 5 / 2 * x ^ 2)| ≤ K * x ^ 4 ∧
      |spinOrbitH (3 / 2) x - 7 / 2 * x| ≤ K * x ^ 3) ∧
    (∀ r : ℝ, 0 < r →
      Tendsto (fun ε => captureFraction (Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e))
          (ε * Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e) ^ 2)
          (ε * Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e) / r))
        (nhdsWithin 0 (Ioi 0))
        (nhds (if Real.pi * r ≤ 2 then 1 else 2 / (1 + Real.pi * r / 2)))) ∧
    (∀ a₀ : ℝ, 0 < a₀ →
      volume {δ | δ ∈ Ioc 0 (Real.pi * a₀) ∧
        IsCapturedAt (Real.sqrt (3 * ((B - A) / C) * n ^ 2 * spinOrbitH p e)) a₀ 0 δ} = 0)

/-! ## Darwin–Counselman tidal equilibria -/

/-- **Binary tidal state.** Binary state $(\omega_1, \omega_2, \hat h, a, e)$: spin
vectors, unit orbit normal, semi-major axis and (signed) eccentricity. -/
abbrev TidalState := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ × ℝ

/-- **Admissible tidal states.** States with $a > 0$, $e^2 < 1$ and $|\hat h| = 1$. -/
def TidalAdmissible (x : TidalState) : Prop :=
  0 < x.2.2.2.1 ∧ x.2.2.2.2 ^ 2 < 1 ∧ x.2.2.1 ⬝ᵥ x.2.2.1 = 1

/-- **Total angular momentum of the binary.**
$L = C_1\omega_1 + C_2\omega_2 + \mu_r\sqrt{GMa(1 - e^2)}\,\hat h$, where $M = m_1 + m_2$ and
$\mu_r = m_1 m_2/M$. -/
def tidalAngMom (G m₁ m₂ C₁ C₂ : ℝ) (x : TidalState) : Fin 3 → ℝ :=
  C₁ • x.1 + C₂ • x.2.1 +
    (m₁ * m₂ / (m₁ + m₂) * Real.sqrt (G * (m₁ + m₂) * x.2.2.2.1 * (1 - x.2.2.2.2 ^ 2))) •
      x.2.2.1

/-- **Total energy of the binary.**
$E = C_1|\omega_1|^2/2 + C_2|\omega_2|^2/2 - Gm_1m_2/(2a)$. -/
def tidalEnergy (G m₁ m₂ C₁ C₂ : ℝ) (x : TidalState) : ℝ :=
  C₁ * (x.1 ⬝ᵥ x.1) / 2 + C₂ * (x.2.1 ⬝ᵥ x.2.1) / 2 - G * m₁ * m₂ / (2 * x.2.2.2.1)

/-- **Tidal equilibrium.** An admissible critical point of $E$ on its level set of $L$
(every differentiable admissible curve through $x$ along which $L$ is constant has
$dE/dt = 0$ at $x$). -/
def IsTidalEquilibrium (G m₁ m₂ C₁ C₂ : ℝ) (x : TidalState) : Prop :=
  TidalAdmissible x ∧
    ∀ γ : ℝ → TidalState, γ 0 = x → DifferentiableAt ℝ γ 0 → (∀ t, TidalAdmissible (γ t)) →
      (∀ t, tidalAngMom G m₁ m₂ C₁ C₂ (γ t) = tidalAngMom G m₁ m₂ C₁ C₂ x) →
      deriv (fun t => tidalEnergy G m₁ m₂ C₁ C₂ (γ t)) 0 = 0

/-- **Orbital angular momentum constant.** $h = \mu_r(GM)^{2/3}$, so that the circular
orbital angular momentum is $h\,n^{-1/3}$. -/
def tidalH (G m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂) * (G * (m₁ + m₂)) ^ ((2 : ℝ) / 3)

/-- **Darwin–Counselman tidal-equilibrium existence and stability theorem.**
For masses $m_1, m_2 > 0$ and moments $C_1, C_2 > 0$, with $C = C_1 + C_2$:
1. every tidal equilibrium is circular, aligned and synchronous: $e = 0$,
   $\omega_1 = \omega_2 = n\hat h$, $n = \sqrt{GM/a^3}$, with $Cn + hn^{-1/3} = |L|$;
2. on a level set $L = L_0 \ne 0$ equilibria exist iff
   $|L_0| \ge L_{\mathrm{crit}} = 4(Ch^3/27)^{1/4}$: exactly one at equality, two when
   strict;
3. an equilibrium is a strict local minimum of $E$ on the level set (stable) iff its
   orbital angular momentum exceeds three times its spin angular momentum,
   $hn^{-1/3} > 3Cn$; when $hn^{-1/3} < 3Cn$ it is a saddle (neither a local
   minimum nor a local maximum) and unstable.

Sources: G. H. Darwin, Philosophical Transactions of the Royal Society of London (1879);
C. C. Counselman, *Outcomes of tidal evolution*, The Astrophysical Journal (1973);
P. Hut, *Stability of tidal equilibrium*, Astronomy and Astrophysics (1980). -/
public theorem_wanted darwin_counselman_tidal_equilibrium_stability
    (G m₁ m₂ C₁ C₂ : ℝ) (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) :
    (∀ x : TidalState, IsTidalEquilibrium G m₁ m₂ C₁ C₂ x →
      x.2.2.2.2 = 0 ∧
      x.1 = meanMotion (G * (m₁ + m₂)) x.2.2.2.1 • x.2.2.1 ∧
      x.2.1 = meanMotion (G * (m₁ + m₂)) x.2.2.2.1 • x.2.2.1 ∧
      (C₁ + C₂) * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 +
          tidalH G m₁ m₂ * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 ^ (-(1 : ℝ) / 3) =
        Real.sqrt (tidalAngMom G m₁ m₂ C₁ C₂ x ⬝ᵥ tidalAngMom G m₁ m₂ C₁ C₂ x)) ∧
    (∀ L₀ : Fin 3 → ℝ, L₀ ≠ 0 →
      {x | IsTidalEquilibrium G m₁ m₂ C₁ C₂ x ∧ tidalAngMom G m₁ m₂ C₁ C₂ x = L₀}.ncard =
        if Real.sqrt (L₀ ⬝ᵥ L₀) < 4 * ((C₁ + C₂) * tidalH G m₁ m₂ ^ 3 / 27) ^ ((1 : ℝ) / 4)
        then 0
        else if Real.sqrt (L₀ ⬝ᵥ L₀) =
            4 * ((C₁ + C₂) * tidalH G m₁ m₂ ^ 3 / 27) ^ ((1 : ℝ) / 4)
          then 1 else 2) ∧
    (∀ x : TidalState, IsTidalEquilibrium G m₁ m₂ C₁ C₂ x →
      ((∃ δ > 0, ∀ y : TidalState, TidalAdmissible y →
          tidalAngMom G m₁ m₂ C₁ C₂ y = tidalAngMom G m₁ m₂ C₁ C₂ x → y ≠ x →
          dist y x < δ → tidalEnergy G m₁ m₂ C₁ C₂ x < tidalEnergy G m₁ m₂ C₁ C₂ y) ↔
        3 * (C₁ + C₂) * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 <
          tidalH G m₁ m₂ * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 ^ (-(1 : ℝ) / 3)) ∧
      (tidalH G m₁ m₂ * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 ^ (-(1 : ℝ) / 3) <
          3 * (C₁ + C₂) * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 →
        ∀ δ > 0,
          (∃ y : TidalState, TidalAdmissible y ∧
            tidalAngMom G m₁ m₂ C₁ C₂ y = tidalAngMom G m₁ m₂ C₁ C₂ x ∧ dist y x < δ ∧
            tidalEnergy G m₁ m₂ C₁ C₂ y < tidalEnergy G m₁ m₂ C₁ C₂ x) ∧
          (∃ y : TidalState, TidalAdmissible y ∧
            tidalAngMom G m₁ m₂ C₁ C₂ y = tidalAngMom G m₁ m₂ C₁ C₂ x ∧ dist y x < δ ∧
            tidalEnergy G m₁ m₂ C₁ C₂ x < tidalEnergy G m₁ m₂ C₁ C₂ y)))

end

end WantedExt.EarthScience.TidalDisruptionSpinOrbitObliquityWanted
