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

/-- Integrand of Chandrasekhar's index symbol after the substitution `u = t/(1 - t)`:
`1/((aᵢ² + u) √((a₁² + u)(a₂² + u)(a₃² + u))) · 1/(1 - t)²`. -/
def rocheIntegrand (a₁ a₂ a₃ aᵢ t : ℝ) : ℝ :=
  1 / ((aᵢ ^ 2 + t / (1 - t)) *
    Real.sqrt ((a₁ ^ 2 + t / (1 - t)) * (a₂ ^ 2 + t / (1 - t)) * (a₃ ^ 2 + t / (1 - t)))) *
    (1 / (1 - t) ^ 2)

/-- Index symbol of a homogeneous ellipsoid with semi-axes `a₁, a₂, a₃`:
`Aᵢ = a₁a₂a₃ ∫_0^∞ du / ((aᵢ² + u) Δ(u))`, `Δ(u) = √((a₁² + u)(a₂² + u)(a₃² + u))`,
written over `t ∈ [0, 1]` with `u = t/(1 - t)`; the self-gravity potential inside is
`-πGρ (I₀ - ∑ Aᵢ xᵢ²)`. -/
def rocheIndex (a₁ a₂ a₃ aᵢ : ℝ) : ℝ :=
  a₁ * a₂ * a₃ * ∫ t in (0 : ℝ)..1, rocheIntegrand a₁ a₂ a₃ aᵢ t

/-- Roche ellipsoid condition at tidal parameter `μ = GM/(πGρₛ a³)`: the surface
`x²/a₁² + y²/a₂² + z²/a₃² = 1` is an equipotential of
`πGρₛ (A₁x² + A₂y² + A₃z²) - (GM/(2a³))(3x² - z²)` iff
`(A₁ - 3μ/2) a₁² = A₂ a₂² = (A₃ + μ/2) a₃²`, with `x` toward the primary and `z` along
the orbit normal. -/
def IsRocheEllipsoid (μ a₁ a₂ a₃ : ℝ) : Prop :=
  0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
    (rocheIndex a₁ a₂ a₃ a₁ - 3 * μ / 2) * a₁ ^ 2 = rocheIndex a₁ a₂ a₃ a₂ * a₂ ^ 2 ∧
    rocheIndex a₁ a₂ a₃ a₂ * a₂ ^ 2 = (rocheIndex a₁ a₂ a₃ a₃ + μ / 2) * a₃ ^ 2

/-- **Roche limit tidal-disruption theorem.**
There is a critical value `μ_R ≈ 0.0901` such that a synchronously rotating homogeneous
fluid satellite of density `ρₛ` on a circular orbit of radius `a` about a spherical
primary of mass `M = (4/3)π R_p³ ρ_p` has a Roche ellipsoid equilibrium iff
`GM/(πGρₛa³) ≤ μ_R`, equivalently iff `a ≥ a_R = (4/(3μ_R))^{1/3} R_p (ρ_p/ρₛ)^{1/3}`,
where `(4/(3μ_R))^{1/3} ≈ 2.455`; inside `a_R` no equilibrium exists and the satellite is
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

/-- `J₂` disturbing function `ℛ = -(U + GM/r) = -GM J₂ R² P₂(sin φ) / r³` with
`P₂(x) = (3x² - 1)/2`, for `U = -(GM/r)[1 - J₂ (R/r)² P₂(sin φ)]`. -/
def j2Disturbing (GM J₂ R r sφ : ℝ) : ℝ :=
  -(GM * J₂ * R ^ 2 / r ^ 3) * ((3 * sφ ^ 2 - 1) / 2)

/-- Orbit-averaged `J₂` disturbing function over the mean anomaly, written over the
eccentric anomaly `E` (`d𝓜 = (1 - e cos E) dE`): `r = a(1 - e cos E)`,
`cos f = (cos E - e)/(1 - e cos E)`, `sin f = √(1 - e²) sin E/(1 - e cos E)` and latitude
`sin φ = sin i sin (ω + f)`. It depends only on `(a, e, i, ω)` (axisymmetry removes `Ω`). -/
def j2Averaged (GM J₂ R a e i ω : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ E in (0 : ℝ)..(2 * Real.pi),
    j2Disturbing GM J₂ R (a * (1 - e * Real.cos E))
      (Real.sin i * (Real.sin ω * ((Real.cos E - e) / (1 - e * Real.cos E)) +
        Real.cos ω * (Real.sqrt (1 - e ^ 2) * Real.sin E / (1 - e * Real.cos E)))) *
      (1 - e * Real.cos E)

/-- Mean motion `n = √(GM/a³)`. -/
def meanMotion (GM a : ℝ) : ℝ := Real.sqrt (GM / a ^ 3)

/-- Lagrange's equation for the node: `Ω̇ = (1/(n a² √(1 - e²) sin i)) ∂⟨ℛ⟩/∂i`. -/
def j2NodeRate (GM J₂ R a e i ω : ℝ) : ℝ :=
  deriv (fun x => j2Averaged GM J₂ R a e x ω) i /
    (meanMotion GM a * a ^ 2 * Real.sqrt (1 - e ^ 2) * Real.sin i)

/-- Lagrange's equation for the pericenter:
`ω̇ = √(1 - e²)/(n a² e) ∂⟨ℛ⟩/∂e - cos i/(n a² √(1 - e²) sin i) ∂⟨ℛ⟩/∂i`. -/
def j2PericenterRate (GM J₂ R a e i ω : ℝ) : ℝ :=
  Real.sqrt (1 - e ^ 2) / (meanMotion GM a * a ^ 2 * e) *
      deriv (fun x => j2Averaged GM J₂ R a x i ω) e -
    Real.cos i / (meanMotion GM a * a ^ 2 * Real.sqrt (1 - e ^ 2) * Real.sin i) *
      deriv (fun x => j2Averaged GM J₂ R a e x ω) i

/-- Lagrange's equation for the mean anomaly:
`𝓜̇ = n - (2/(n a)) ∂⟨ℛ⟩/∂a - (1 - e²)/(n a² e) ∂⟨ℛ⟩/∂e`. -/
def j2MeanAnomalyRate (GM J₂ R a e i ω : ℝ) : ℝ :=
  meanMotion GM a - 2 / (meanMotion GM a * a) * deriv (fun x => j2Averaged GM J₂ R x e i ω) a -
    (1 - e ^ 2) / (meanMotion GM a * a ^ 2 * e) * deriv (fun x => j2Averaged GM J₂ R a x i ω) e

/-- **Brouwer–Kozai J₂ nodal regression and critical-inclination theorem.**
For `GM, R > 0`, `a > 0`, `0 < e < 1`, `0 < i < π`, `p = a(1 - e²)`, to first order in
`J₂` the orbit-averaged rates from Lagrange's planetary equations are: `∂⟨ℛ⟩/∂ω = 0`
(so `ė = i̇ = 0`; `ȧ = 0` since `⟨ℛ⟩` is independent of `𝓜`),
`Ω̇ = -(3/2) n J₂ (R/p)² cos i`, `ω̇ = (3/4) n J₂ (R/p)² (5 cos² i - 1)`, and
`𝓜̇ = n + (3/4) n J₂ (R/p)² √(1 - e²) (3 cos² i - 1)`. Hence for `J₂ > 0` the node
regresses for prograde and advances for retrograde orbits, and for `J₂ ≠ 0` the
pericenter is stationary iff `cos² i = 1/5`, i.e. `i = arccos (1/√5)` or
`i = π - arccos (1/√5)` (where `1 - 5 cos² i` becomes a second-order small divisor).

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

/-- Unit orbit normal `n = (0, 0, 1)` in the frame rotating with the orbital node. -/
def orbitNormal : Fin 3 → ℝ := ![0, 0, 1]

/-- Unit precession axis `k = (sin I, 0, cos I)`, at inclination `I` from `n`. -/
def precessionAxis (I : ℝ) : Fin 3 → ℝ := ![Real.sin I, 0, Real.cos I]

/-- Spin field in the frame rotating with the node at rate `g` about `k`:
`ṡ = α (s·n)(s × n) + g (s × k)` (the inertial equation `ṡ = α (s·n)(s × n)` minus the
frame rotation `g k × s`). -/
def cassiniField (α g I : ℝ) (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (α * (s ⬝ᵥ orbitNormal)) • crossProduct s orbitNormal + g • crossProduct s (precessionAxis I)

/-- Rotating-frame Hamiltonian `𝓗(s) = -(α/2)(s·n)² - g (s·k)` on the unit sphere. -/
def cassiniHamiltonian (α g I : ℝ) (s : Fin 3 → ℝ) : ℝ :=
  -(α / 2) * (s ⬝ᵥ orbitNormal) ^ 2 - g * (s ⬝ᵥ precessionAxis I)

/-- Gradient `∇𝓗 = -α (s·n) n - g k`. -/
def cassiniGrad (α g I : ℝ) (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (-(α * (s ⬝ᵥ orbitNormal))) • orbitNormal - g • precessionAxis I

/-- Spin direction at signed obliquity `θ` in the plane of `n` and `k`:
`(sin θ, 0, cos θ)`. -/
def spinAt (θ : ℝ) : Fin 3 → ℝ := ![Real.sin θ, 0, Real.cos θ]

/-- `s` is a strict local extremum of `𝓗` on the unit sphere. -/
def IsStrictSphereExtr (α g I : ℝ) (s : Fin 3 → ℝ) : Prop :=
  ∃ δ > 0,
    (∀ s' : Fin 3 → ℝ, s' ⬝ᵥ s' = 1 → s' ≠ s → dist s' s < δ →
      cassiniHamiltonian α g I s' < cassiniHamiltonian α g I s) ∨
    (∀ s' : Fin 3 → ℝ, s' ⬝ᵥ s' = 1 → s' ≠ s → dist s' s < δ →
      cassiniHamiltonian α g I s < cassiniHamiltonian α g I s')

/-- `s` is a saddle of `𝓗` on the unit sphere: not even a non-strict local extremum. -/
def IsSphereSaddle (α g I : ℝ) (s : Fin 3 → ℝ) : Prop :=
  ¬ ∃ δ > 0,
    (∀ s' : Fin 3 → ℝ, s' ⬝ᵥ s' = 1 → dist s' s < δ →
      cassiniHamiltonian α g I s' ≤ cassiniHamiltonian α g I s) ∨
    (∀ s' : Fin 3 → ℝ, s' ⬝ᵥ s' = 1 → dist s' s < δ →
      cassiniHamiltonian α g I s ≤ cassiniHamiltonian α g I s')

/-- Cassini obliquities: `θ ∈ (-π, π]` with `α sin θ cos θ + g sin (θ - I) = 0`. -/
def cassiniObliquities (α g I : ℝ) : Set ℝ :=
  {θ | θ ∈ Ioc (-Real.pi) Real.pi ∧
    α * Real.sin θ * Real.cos θ + g * Real.sin (θ - I) = 0}

/-- **Colombo–Peale Cassini-state obliquity equilibrium theorem.**
Let `α > 0`, `g ≠ 0`, `0 < I < π/2`. In the frame rotating with the node, the spin
equation is Hamiltonian on the sphere, `ṡ = -(s × ∇𝓗)`, and conserves `𝓗`. Its
equilibria (Cassini states) satisfy:
1. `s`, `n`, `k` are coplanar;
2. `s = (sin θ, 0, cos θ)` is a Cassini state iff `α sin θ cos θ + g sin (θ - I) = 0`;
3. there are exactly four solutions `θ ∈ (-π, π]` if
   `|g/α|^{2/3} (sin^{2/3} I + cos^{2/3} I) < 1` and exactly two if the reverse strict
   inequality holds; with four, three are strict extrema of `𝓗` (Lyapunov stable) and
   one is a saddle; with two, both are strict extrema.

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

/-- Hansen-type coefficient
`H(p, e) = (1/2π) ∫_0^{2π} (a/r)³ cos (2f - 2p𝓜) d𝓜`, written over the eccentric
anomaly: `a/r = 1/(1 - e cos E)`, `𝓜 = E - e sin E`, `d𝓜 = (1 - e cos E) dE`,
`cos f = (cos E - e)/(1 - e cos E)`, `sin f = √(1 - e²) sin E/(1 - e cos E)`. -/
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

/-- Capture into libration: every solution of the averaged equation
`γ̈ + (ω₀²/2) sin 2γ = -a₀ - b γ̇` reaching the separatrix crossing `γ = -π/2` with
energy `γ̇²/2 - (ω₀²/4) cos 2γ` exceeding the separatrix level `ω₀²/4` by `δ`
(`γ̇(0) = √(2δ) > 0`) stays bounded for `t ≥ 0`. -/
def IsCapturedAt (ω₀ a₀ b δ : ℝ) : Prop :=
  ∀ γ w : ℝ → ℝ, γ 0 = -(Real.pi / 2) → w 0 = Real.sqrt (2 * δ) →
    (∀ t, HasDerivAt γ (w t) t) →
    (∀ t, HasDerivAt w (-(ω₀ ^ 2 / 2) * Real.sin (2 * γ t) - a₀ - b * w t) t) →
    ∃ B, ∀ t ≥ 0, |γ t| ≤ B

/-- Fraction of energy offsets `δ ∈ (0, πa₀ + 2bω₀]` (one separatrix passage, i.e. a
uniformly distributed crossing phase) that lead to capture. -/
def captureFraction (ω₀ a₀ b : ℝ) : ℝ :=
  (volume {δ | δ ∈ Ioc 0 (Real.pi * a₀ + 2 * b * ω₀) ∧ IsCapturedAt ω₀ a₀ b δ}).toReal /
    (Real.pi * a₀ + 2 * b * ω₀)

/-- **Goldreich–Peale spin–orbit resonance capture probability theorem.**
For a satellite with `A < B < C`, mean motion `n > 0`, resonance `θ̇ ≈ p n` with `2p` a
positive integer and `H(p, e) > 0`, set `ω₀² = 3 ((B - A)/C) n² H(p, e)`; then
`H(1, e) = 1 - (5/2) e² + O(e⁴)` and `H(3/2, e) = (7/2) e + O(e³)`. For the averaged
equation `γ̈ + (ω₀²/2) sin 2γ = -a₀ - b γ̇` with uniformly distributed separatrix
phase, in the limit `a₀/ω₀² → 0`, `b/ω₀ → 0` with `a₀/(bω₀) = r` fixed, the capture
probability tends to `1` if `π a₀ ≤ 2 b ω₀` and to `2/(1 + π a₀/(2 b ω₀))` otherwise;
with `b = 0` capture has probability zero.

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

/-- Binary state `(ω₁, ω₂, ĥ, a, e)`: spin vectors, unit orbit normal, semi-major axis
and (signed) eccentricity. -/
abbrev TidalState := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ × ℝ

/-- Admissible states: `a > 0`, `e² < 1`, `|ĥ| = 1`. -/
def TidalAdmissible (x : TidalState) : Prop :=
  0 < x.2.2.2.1 ∧ x.2.2.2.2 ^ 2 < 1 ∧ x.2.2.1 ⬝ᵥ x.2.2.1 = 1

/-- Total angular momentum `L = C₁ω₁ + C₂ω₂ + μᵣ √(GMa(1 - e²)) ĥ`,
`M = m₁ + m₂`, `μᵣ = m₁m₂/M`. -/
def tidalAngMom (G m₁ m₂ C₁ C₂ : ℝ) (x : TidalState) : Fin 3 → ℝ :=
  C₁ • x.1 + C₂ • x.2.1 +
    (m₁ * m₂ / (m₁ + m₂) * Real.sqrt (G * (m₁ + m₂) * x.2.2.2.1 * (1 - x.2.2.2.2 ^ 2))) •
      x.2.2.1

/-- Total energy `E = C₁|ω₁|²/2 + C₂|ω₂|²/2 - G m₁ m₂/(2a)`. -/
def tidalEnergy (G m₁ m₂ C₁ C₂ : ℝ) (x : TidalState) : ℝ :=
  C₁ * (x.1 ⬝ᵥ x.1) / 2 + C₂ * (x.2.1 ⬝ᵥ x.2.1) / 2 - G * m₁ * m₂ / (2 * x.2.2.2.1)

/-- Tidal equilibrium: an admissible critical point of `E` on its level set of `L`
(every differentiable admissible curve through `x` along which `L` is constant has
`dE/dt = 0` at `x`). -/
def IsTidalEquilibrium (G m₁ m₂ C₁ C₂ : ℝ) (x : TidalState) : Prop :=
  TidalAdmissible x ∧
    ∀ γ : ℝ → TidalState, γ 0 = x → DifferentiableAt ℝ γ 0 → (∀ t, TidalAdmissible (γ t)) →
      (∀ t, tidalAngMom G m₁ m₂ C₁ C₂ (γ t) = tidalAngMom G m₁ m₂ C₁ C₂ x) →
      deriv (fun t => tidalEnergy G m₁ m₂ C₁ C₂ (γ t)) 0 = 0

/-- Orbital angular momentum constant `h = μᵣ (GM)^{2/3}`, so that the circular orbital
angular momentum is `h n^{-1/3}`. -/
def tidalH (G m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂) * (G * (m₁ + m₂)) ^ ((2 : ℝ) / 3)

/-- **Darwin–Counselman tidal-equilibrium existence and stability theorem.**
For masses `m₁, m₂ > 0`, moments `C₁, C₂ > 0`, `C = C₁ + C₂`:
1. every tidal equilibrium is circular, aligned and synchronous: `e = 0`,
   `ω₁ = ω₂ = n ĥ`, `n = √(GM/a³)`, with `C n + h n^{-1/3} = |L|`;
2. on a level set `L = L₀ ≠ 0` equilibria exist iff
   `|L₀| ≥ L_crit = 4 (C h³/27)^{1/4}`: exactly one at equality, two when strict;
3. an equilibrium is a strict local minimum of `E` on the level set (stable) iff its
   orbital angular momentum exceeds three times its spin angular momentum,
   `h n^{-1/3} > 3 C n`; when `h n^{-1/3} < 3 C n` it is a saddle (neither a local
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
