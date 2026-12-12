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

A three-dimensional scroll wave of an excitable reaction–diffusion medium
`∂ₜu = D Δu + F(u)` (a model of cardiac tissue) rotates around a curve, its filament. For an
untwisted filament (zero twist) of small curvature `κ`, with unit tangent `T` (oriented by the
scroll's rotation), principal normal `N` and binormal `B = T × N`, Keener (1988) derived by a
singular-perturbation expansion in `κ`, with solvability conditions against the response functions
(adjoint translational modes) of the two-dimensional spiral wave, the zero-twist filament-motion
law

  `V · N = α κ`, `V · B = β κ`,

where `V` is the filament velocity and the coefficients `α` (the filament tension) and `β` are
inner products of the diffusion matrix `D` with the spiral's translational modes and response
functions. Biktashev, Holden and Zhang (1994) showed that under this law the filament length
`L` evolves by `dL/dt = -α ∫ κ² ds`: for positive tension closed filaments shorten, and scroll
rings shrink and vanish; for negative tension filaments lengthen, the mechanism they proposed
for three-dimensional scroll-wave turbulence (fibrillation).

The law is the definition `SatisfiesKeenerLaw`: the component of the velocity normal to the
filament equals `α K + β (T × K)`, where `K = κ N` is the curvature vector, so `T × K = κ B`; this
form needs no Frenet frame where `κ = 0`. The statements below are its rigorous consequences: the
length law with the tension dichotomy and, through Fenchel's theorem `∫ κ ds ≥ 2π`, the bound
`L(t')² ≤ L(t)² - 8 π² α (t' - t)` on the lifetime of a closed untwisted filament of positive
tension (an equality for circles); and the exact dynamics of a circular untwisted scroll ring of
radius `ρ`, `ρ̇ = -α / ρ` and axial drift `ζ̇ = β / ρ`, so that `ρ² = ρ₀² - 2 α t` and the ring
collapses at time `ρ₀² / (2 α)` when `α > 0`. Keener's full 1988 equations also include twist
terms (`∂w/∂s`), which are not modeled here; the asymptotic derivation of the law from the
reaction–diffusion equation, and the inner-product formula for `α`, are formal asymptotics and
are not stated here.

Sources:
- J. P. Keener, *The dynamics of three-dimensional scroll waves in excitable media*, Physica D
  31 (1988), 269–276.
- V. N. Biktashev, A. V. Holden and H. Zhang, *Tension of organizing filaments of scroll waves*,
  Phil. Trans. R. Soc. Lond. A 347 (1994), 611–630.
- W. Fenchel, *Über Krümmung und Windung geschlossener Raumkurven*, Math. Ann. 101 (1929),
  238–252.
-/

@[expose] public section

namespace WantedExt.Biology.CardiacScrollWaveDynamicsWanted

/-! ## Filament geometry and Keener's law -/

/-- The unit tangent `T = ‖∂ᵤγ‖⁻¹ ∂ᵤγ` at parameter `u` of the filament `γ t : ℝ → ℝ³` at time
`t`, for a time-dependent parametrized curve `γ : ℝ → ℝ → ℝ³`. -/
noncomputable def unitTangent (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖deriv (γ t) u‖⁻¹ • deriv (γ t) u

/-- The curvature vector `K = κ N = ‖∂ᵤγ‖⁻¹ ∂ᵤT`, the derivative of the unit tangent with respect
to arc length, at parameter `u` of the filament `γ t`; its norm is the curvature `κ`. -/
noncomputable def curvatureVector (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖deriv (γ t) u‖⁻¹ • deriv (unitTangent γ t) u

/-- The binormal curvature vector `T × K = κ B`, the cross product of the unit tangent with the
curvature vector, at parameter `u` of the filament `γ t`. -/
noncomputable def binormalCurvatureVector (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp (unitTangent γ t u))
    (WithLp.ofLp (curvatureVector γ t u)))

/-- The velocity `∂ₜγ` of the filament point with parameter `u` at time `t`. -/
noncomputable def filamentVelocity (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  deriv (fun s => γ s u) t

/-- **Keener's filament-motion law for an untwisted filament (zero twist)** with tension `α` and
binormal coefficient `β` at parameter `u` and time `t`: the component of the velocity normal to
the filament, `V - ⟪V, T⟫ T`, equals `α K + β (T × K)`; where `κ > 0` this says `V · N = α κ`
and `V · B = β κ` (Keener 1988). The unit tangent `T` follows the curve parametrization, so `β` is
defined with the filament oriented by the scroll's rotation (reversing the parametrization flips
the sign of `β`). -/
def SatisfiesKeenerLaw (α β : ℝ) (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t u : ℝ) : Prop :=
  filamentVelocity γ t u - inner ℝ (filamentVelocity γ t u) (unitTangent γ t u) •
      unitTangent γ t u =
    α • curvatureVector γ t u + β • binormalCurvatureVector γ t u

/-- The length `∫₀¹ ‖∂ᵤγ‖ du` of the closed filament `γ t`, parametrized with period `1`. -/
noncomputable def filamentLength (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ‖deriv (γ t) u‖

/-! ## Filament tension: shortening, lengthening and collapse -/

/-- **Filament tension law** (Keener 1988; Biktashev, Holden and Zhang 1994; with Fenchel's
theorem). Let `γ : ℝ → ℝ → ℝ³` be `C²` jointly in time and parameter on `(a, b) × ℝ`, and for
every time `t ∈ (a, b)` let `γ t` be a closed curve of period `1` (`Function.Periodic (γ t) 1`)
that is regular (`deriv (γ t) u ≠ 0`) and moves by Keener's law `SatisfiesKeenerLaw α β γ t u`
at every parameter `u`. Write `L = filamentLength γ`. Then:

1. (length law) for every `t ∈ (a, b)`, `L` has derivative
   `-(α * ∫₀¹ ‖curvatureVector γ t u‖ ^ 2 * ‖deriv (γ t) u‖ du)` at `t`, which is
   `-α ∫ κ² ds`; the binormal coefficient `β` does not enter;
2. (positive tension) if `α > 0`, `L` is strictly decreasing on `(a, b)`;
3. (negative tension) if `α < 0`, `L` is strictly increasing on `(a, b)`;
4. (collapse bound) if `α > 0`, then `L t' ^ 2 ≤ L t ^ 2 - 8 * π ^ 2 * α * (t' - t)` for all
   `t ≤ t'` in `(a, b)`;
5. (lengthening bound) if `α < 0`, then `L t ^ 2 - 8 * π ^ 2 * α * (t' - t) ≤ L t' ^ 2` for all
   `t ≤ t'` in `(a, b)`;
6. (finite lifetime) if `α > 0`, then `b - t ≤ L t ^ 2 / (8 * π ^ 2 * α)` for every
   `t ∈ (a, b)`: a closed filament of positive tension cannot persist longer than
   `L² / (8 π² α)`. -/
theorem_wanted filament_tension_length_law
    (α β a b : ℝ) (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ : ContDiffOn ℝ 2 (Function.uncurry γ) (Set.Ioo a b ×ˢ Set.univ))
    (hper : ∀ t ∈ Set.Ioo a b, Function.Periodic (γ t) 1)
    (hreg : ∀ t ∈ Set.Ioo a b, ∀ u : ℝ, deriv (γ t) u ≠ 0)
    (hlaw : ∀ t ∈ Set.Ioo a b, ∀ u : ℝ, SatisfiesKeenerLaw α β γ t u) :
    (∀ t ∈ Set.Ioo a b, HasDerivAt (filamentLength γ)
      (-(α * ∫ u in (0 : ℝ)..1, ‖curvatureVector γ t u‖ ^ 2 * ‖deriv (γ t) u‖)) t) ∧
    (0 < α → StrictAntiOn (filamentLength γ) (Set.Ioo a b)) ∧
    (α < 0 → StrictMonoOn (filamentLength γ) (Set.Ioo a b)) ∧
    (0 < α → ∀ t ∈ Set.Ioo a b, ∀ t' ∈ Set.Ioo a b, t ≤ t' →
      filamentLength γ t' ^ 2 ≤ filamentLength γ t ^ 2 - 8 * Real.pi ^ 2 * α * (t' - t)) ∧
    (α < 0 → ∀ t ∈ Set.Ioo a b, ∀ t' ∈ Set.Ioo a b, t ≤ t' →
      filamentLength γ t ^ 2 - 8 * Real.pi ^ 2 * α * (t' - t) ≤ filamentLength γ t' ^ 2) ∧
    (0 < α → ∀ t ∈ Set.Ioo a b, b - t ≤ filamentLength γ t ^ 2 / (8 * Real.pi ^ 2 * α))

/-! ## Scroll rings -/

/-- The circular scroll-wave ring of radius `ρ t` in the horizontal plane at height `ζ t`,
centered on the vertical axis and parametrized counterclockwise with period `1`:
`(ρ t cos 2πu, ρ t sin 2πu, ζ t)`. -/
noncomputable def scrollRing (ρ ζ : ℝ → ℝ) (t u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ρ t * Real.cos (2 * Real.pi * u), ρ t * Real.sin (2 * Real.pi * u), ζ t]

/-- **Collapse and drift of untwisted scroll rings** (Keener 1988). Let `ρ, ζ : ℝ → ℝ` be
differentiable on `(a, b)` with `ρ > 0` there, and consider the circular untwisted scroll ring
`scrollRing ρ ζ` of radius `ρ t` at height `ζ t`. With its counterclockwise parametrization the
binormal is `+e_z`, so the axial drift `ζ̇ = β / ρ` is along `+z`. Then:

1. (ring equations) the ring moves by Keener's law `SatisfiesKeenerLaw α β` at every time
   `t ∈ (a, b)` and parameter `u` if and only if `ρ` has derivative `-α / ρ t` and `ζ` has
   derivative `β / ρ t` at every `t ∈ (a, b)`;
2. if `ρ` and `ζ` satisfy these ring equations on `(a, b)`, then:
   - (radius and drift laws) for all `t, t' ∈ (a, b)`, `ρ t' ^ 2 = ρ t ^ 2 - 2 * α * (t' - t)`
     and `α * (ζ t' - ζ t) = β * (ρ t - ρ t')`;
   - (collapse) if `α > 0`, `ρ` is strictly decreasing on `(a, b)` and
     `b - t ≤ ρ t ^ 2 / (2 * α)` for every `t ∈ (a, b)`: the ring vanishes no later than time
     `ρ t ^ 2 / (2 * α)` after `t`;
   - (expansion) if `α < 0`, `ρ` is strictly increasing on `(a, b)`. -/
theorem_wanted scroll_ring_collapse_and_drift
    (α β a b : ℝ) (ρ ζ : ℝ → ℝ) (hρ : ∀ t ∈ Set.Ioo a b, 0 < ρ t)
    (hρd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ ρ t)
    (hζd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ ζ t) :
    ((∀ t ∈ Set.Ioo a b, ∀ u : ℝ, SatisfiesKeenerLaw α β (scrollRing ρ ζ) t u) ↔
      ∀ t ∈ Set.Ioo a b, HasDerivAt ρ (-α / ρ t) t ∧ HasDerivAt ζ (β / ρ t) t) ∧
    ((∀ t ∈ Set.Ioo a b, HasDerivAt ρ (-α / ρ t) t ∧ HasDerivAt ζ (β / ρ t) t) →
      (∀ t ∈ Set.Ioo a b, ∀ t' ∈ Set.Ioo a b,
        ρ t' ^ 2 = ρ t ^ 2 - 2 * α * (t' - t) ∧ α * (ζ t' - ζ t) = β * (ρ t - ρ t')) ∧
      (0 < α → StrictAntiOn ρ (Set.Ioo a b) ∧
        ∀ t ∈ Set.Ioo a b, b - t ≤ ρ t ^ 2 / (2 * α)) ∧
      (α < 0 → StrictMonoOn ρ (Set.Ioo a b)))

end WantedExt.Biology.CardiacScrollWaveDynamicsWanted
