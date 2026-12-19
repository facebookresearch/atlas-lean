/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Arnold–Féjoz–Chierchia–Pinzari planetary KAM stability

Heliocentric states of `n` planets are pairs `(r, v)` of positions and velocities relative to the
star, in `(Fin n → ℝ³) × (Fin n → ℝ³)`, with Lebesgue measure.
-/

open MeasureTheory

namespace WantedExt.Physics.CelestialMechanics

open WantedExt.Physics.AstrophysicalFluids

@[expose] public section

/-- The heliocentric equations of motion of the `(1 + n)`-body problem (`G = 1`) with star mass
`1` and planet masses `ε mᵢ`: `ṙᵢ = vᵢ`, `v̇ᵢ = -(1 + εmᵢ) rᵢ/|rᵢ|³ +
∑_{j ≠ i} εmⱼ ((rⱼ - rᵢ)/|rⱼ - rᵢ|³ - rⱼ/|rⱼ|³)`. -/
noncomputable def cmHeliocentricField {n : ℕ} (ε : ℝ) (m : Fin n → ℝ)
    (z : (Fin n → fluidE3) × (Fin n → fluidE3)) : (Fin n → fluidE3) × (Fin n → fluidE3) :=
  (z.2, fun i => (-((1 + ε * m i) / ‖z.1 i‖ ^ 3)) • z.1 i +
    ∑ j : Fin n, if j = i then 0 else (ε * m j) •
      ((‖z.1 j - z.1 i‖ ^ 3)⁻¹ • (z.1 j - z.1 i) - (‖z.1 j‖ ^ 3)⁻¹ • z.1 j))

/-- The osculating Kepler semi-major axis `a = (2/|r| - |v|²/μ)⁻¹` of a relative orbit with
gravitational parameter `μ`. -/
noncomputable def cmKeplerSemiMajor (μ : ℝ) (r v : fluidE3) : ℝ :=
  (2 / ‖r‖ - ‖v‖ ^ 2 / μ)⁻¹

/-- The osculating Kepler eccentricity vector `e = v × (r × v)/μ - r/|r|` of a relative orbit
with gravitational parameter `μ`. -/
noncomputable def cmKeplerEccVector (μ : ℝ) (r v : fluidE3) : fluidE3 :=
  μ⁻¹ • fluidCross v (fluidCross r v) - ‖r‖⁻¹ • r

/-- The region `𝒫(𝒜, η)` of heliocentric states whose osculating semi-major axes
`aᵢ = a(1 + εmᵢ, rᵢ, vᵢ)` lie in `𝒜`, whose eccentricities `|eᵢ|` are below `η`, and whose
mutual inclinations (angles between the orbital angular momenta `rᵢ × vᵢ`) are below `η`. -/
def cmPlanetaryRegion {n : ℕ} (ε : ℝ) (m : Fin n → ℝ) (A : Set (Fin n → ℝ)) (η : ℝ) :
    Set ((Fin n → fluidE3) × (Fin n → fluidE3)) :=
  {z | (fun i => cmKeplerSemiMajor (1 + ε * m i) (z.1 i) (z.2 i)) ∈ A ∧
    (∀ i, ‖cmKeplerEccVector (1 + ε * m i) (z.1 i) (z.2 i)‖ < η) ∧
    ∀ i j, InnerProductGeometry.angle (fluidCross (z.1 i) (z.2 i))
      (fluidCross (z.1 j) (z.2 j)) < η}

/-- The state `z` lies on a `d`-dimensional invariant torus of `cmHeliocentricField ε m`
carrying quasi-periodic motion with Diophantine frequency: there are a continuous map `Φ` from
`ℝᵈ`, `2π`-periodic in each coordinate and injective on `[0, 2π)ᵈ`, a frequency `ω` with
`|k · ω| ≥ γ / (∑ⱼ|kⱼ|)^τ` for all nonzero `k ∈ ℤᵈ` (some `γ, τ > 0`), and a phase `θ₀` with
`Φ θ₀ = z`, such that `t ↦ Φ(θ₀ + tω)` solves the equations of motion. -/
def cmOnKAMTorus {n : ℕ} (d : ℕ) (ε : ℝ) (m : Fin n → ℝ)
    (z : (Fin n → fluidE3) × (Fin n → fluidE3)) : Prop :=
  ∃ (Φ : (Fin d → ℝ) → (Fin n → fluidE3) × (Fin n → fluidE3)) (ω θ₀ : Fin d → ℝ),
    Continuous Φ ∧
    (∀ θ (j : Fin d), Φ (θ + (2 * Real.pi) • Pi.single j 1) = Φ θ) ∧
    (∀ θ ∈ Set.pi Set.univ (fun _ => Set.Ico 0 (2 * Real.pi)),
      ∀ θ' ∈ Set.pi Set.univ (fun _ => Set.Ico 0 (2 * Real.pi)), Φ θ = Φ θ' → θ = θ') ∧
    (∃ γ τ : ℝ, 0 < γ ∧ 0 < τ ∧ ∀ k : Fin d → ℤ, k ≠ 0 →
      γ / (∑ j, |(k j : ℝ)|) ^ τ ≤ |∑ j, (k j : ℝ) * ω j|) ∧
    Φ θ₀ = z ∧
    ∀ t : ℝ, HasDerivAt (fun s => Φ (θ₀ + s • ω))
      (cmHeliocentricField ε m (Φ (θ₀ + t • ω))) t

end

/-- **Planetary KAM stability (Arnold 1963; Féjoz 2004; Chierchia–Pinzari 2011).** Consider the
`(1 + n)`-body problem, `n ≥ 2`, with star mass `1` and planet masses `εm₁, …, εmₙ`, `mᵢ > 0`, in
heliocentric variables (`cmHeliocentricField`), and a compact set `𝒜` of semi-major axes with
`0 < a₁ < ⋯ < aₙ`. There is `η₀ > 0` such that for each `0 < η < η₀` there is `ε₀(η) > 0` with:
for `0 < ε < ε₀`, the region `𝒫(𝒜, η)` (`cmPlanetaryRegion`) contains a set of positive Lebesgue
measure of states lying on `(3n - 1)`-dimensional invariant tori with Diophantine quasi-periodic
motion (`cmOnKAMTorus`). Moreover the relative measure of this set tends to `1`: for every
`δ > 0` there is `η₁ > 0` such that for `0 < η < η₁` and all sufficiently small `ε > 0` the tori
fill at least a fraction `1 - δ` of `𝒫(𝒜, η)`, which has finite measure.

Sources: V. I. Arnold, "Small denominators and problems of stability of motion in classical and
celestial mechanics", Russian Mathematical Surveys 18:6 (1963), 85–191; J. Féjoz, "Démonstration
du 'théorème d'Arnold' sur la stabilité du système planétaire (d'après Herman)", Ergodic Theory
and Dynamical Systems 24 (2004), 1521–1582, doi:10.1017/S0143385704000410; L. Chierchia and
G. Pinzari, "The planetary N-body problem: symplectic foliation, reductions and invariant tori",
Inventiones Mathematicae 186 (2011), 1–77, doi:10.1007/s00222-011-0313-z. -/
public theorem_wanted arnold_fejoz_planetary_kam (n : ℕ) (hn : 2 ≤ n) (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (A : Set (Fin n → ℝ)) (hA : IsCompact A)
    (hAne : A.Nonempty) (hApos : ∀ a ∈ A, 0 < a ⟨0, by omega⟩ ∧ StrictMono a) :
    (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η < η₀ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      ∃ S ⊆ cmPlanetaryRegion ε m A η, 0 < volume S ∧
        ∀ z ∈ S, cmOnKAMTorus (3 * n - 1) ε m z) ∧
    (∀ δ : ℝ, 0 < δ → ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η, 0 < η → η < η₁ → ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ ε, 0 < ε → ε < ε₁ → volume (cmPlanetaryRegion ε m A η) < ⊤ ∧
        ∃ S ⊆ cmPlanetaryRegion ε m A η,
          ENNReal.ofReal (1 - δ) * volume (cmPlanetaryRegion ε m A η) ≤ volume S ∧
          ∀ z ∈ S, cmOnKAMTorus (3 * n - 1) ε m z)

end WantedExt.Physics.CelestialMechanics
