/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.MaxwellHomogeneousLinearMediumWanted
public import PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves
public import Physlib.SpaceAndTime.Space.CrossProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Transversality, field magnitudes and energy flux of a vacuum plane wave -/

open Filter Set Matrix
open scoped Topology

namespace WantedExt.Physics

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves (fieldEnergyDensity)

/-- **Transversality, field magnitudes and energy flux of a vacuum plane wave.**
Let `ε₀, μ₀ > 0`, `c = 1/√(ε₀μ₀)` and `s ∈ ℝ³` a unit vector. For field values `E, B ∈ ℝ³`,
write the energy density `u = (ε₀/2)|E|² + (1/(2μ₀))|B|²` and the Poynting vector
`S = (1/μ₀) E × B`. Fields `E, B : ℝ³ × ℝ → ℝ³` solve the source-free vacuum Maxwell equations
`∇·E = ∇·B = 0`, `∇×E = -∂ₜB` and `∇×B = ε₀μ₀ ∂ₜE` when `E` and `H = B/μ₀` satisfy
`solvesMaxwell` with permittivity `ε₀`, permeability `μ₀` and conductivity `0` on all of space
and time; this includes that both fields are continuously differentiable. The shared identities
for field values `E, B` are `s·E = s·B = 0`, `|B| = |E|/c`, `E·B = 0`, equality of the electric
and magnetic energy densities `(ε₀/2)|E|²` and `(1/(2μ₀))|B|²`, `u = ε₀|E|²` and `S = c u s`.

1. Let `e, b : ℝ → ℝ³` be continuously differentiable with `e(ξ), b(ξ) → 0` as `ξ → +∞`. If
   `E(x, t) = e(s·x - ct)` and `B(x, t) = b(s·x - ct)` solve the vacuum Maxwell equations, then
   `B = (1/c) s × E` and the shared identities hold at every `x` and `t`.
2. For such profiles without the decay condition, `a = s·e` is a constant scalar and
   `B_c = b - (1/c) s × e` is a constant vector. The magnetic-field relation and the shared
   identities hold for `E - a s` and `B - B_c` at every `x` and `t`. Adding uniform fields
   `E_c, B_c` to a harmonic wave of part 3 increases its mean energy density, at every `x`
   and over every interval `[t₀, t₀ + T]`, by `(ε₀/2)|E_c|² + (1/(2μ₀))|B_c|²`.
3. Let `k > 0`, `δ ∈ ℝ` and `E₀ ∈ ℝ³` with `s·E₀ = 0`, and put `E = E₀ cos(k(s·x - ct) + δ)` and
   define `B = (1/c) s × E`. These fields solve the vacuum Maxwell equations, satisfy the shared
   identities at every `x` and `t`, and are periodic in `t` with period `T = 2π/(kc)`. At every `x`,
   their means over any time interval `[t₀, t₀ + T]` are `⟨u⟩ = (1/2)ε₀|E₀|²` and
   `⟨S⟩ = (1/2)cε₀|E₀|² s`. For `E₀ = 0` both fields vanish, and for `k = 0` they are constant.

Here `s·x` is the coordinate sum `∑ᵢ sᵢ xᵢ`, and a mean over `[t₀, t₀ + T]` is `1/T` times
the integral over that interval.

Source: J. C. Maxwell, *A dynamical theory of the electromagnetic field*, Phil. Trans. R. Soc.
Lond. 155 (1865), 459–512, doi:10.1098/rstl.1865.0008, Part VI, paragraphs (92), (95) and
(100): a plane wave depends on `lx + my + nz - Vt`, its magnetization lies in the plane of the
wave, and only transverse disturbances propagate. D. Tong, *Lectures on Electromagnetism*,
University of Cambridge, https://www.damtp.cam.ac.uk/user/tong/em/em3.pdf, §4.3.1–4.3.2:
Gauss's laws make the longitudinal components constant, and the notes set these constants to
zero; a harmonic wave solves Maxwell's equations when `k·E₀ = k·B₀ = 0` and `B₀ = k̂ × E₀/c`,
with period `2π/ω`. Tong, §4.4: the energy density, the Poynting vector and, for a harmonic
wave, the period means `ε₀E₀²/2` and `c ū k̂`. The sources do not prove part 1 in this form:
for general profiles they show transversality up to the constant fields they set to zero, and
they derive the other identities only for harmonic waves. They also do not prove the constancy
of `B_c` or the identities for `E - a s` and `B - B_c` in part 2, the effect of uniform fields
on the mean energy density, or the cases `E₀ = 0` and `k = 0`. -/
public theorem_wanted vacuumPlaneWave (ε₀ μ₀ : ℝ) (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀)
    (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1) :
    let c : ℝ := 1 / Real.sqrt (ε₀ * μ₀)
    let phase : Space 3 × ℝ → ℝ := fun p => (∑ i, s i * p.1 i) - c * p.2
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun E B => fieldEnergyDensity ε₀ ‖E‖ + fieldEnergyDensity (1 / μ₀) ‖B‖
    let S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun E B => (1 / μ₀) • (E ⨯ₑ₃ B)
    let SolvesVacuum :
        (Space 3 × ℝ → EuclideanSpace ℝ (Fin 3)) → (Space 3 × ℝ → EuclideanSpace ℝ (Fin 3)) →
          Prop :=
      fun E B => MaxwellHomogeneousLinearMedium.solvesMaxwell univ univ ε₀ μ₀ 0 E
        (fun p => (1 / μ₀) • B p)
    let Identities : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Prop :=
      fun E B => inner ℝ s E = 0 ∧ inner ℝ s B = 0 ∧ ‖B‖ = ‖E‖ / c ∧ inner ℝ E B = 0 ∧
        fieldEnergyDensity ε₀ ‖E‖ = fieldEnergyDensity (1 / μ₀) ‖B‖ ∧
        u E B = ε₀ * ‖E‖ ^ 2 ∧ S E B = (c * u E B) • s
    let harmonicE : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → Space 3 × ℝ →
        EuclideanSpace ℝ (Fin 3) :=
      fun k δ E₀ p => Real.cos (k * phase p + δ) • E₀
    let harmonicB : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → Space 3 × ℝ →
        EuclideanSpace ℝ (Fin 3) :=
      fun k δ E₀ p => (1 / c) • (s ⨯ₑ₃ harmonicE k δ E₀ p)
    let period : ℝ → ℝ := fun k => 2 * Real.pi / (k * c)
    (∀ e b : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 e → ContDiff ℝ 1 b →
        Tendsto e atTop (𝓝 0) → Tendsto b atTop (𝓝 0) →
        SolvesVacuum (fun p => e (phase p)) (fun p => b (phase p)) →
        ∀ x t, b (phase (x, t)) = (1 / c) • (s ⨯ₑ₃ e (phase (x, t))) ∧
          Identities (e (phase (x, t))) (b (phase (x, t)))) ∧
    (∀ e b : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 e → ContDiff ℝ 1 b →
        SolvesVacuum (fun p => e (phase p)) (fun p => b (phase p)) →
        ∃ (a : ℝ) (Bc : EuclideanSpace ℝ (Fin 3)),
          (∀ ξ, inner ℝ s (e ξ) = a) ∧ (∀ ξ, b ξ - (1 / c) • (s ⨯ₑ₃ e ξ) = Bc) ∧
          ∀ x t,
            let E := e (phase (x, t)) - a • s
            let B := b (phase (x, t)) - Bc
            B = (1 / c) • (s ⨯ₑ₃ E) ∧ Identities E B) ∧
    (∀ k : ℝ, 0 < k → ∀ (δ : ℝ) (E₀ Ec Bc : EuclideanSpace ℝ (Fin 3)), inner ℝ s E₀ = 0 →
        ∀ (x : Space 3) (t₀ : ℝ),
          1 / period k * (∫ t in t₀..t₀ + period k,
              u (harmonicE k δ E₀ (x, t) + Ec) (harmonicB k δ E₀ (x, t) + Bc)) =
            1 / period k * (∫ t in t₀..t₀ + period k,
              u (harmonicE k δ E₀ (x, t)) (harmonicB k δ E₀ (x, t))) + u Ec Bc) ∧
    (∀ k : ℝ, 0 < k → ∀ (δ : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3)), inner ℝ s E₀ = 0 →
        SolvesVacuum (harmonicE k δ E₀) (harmonicB k δ E₀) ∧
        (∀ x t, Identities (harmonicE k δ E₀ (x, t)) (harmonicB k δ E₀ (x, t))) ∧
        (∀ x, Function.Periodic (fun t => harmonicE k δ E₀ (x, t)) (period k) ∧
          Function.Periodic (fun t => harmonicB k δ E₀ (x, t)) (period k)) ∧
        (∀ (x : Space 3) (t₀ : ℝ),
          1 / period k * (∫ t in t₀..t₀ + period k,
              u (harmonicE k δ E₀ (x, t)) (harmonicB k δ E₀ (x, t))) = ε₀ / 2 * ‖E₀‖ ^ 2 ∧
          (1 / period k) • (∫ t in t₀..t₀ + period k,
              S (harmonicE k δ E₀ (x, t)) (harmonicB k δ E₀ (x, t))) =
            (c * ε₀ / 2 * ‖E₀‖ ^ 2) • s) ∧
        (E₀ = 0 → ∀ x t, harmonicE k δ E₀ (x, t) = 0 ∧ harmonicB k δ E₀ (x, t) = 0)) ∧
    (∀ (δ : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3)), inner ℝ s E₀ = 0 → ∀ x t x' t',
        harmonicE 0 δ E₀ (x, t) = harmonicE 0 δ E₀ (x', t') ∧
          harmonicB 0 δ E₀ (x, t) = harmonicB 0 δ E₀ (x', t'))

end WantedExt.Physics
