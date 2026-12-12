/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Hawking radiation from gravitational collapse

The collapse spacetime is spherically symmetric, `g = h_{ab} dyᵃ dyᵇ + r² dΩ²` on an orbit space
`V ⊆ ℝ²`, and the region outside the star is identified with the Schwarzschild region
`{(t, r) : r > R_s(t)}` by a chart `ι`. A field mode `Φ = ϕ(y) Y_{ℓm}(θ, φ)` solves `□_g Φ = 0`
iff `□_h ϕ + (2/r) h^{ab} ∂ₐr ∂ᵦϕ - ℓ(ℓ+1) ϕ / r² = 0`. Radiation fields are
`ψ₊(u) = lim r ϕ` along `t - r_* = u` and `ψ₋(v) = lim r ϕ` along `t + r_* = v` as `r → ∞`,
with the Schwarzschild tortoise coordinate `r_* = r + 2M log(r/(2M) - 1)`. The quantum state is
the static (in-)vacuum, whose one-particle structure is positive frequency in `v` at `𝓘⁻`; the
expected number of quanta in an outgoing mode is the Klein–Gordon norm of the negative-frequency
part at `𝓘⁻` of that mode propagated backwards.
-/

@[expose] public section

open Set Filter Topology Matrix Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The Schwarzschild tortoise coordinate `r_* = r + 2M log(r/(2M) - 1)` for `r > 2M`. -/
def bhSchwarzschildTortoise (M r : ℝ) : ℝ :=
  r + 2 * M * Real.log (r / (2 * M) - 1)

/-- The Regge–Wheeler potential of a massless scalar mode,
`V_ℓ(r) = (1 - 2M/r)(ℓ(ℓ+1)/r² + 2M/r³)`. -/
def bhReggeWheelerPotential (M : ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  (1 - 2 * M / r) * ((ℓ : ℝ) * (ℓ + 1) / r ^ 2 + 2 * M / r ^ 3)

/-- `Γ` is the greybody factor (transmission probability) at frequency `ω > 0`: there is a
solution `ψ(r_*)` of `-ψ'' + V_ℓ ψ = ω² ψ` on `ℝ` (with `V_ℓ` evaluated at the `r > 2M` with
tortoise coordinate `r_*`) and `R, T ∈ ℂ` with `ψ - (e^{-iωr_*} + R e^{iωr_*}) → 0` as
`r_* → ∞`, `ψ - T e^{-iωr_*} → 0` as `r_* → -∞`, and `Γ = |T|²`. -/
def bhIsGreybodyFactor (M : ℝ) (ℓ : ℕ) (freq Γ : ℝ) : Prop :=
  ∃ (ψ : ℝ → ℂ) (Rc T : ℂ) (rr : ℝ → ℝ),
    (∀ s, 2 * M < rr s ∧ bhSchwarzschildTortoise M (rr s) = s) ∧
    (∀ s, HasDerivAt (deriv ψ)
      (((bhReggeWheelerPotential M ℓ (rr s) - freq ^ 2 : ℝ) : ℂ) * ψ s) s) ∧
    ContDiff ℝ 2 ψ ∧
    Tendsto (fun s => ψ s - (Complex.exp (-Complex.I * freq * s) +
      Rc * Complex.exp (Complex.I * freq * s))) atTop (𝓝 0) ∧
    Tendsto (fun s => ψ s - T * Complex.exp (-Complex.I * freq * s)) atBot (𝓝 0) ∧
    Γ = Complex.normSq T

/-- The reduced wave operator of a mode `Φ = ϕ Y_{ℓm}` on the warped metric with orbit metric
`h` and area radius `r`: `□_h ϕ + (2/r) h^{ab} ∂ₐr ∂ᵦϕ - ℓ(ℓ+1) ϕ / r²`, applied to the real
and imaginary parts of a complex `ϕ`. -/
def bhReducedWaveOp (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (r : (Fin 2 → ℝ) → ℝ)
    (ℓ : ℕ) (ϕ : (Fin 2 → ℝ) → ℂ) (y : Fin 2 → ℝ) : ℂ :=
  let op : ((Fin 2 → ℝ) → ℝ) → ℝ := fun f => bhWaveOp h f y +
    2 / r y * bhMetricPair (h y)⁻¹ (bhGrad r y) (bhGrad f y) - (ℓ : ℝ) * (ℓ + 1) * f y / r y ^ 2
  ⟨op (fun z => (ϕ z).re), op (fun z => (ϕ z).im)⟩

/-- **Hawking radiation (Hawking 1975; Fredenhagen–Haag 1990).** Let `M > 0` and let the
spherically symmetric collapse spacetime have orbit metric `h`, area radius `r` on `V`, with the
exterior of the star identified by `ι` with the Schwarzschild region `{r > R_s(t)}`, where the
stellar radius `R_s` is constant for `t ≤ t₀` (static past), decreases to `2M`, and the star
crosses `r = 2M` at advanced time `v_H`; the horizon surface gravity is `κ = 1/(4M)`. Fix
`ℓ`, a smooth profile `ŵ` supported in a compact subset of `(0, ∞)` normalized by
`4π ∫ ω |ŵ(ω)|² dω = 1`, and the outgoing positive-frequency packet
`P_{u₀}(u) = ∫ ŵ(ω) e^{-iω(u - u₀)} dω` at `𝓘⁺`. For each `u₀` let `ϕ_{u₀}` be a smooth mode
solution whose radiation field at `𝓘⁺` is `P_{u₀}`, with no flux through the future horizon,
and with radiation field `F_{u₀}` at `𝓘⁻`; let `F̃(ω) = (2π)⁻¹ ∫ F(v) e^{iωv} dv`. The expected
number of quanta of the static in-vacuum in the packet is `N(u₀) = 4π ∫_0^∞ ω |F̃_{u₀}(-ω)|² dω`.
Then `N(u₀) → 4π ∫ ω |ŵ(ω)|² Γ_ℓ(ω) / (e^{2πω/κ} - 1) dω` as `u₀ → ∞`, with `Γ_ℓ` the greybody
factor of the Regge–Wheeler barrier: in the narrow-band limit a thermal flux at
`T_H = κ/(2π) = 1/(8πM)` filtered by `Γ_ℓ`, independent of the details of the collapse. The
state-independence for general Hadamard states (Fredenhagen–Haag) is not part of this module.

Sources: S. W. Hawking, Particle creation by black holes, Comm. Math. Phys. 43 (1975),
199–220; K. Fredenhagen and R. Haag, On the derivation of Hawking radiation associated with the
formation of a black hole, Comm. Math. Phys. 127 (1990), 273–284. -/
public theorem_wanted hawking_radiation_collapse (M : ℝ) (hM : 0 < M)
    (V : Set (Fin 2 → ℝ)) (hV : IsOpen V) (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (r : (Fin 2 → ℝ) → ℝ) (hh : ∀ a b, ContDiffOn ℝ ∞ (fun y => h y a b) V)
    (hdet : ∀ y ∈ V, (h y).det < 0) (hr : ContDiffOn ℝ ∞ r V) (hrpos : ∀ y ∈ V, 0 < r y)
    (Rs : ℝ → ℝ) (t₀ vH : ℝ) (hRs : ContDiff ℝ ∞ Rs) (hRs2 : ∀ t, 2 * M < Rs t)
    (hstatic : ∀ t ≤ t₀, Rs t = Rs t₀) (hRsmono : Antitone Rs)
    (hRslim : Tendsto Rs atTop (𝓝 (2 * M)))
    (hvH : Tendsto (fun t => t + bhSchwarzschildTortoise M (Rs t)) atTop (𝓝 vH))
    (ι : (Fin 2 → ℝ) → Fin 2 → ℝ) (hιs : ∀ i, ContDiffOn ℝ ∞ (fun z => ι z i) {z | Rs (z 0) < z 1})
    (hιinj : InjOn ι {z | Rs (z 0) < z 1}) (hιV : ∀ z, Rs (z 0) < z 1 → ι z ∈ V)
    (hιr : ∀ z, Rs (z 0) < z 1 → r (ι z) = z 1)
    (hιh : ∀ z, Rs (z 0) < z 1 → (bhJacobian ι z)ᵀ * h (ι z) * bhJacobian ι z =
      !![-(1 - 2 * M / z 1), 0; 0, (1 - 2 * M / z 1)⁻¹])
    (ℓ : ℕ) (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    (hwsupp : ∃ a b, 0 < a ∧ a < b ∧ ∀ freq ∉ Icc a b, w freq = 0)
    (hwnorm : 4 * π * ∫ freq in Ioi (0 : ℝ), freq * Complex.normSq (w freq) = 1)
    (ϕ : ℝ → (Fin 2 → ℝ) → ℂ) (F : ℝ → ℝ → ℂ)
    (hϕ : ∀ u₀, ContDiffOn ℝ ∞ (ϕ u₀) V ∧ ∀ y ∈ V, bhReducedWaveOp h r ℓ (ϕ u₀) y = 0)
    (hcentre : ∀ u₀, ∀ y ∈ frontier V, r y = 0 ∧
      Tendsto (fun z => (r z : ℂ) * ϕ u₀ z) (𝓝[V] y) (𝓝 0))
    (hGH : ∃ τ : (Fin 4 → ℝ) → Fin 4 → ℝ,
      (∀ x : Fin 4 → ℝ, ![x 0, x 1] ∈ V → x 2 ∈ Ioo 0 π →
        bhMetricPair (bhSphericalMetric h r x) (τ x) (τ x) < 0) ∧
      ∃ S, bhIsCauchySurfaceIn (bhSphericalMetric h r) τ
        {x : Fin 4 → ℝ | ![x 0, x 1] ∈ V ∧ x 2 ∈ Ioo 0 π} S)
    (hscri : ∀ u₀ u, Tendsto
      (fun s : ℝ => (s : ℂ) * ϕ u₀ (ι ![u + bhSchwarzschildTortoise M s, s]))
      atTop (𝓝 (∫ freq, w freq * Complex.exp (-Complex.I * freq * (u - u₀)))))
    (hhor : ∀ u₀, ∀ v > vH, Tendsto (fun s : ℝ => ϕ u₀ (ι ![v - bhSchwarzschildTortoise M s, s]))
      (𝓝[>] (2 * M)) (𝓝 0))
    (hscriminus : ∀ u₀ v, Tendsto
      (fun s : ℝ => (s : ℂ) * ϕ u₀ (ι ![v - bhSchwarzschildTortoise M s, s]))
      atTop (𝓝 (F u₀ v)))
    (Γ : ℝ → ℝ) (hΓ : ∀ freq > 0, bhIsGreybodyFactor M ℓ freq (Γ freq)) :
    let κ : ℝ := 1 / (4 * M)
    let Fhat : ℝ → ℝ → ℂ := fun u₀ freq =>
      (2 * π)⁻¹ * ∫ v, F u₀ v * Complex.exp (Complex.I * freq * v)
    Tendsto (fun u₀ => 4 * π * ∫ freq in Ioi (0 : ℝ), freq * Complex.normSq (Fhat u₀ (-freq))) atTop
      (𝓝 (4 * π * ∫ freq in Ioi (0 : ℝ),
        freq * Complex.normSq (w freq) * Γ freq / (Real.exp (2 * π * freq / κ) - 1)))

end WantedExt.Physics.BlackHoles
