/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The Tremaine–Gunn phase-space bound -/

open Set MeasureTheory Real

namespace WantedExt.Physics.Cosmology

/-- **Tremaine–Gunn bound.** Phase space is `ℝ³ × ℝ³` with Lebesgue measure. Neutral fermions
of mass `m` with `g` internal states decouple relativistically at zero chemical potential with
fine-grained density `f₀(x, p) = (g/h³)(e^{|p|c/k_BT} + 1)⁻¹` (any `T > 0`; `|p|` the Euclidean
norm), so `sup f₀ = g/(2h³)`. Collisionless evolution transports `f` by a measure-preserving
flow `Φ` (Liouville; the redshift of momenta keeps this form with `T ∝ 1/a`): `f = f₀ ∘ Φ⁻¹`.
The coarse-grained density over a measurable region `D` of finite positive volume is
`f̄_D = |D|⁻¹ ∫_D f`.

(i) `f̄_D ≤ g/(2h³)` for every such `D`. (ii) If at the centre of a halo the coarse-grained
distribution is Maxwellian with mass density `ρ₀` and one-dimensional dispersion `σ` — its peak
phase-space density `ρ₀ / (m⁴ (2πσ²)^{3/2})` is approached by coarse-grained averages
`f̄_D` — then `ρ₀/(m⁴(2πσ²)^{3/2}) ≤ g/(2h³)`, and for an isothermal core
`ρ₀ = 9σ²/(4πG r_c²)` this gives `m⁴ ≥ 9h³/((2π)^{5/2} g G σ r_c²)`. (iii) For any initial
`f₀` obeying only the Pauli bound `0 ≤ f₀ ≤ g/h³`, `f̄_D ≤ g/h³`.

Source: S. Tremaine and J. E. Gunn, "Dynamical role of light neutral leptons in cosmology",
Phys. Rev. Lett. 42 (1979), 407–410, https://doi.org/10.1103/PhysRevLett.42.407. -/
public theorem_wanted tremaine_gunn_bound (m g hP cL kB T G : ℝ) (hm : 0 < m) (hg : 0 < g)
    (hhP : 0 < hP) (hcL : 0 < cL) (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < G)
    (Φ : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ≃ᵐ ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
    (hΦ : MeasurePreserving Φ volume volume) :
    let f₀ := fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      g / hP ^ 3 / (exp (Real.sqrt (∑ i, z.2 i ^ 2) * cL / (kB * T)) + 1)
    let f := fun z => f₀ (Φ.symm z)
    let avg := fun (F : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ) (D : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ))) =>
      (volume D).toReal⁻¹ * ∫ z in D, F z
    (∀ D, MeasurableSet D → 0 < volume D → volume D < ⊤ → avg f D ≤ g / (2 * hP ^ 3)) ∧
    (∀ ρ₀ σ rc : ℝ, 0 < ρ₀ → 0 < σ → 0 < rc →
      (∀ δ > 0, ∃ D, MeasurableSet D ∧ 0 < volume D ∧ volume D < ⊤ ∧
        ρ₀ / (m ^ 4 * (2 * π * σ ^ 2) ^ ((3 : ℝ) / 2)) - δ ≤ avg f D) →
      ρ₀ / (m ^ 4 * (2 * π * σ ^ 2) ^ ((3 : ℝ) / 2)) ≤ g / (2 * hP ^ 3) ∧
        (ρ₀ = 9 * σ ^ 2 / (4 * π * G * rc ^ 2) →
          9 * hP ^ 3 / ((2 * π) ^ ((5 : ℝ) / 2) * g * G * σ * rc ^ 2) ≤ m ^ 4)) ∧
    ∀ f₁ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ, Measurable f₁ →
      (∀ z, 0 ≤ f₁ z ∧ f₁ z ≤ g / hP ^ 3) →
      ∀ D, MeasurableSet D → 0 < volume D → volume D < ⊤ →
        avg (fun z => f₁ (Φ.symm z)) D ≤ g / hP ^ 3

end WantedExt.Physics.Cosmology
