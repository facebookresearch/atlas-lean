/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Lieb–Yau relativistic stability of matter and critical nuclear charge -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

open MeasureTheory

/-- Fourier transform `f̂(ξ) = ∫ e^{-2πi x·ξ} f(x) dx` on `ℝ^{3n}`; with this convention `-Δᵢ`
is multiplication by `4π² |ξᵢ|²`. -/
noncomputable def fourierFn {n : ℕ} (f : Positions n → ℂ) (ξ : Positions n) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ i, ∑ a, x i a * ξ i a : ℝ) : ℂ)) * f x

/-- The kinetic form `∑_σ ∫ ∑ᵢ t(|ξᵢ|) |φ̂_σ(ξ)|² dξ` of the Fourier multiplier `t(|ξᵢ|)` per
particle. -/
noncomputable def kineticFormFourier {n q : ℕ} (t : ℝ → ℝ) (φ : SpinWaveFn n q) : ℝ :=
  ∑ σ, ∫ ξ, (∑ i, t (euclidDist (ξ i) 0)) * ‖fourierFn (φ σ) ξ‖ ^ 2

/-- Symbol of the massless kinetic energy `T₀ = c √(-Δ)`: `2π c |ξ|`. -/
noncomputable def masslessSymbol (c : ℝ) (k : ℝ) : ℝ := c * (2 * Real.pi * k)

/-- Symbol of `T = √(-c² Δ + c⁴) - c²`: `√((2π c |ξ|)² + c⁴) - c²`. -/
noncomputable def massiveSymbol (c : ℝ) (k : ℝ) : ℝ :=
  Real.sqrt ((c * (2 * Real.pi * k)) ^ 2 + c ^ 4) - c ^ 2

/-- The relativistic energy form `∑ᵢ ⟨Tᵢ⟩ + ⟨V_c⟩` of `N` electrons and clamped nuclei, with the
full Coulomb energy `V_c` (nuclear repulsion included). -/
noncomputable def relativisticForm {N q K : ℕ} (t : ℝ → ℝ) (Z : Fin K → ℝ)
    (R : Fin K → Fin 3 → ℝ) (φ : SpinWaveFn N q) : ℝ :=
  kineticFormFourier t φ + ∫ p, coulombPotential (fun _ => -1) Z R (nuclearRepulsion Z R) p.2 *
    ‖onConfig φ p‖ ^ 2 ∂configMeasure N q

/-- **Lieb–Yau.** Hartree units, `c = 1 / α`, `q = 2`. (1) For `λ ≥ 0`, the form
`√(-Δ) - λ / |x|` on `L²(ℝ³)` is nonnegative if `λ ≤ 2/π` and unbounded below if `λ > 2/π`.
(2) If `α ≤ 1/94` and `Zₖ α ≤ 2/π` for all `k`, then `H⁰_N ≥ 0` and
`H^rel_N ≥ -N c²` for all `N, K ≥ 1` and distinct positions. (3) If `Zₖ α > 2/π` for some `k`,
then for `N = 1` both `H⁰_1` and `H^rel_1` are unbounded below. Forms are evaluated on smooth
compactly supported (antisymmetric) functions, a form core.

Sources: E. H. Lieb and H.-T. Yau, The stability and instability of relativistic matter, Comm.
Math. Phys. 118 (1988), 177–213, https://doi.org/10.1007/bf01218577; E. H. Lieb and
R. Seiringer, The Stability of Matter in Quantum Mechanics, Cambridge University Press, 2009,
https://doi.org/10.1017/cbo9780511819681. -/
public theorem_wanted liebYau_relativisticStability :
    (∀ lam : ℝ, 0 ≤ lam →
      (lam ≤ 2 / Real.pi → ∀ f : SpinWaveFn 1 1, IsTestFunction f →
        0 ≤ kineticFormFourier (masslessSymbol 1) f -
          lam * ∫ p, ‖onConfig f p‖ ^ 2 / euclidDist (p.2 0) 0 ∂configMeasure 1 1) ∧
      (2 / Real.pi < lam → ∀ B : ℝ, ∃ f : SpinWaveFn 1 1, IsTestFunction f ∧ normSq f = 1 ∧
        kineticFormFourier (masslessSymbol 1) f -
          lam * ∫ p, ‖onConfig f p‖ ^ 2 / euclidDist (p.2 0) 0 ∂configMeasure 1 1 < -B)) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 / 94 → ∀ (N K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ),
      1 ≤ N → 1 ≤ K → (∀ k, 0 < Z k ∧ Z k * α ≤ 2 / Real.pi) → Function.Injective R →
      ∀ φ : SpinWaveFn N 2, electronicAdmissible .fermionic φ →
        0 ≤ relativisticForm (masslessSymbol (1 / α)) Z R φ ∧
        -(N : ℝ) * (1 / α) ^ 2 * normSq φ ≤ relativisticForm (massiveSymbol (1 / α)) Z R φ) ∧
    (∀ α : ℝ, 0 < α → ∀ (K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ), 1 ≤ K →
      (∀ k, 0 < Z k) → Function.Injective R → (∃ k, 2 / Real.pi < Z k * α) → ∀ B : ℝ,
        (∃ φ : SpinWaveFn 1 2, IsTestFunction φ ∧ normSq φ = 1 ∧
          relativisticForm (masslessSymbol (1 / α)) Z R φ < -B) ∧
        (∃ φ : SpinWaveFn 1 2, IsTestFunction φ ∧ normSq φ = 1 ∧
          relativisticForm (massiveSymbol (1 / α)) Z R φ < -B))

end WantedExt.Chemistry.StabilityOfMatter
