/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Solberg–Høiland local stability criteria -/

namespace WantedExt.Physics.CompactStars

@[expose] public section

/-- Partial derivative `∂f/∂ϖ` in meridional coordinates `(ϖ, z)`. -/
noncomputable def starPartialVarpi (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun r => f (r, q.2)) q.1

/-- Partial derivative `∂f/∂z` in meridional coordinates `(ϖ, z)`. -/
noncomputable def starPartialZ (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun z => f (q.1, z)) q.2

/-- Entropy variable `s = (1/γ) ln (P ρ^{-γ})`. -/
noncomputable def starSHEntropy (γ : ℝ) (P ρ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.log (P q * ρ q ^ (-γ)) / γ

/-- Squared specific angular momentum `j² = ϖ⁴ Ω²`. -/
noncomputable def starSHAngMomSq (Ω : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 ^ 4 * Ω q ^ 2

/-- Local axisymmetric WKB dispersion relation for adiabatic displacements
`ξ ∝ (k_z, -k_ϖ)` (Boussinesq limit): `ω² = ê·Mê` with `ê = (k_z, -k_ϖ)/|k|` and
`M_{ij} = δ_{iϖ} ϖ⁻³ ∂ⱼ j² - ρ⁻¹ ∂ᵢP ∂ⱼs`. -/
noncomputable def starSHFreqSq (γ : ℝ) (P ρ Ω : ℝ × ℝ → ℝ) (q k : ℝ × ℝ) : ℝ :=
  let s := starSHEntropy γ P ρ
  let j2 := starSHAngMomSq Ω
  let Mrr := starPartialVarpi j2 q / q.1 ^ 3 -
    starPartialVarpi P q * starPartialVarpi s q / ρ q
  let Mrz := starPartialZ j2 q / q.1 ^ 3 - starPartialVarpi P q * starPartialZ s q / ρ q
  let Mzr := -(starPartialZ P q * starPartialVarpi s q / ρ q)
  let Mzz := -(starPartialZ P q * starPartialZ s q / ρ q)
  (k.2 ^ 2 * Mrr - k.1 * k.2 * (Mrz + Mzr) + k.1 ^ 2 * Mzz) / (k.1 ^ 2 + k.2 ^ 2)

/-- First Solberg–Høiland quantity `-(1/ρ) ∇P·∇s + ϖ⁻³ ∂j²/∂ϖ`. -/
noncomputable def starSHFirst (γ : ℝ) (P ρ Ω : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(starPartialVarpi P q * starPartialVarpi (starSHEntropy γ P ρ) q +
      starPartialZ P q * starPartialZ (starSHEntropy γ P ρ) q) / ρ q +
    starPartialVarpi (starSHAngMomSq Ω) q / q.1 ^ 3

/-- Second Solberg–Høiland quantity `-∂P/∂z (∂j²/∂ϖ ∂s/∂z - ∂j²/∂z ∂s/∂ϖ)`. -/
noncomputable def starSHSecond (γ : ℝ) (P ρ Ω : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -starPartialZ P q *
    (starPartialVarpi (starSHAngMomSq Ω) q * starPartialZ (starSHEntropy γ P ρ) q -
      starPartialZ (starSHAngMomSq Ω) q * starPartialVarpi (starSHEntropy γ P ρ) q)

end

/-- **Solberg–Høiland criteria.** On an open region `U` of the meridional half-plane `ϖ > 0`, let
`P, ρ > 0`, `Φ` and `Ω` be `C²` and satisfy the stationary axisymmetric equilibrium
`∂_ϖP/ρ = -∂_ϖΦ + Ω²ϖ`, `∂_zP/ρ = -∂_zΦ`. Then at every point of `U`, the local axisymmetric
adiabatic dispersion relation gives `ω² > 0` for every wave vector `k ≠ 0` if and only if both
Solberg–Høiland quantities are positive, and if either is negative a local unstable mode
(`ω² < 0`) exists. Without rotation the first quantity is the Schwarzschild expression
`-(1/ρ)∇P·∇s`; with uniform entropy it is the Rayleigh expression `ϖ⁻³ ∂j²/∂ϖ`.

Sources: S. A. Balbus, "General local stability criteria for stratified, weakly magnetized
rotating systems", Astrophys. J. 453 (1995), 380, <https://doi.org/10.1086/176397>;
J.-L. Tassoul, *Theory of Rotating Stars* (Princeton University Press, 1978). -/
public theorem_wanted solberg_hoiland_criteria (γ : ℝ) (hγ : 1 < γ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hUpos : ∀ q ∈ U, 0 < q.1) (P ρ Φ Ω : ℝ × ℝ → ℝ)
    (hP : ContDiffOn ℝ 2 P U) (hρ : ContDiffOn ℝ 2 ρ U) (hΦ : ContDiffOn ℝ 2 Φ U)
    (hΩ : ContDiffOn ℝ 2 Ω U) (hpos : ∀ q ∈ U, 0 < P q ∧ 0 < ρ q)
    (heqr : ∀ q ∈ U, starPartialVarpi P q / ρ q = -starPartialVarpi Φ q + Ω q ^ 2 * q.1)
    (heqz : ∀ q ∈ U, starPartialZ P q / ρ q = -starPartialZ Φ q) :
    (∀ q ∈ U, ((∀ k : ℝ × ℝ, k ≠ 0 → 0 < starSHFreqSq γ P ρ Ω q k) ↔
      0 < starSHFirst γ P ρ Ω q ∧ 0 < starSHSecond γ P ρ Ω q)) ∧
    (∀ q ∈ U, starSHFirst γ P ρ Ω q < 0 ∨ starSHSecond γ P ρ Ω q < 0 →
      ∃ k : ℝ × ℝ, k ≠ 0 ∧ starSHFreqSq γ P ρ Ω q k < 0) ∧
    ((∀ q ∈ U, Ω q = 0) → ∀ q ∈ U, starSHFirst γ P ρ Ω q =
      -(starPartialVarpi P q * starPartialVarpi (starSHEntropy γ P ρ) q +
        starPartialZ P q * starPartialZ (starSHEntropy γ P ρ) q) / ρ q) ∧
    (∀ s₀ : ℝ, (∀ q, starSHEntropy γ P ρ q = s₀) → ∀ q ∈ U,
      starSHFirst γ P ρ Ω q = starPartialVarpi (starSHAngMomSq Ω) q / q.1 ^ 3)

end WantedExt.Physics.CompactStars
