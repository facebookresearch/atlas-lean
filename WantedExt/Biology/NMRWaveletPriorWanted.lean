/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Biology.NMRWaveletPriorWanted

open MeasureTheory
open scoped BigOperators ENNReal

/-- The unnormalised joint density in equation (7) of Astle, De Iorio, Richardson and
Stephens, extended by zero outside the positive precision support. The `p` coefficient
indices flatten the wavelet locations and scaling levels; `level` retains the association
with the level-specific hyperparameters `c` and `d`. The linear map `synthesis` represents
`𝒲⁻¹ : ℝᵖ → ℝⁿ`, allowing different coefficient and data dimensions.

Source: "A Bayesian Model of NMR Spectra for the Deconvolution and Quantification of
Metabolites in Complex Biological Mixtures", Section 2, equation (7),
https://doi.org/10.48550/arXiv.1105.2204. -/
noncomputable def priorDensity {p n L : ℕ} (level : Fin p → Fin L)
    (synthesis : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (a b r h : ℝ) (c d : Fin L → ℝ)
    (θ ψ : Fin p → ℝ) (τ : Fin n → ℝ) (lam : ℝ) : ℝ≥0∞ := by
  classical
  exact if 0 < lam ∧ (∀ k, 0 < ψ k) ∧
      (∀ i, τ i ≤ synthesis θ i) ∧ (∀ i, τ i ≤ h) then
    ENNReal.ofReal
      (Real.rpow lam (a + ((p : ℝ) + (n : ℝ)) / 2 - 1) *
        (∏ k, Real.rpow (ψ k) (c (level k) - 1 / 2) *
          Real.exp (-(ψ k * d (level k)) / 2)) *
        Real.exp (-(lam / 2) *
          (b + (∑ k, ψ k * (θ k) ^ 2) + r * ∑ i, (τ i - h) ^ 2)))
  else 0

/-- **Properness of the NMR wavelet prior (Lemma 1).** With positive hyperparameters and
negative threshold `h`, the density in equation (7) has strictly positive, finite total
mass with respect to product Lebesgue measure on `(θ, ψ, τ, λ)`. Dividing by this mass
therefore defines a proper joint prior.

This finite-dimensional formulation applies to any linear synthesis map, in particular
the inverse symlet-6 transform in the source; it does not require `p = n`. The threshold's
source description as slightly below zero is represented by `h < 0`, without a numerical
closeness condition. The squared threshold penalty is the sum of coordinate squares.

Source: W. Astle, M. De Iorio, S. Richardson and D. Stephens, "A Bayesian Model of NMR
Spectra for the Deconvolution and Quantification of Metabolites in Complex Biological
Mixtures", Section 2, equation (7) and Lemma 1,
https://doi.org/10.48550/arXiv.1105.2204. -/
public theorem_wanted priorDensity_normalisable {p n L : ℕ} (level : Fin p → Fin L)
    (synthesis : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (a b r h : ℝ) (c d : Fin L → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hc : ∀ j, 0 < c j) (hd : ∀ j, 0 < d j) (hh : h < 0) :
    let Z := ∫⁻ z : (Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) × ℝ,
      priorDensity level synthesis a b r h c d z.1 z.2.1 z.2.2.1 z.2.2.2 ∂volume
    0 < Z ∧ Z < ⊤

end WantedExt.Biology.NMRWaveletPriorWanted
