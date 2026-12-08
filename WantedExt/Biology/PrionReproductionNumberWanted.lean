/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace WantedExt.Biology.PrionReproductionNumberWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Parameters of the multigroup delayed prion model; neuron `0` represents neuron 1.
Both `migration i j` and `interaction i j` are indexed by source `i` and target `j`. -/
structure Params (n : ℕ) where
  production : Fin n → ℝ
  degradation : Fin n → ℝ
  conversion : ℝ
  migration : Matrix (Fin n) (Fin n) ℝ
  interaction : Matrix (Fin n) (Fin n) ℝ
  delay : Fin n → ℝ
  threshold : ℝ
  hillExponent : ℝ

/-- Total outgoing migration and loss rate `α_i = ∑_{j ≠ i} α_{i→j}`. -/
noncomputable def loss {n : ℕ} (p : Params n) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, p.migration i j

/-- Standing parameter conditions: n ≥ 2; K_i, μ_i, d > 0; α_{i→j} ≥ 0 for i ≠ j, with α_i > 0; 0 ≤
κ_ji ≤ 1 for i ≠ j; T_i ≥ 0; y_c > 0; p > 1. -/
structure Admissible {n : ℕ} (p : Params n) : Prop where
  neurons : 2 ≤ n
  production_pos : ∀ i, 0 < p.production i
  degradation_pos : ∀ i, 0 < p.degradation i
  conversion_pos : 0 < p.conversion
  migration_nonneg : ∀ i j, i ≠ j → 0 ≤ p.migration i j
  loss_pos : ∀ i, 0 < loss p i
  interaction_nonneg : ∀ i j, i ≠ j → 0 ≤ p.interaction i j
  interaction_le_one : ∀ i j, i ≠ j → p.interaction i j ≤ 1
  delay_nonneg : ∀ i, 0 ≤ p.delay i
  threshold_pos : 0 < p.threshold
  hillExponent_gt_one : 1 < p.hillExponent

/-- The isolated-neuron reproduction number `R₀ᵢ = d K_i / (μ_i α_i)`. -/
noncomputable def isolatedReproductionNumber {n : ℕ} (p : Params n) (i : Fin n) : ℝ :=
  p.conversion * p.production i / (p.degradation i * loss p i)

/-- New-infection matrix of the linearized misfolded-prion subsystem at the disease-free equilibrium
x_i = K_i/μ_i, y = 0: M_ii = d K_i/μ_i, M_ij = d (K_i/μ_i) κ_ji α_{j→i}. -/
noncomputable def infectionMatrix {n : ℕ} (p : Params n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j = i then p.conversion * (p.production i / p.degradation i)
    else p.conversion * (p.production i / p.degradation i) *
      p.interaction j i * p.migration j i

/-- Removal matrix `V = diag(α_i)`. -/
noncomputable def removalMatrix {n : ℕ} (p : Params n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (loss p)

/-- The page's matrix `F`, whose diagonal is `R₀ᵢ` and whose off-diagonal entry `(i,j)` is
`κ_{ji} α_{j→i} R₀ᵢ`. For positive losses it equals `V⁻¹ M`. -/
noncomputable def reproductionMatrix {n : ℕ} (p : Params n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j = i then isolatedReproductionNumber p i
    else p.interaction j i * p.migration j i * isolatedReproductionNumber p i

/-- **Basic reproduction number of the multigroup delayed prion model.** For `n ≥ 2`
and admissible parameters, `F` is nonnegative and the network reproduction number is
`R₀(M,V) = ρ(F)`, with isolated numbers `R₀ᵢ = d K_i / (μ_i α_i)`.
Here `M` is the new-infection matrix at the disease-free equilibrium `x_i = K_i/μ_i`,
`y_i = 0`, and `V = diag(α_i)`. The existing `R0` uses `M V⁻¹`; the page's matrix is
`F = V⁻¹ M`, which is similar to `M V⁻¹` by the invertible matrix `V`.
For two neurons with `κ₁₂ = κ₂₁ = κ`, this gives
`(R₀₁ + R₀₂ + √((R₀₁ - R₀₂)² + 4κ²α₁α₂R₀₁R₀₂))/2`.
The definition of `loss` gives `α₁ = α₁→₂` and `α₂ = α₂→₁` in this case.

The delays and feedback `β(y) = 1/(1 + (y/y_c)^p)` do not enter these formulas.
The condition `p > 1` retains the model's stated `β'(0) = 0`; the source's broader
`p > 0` does not ensure that identity.

Source: M. Adimy, A. Chekroun, L. Pujo-Menjouet and M. Sensi,
"A multigroup approach to delayed prion production", Discrete and Continuous
Dynamical Systems - B 29 (2024), 2972–2998. https://doi.org/10.3934/dcdsb.2023209
Preprint: arXiv:2307.05524 (2023), Sections 2 and 3.
https://doi.org/10.48550/arXiv.2307.05524 -/
theorem_wanted reproductionNumber_eq_spectralRadius :
    (∀ (n : ℕ) (p : Params n), Admissible p →
      (∀ i j, 0 ≤ reproductionMatrix p i j) ∧
      R0 (infectionMatrix p) (removalMatrix p) =
        (spectralRadius ℂ ((reproductionMatrix p).map (algebraMap ℝ ℂ))).toReal) ∧
    (∀ (p : Params 2), Admissible p → ∀ κ : ℝ,
      p.interaction 0 1 = κ → p.interaction 1 0 = κ →
      R0 (infectionMatrix p) (removalMatrix p) =
        (isolatedReproductionNumber p 0 + isolatedReproductionNumber p 1 +
          Real.sqrt ((isolatedReproductionNumber p 0 - isolatedReproductionNumber p 1) ^ 2 +
            4 * κ ^ 2 * loss p 0 * loss p 1 *
              isolatedReproductionNumber p 0 * isolatedReproductionNumber p 1)) / 2)

end WantedExt.Biology.PrionReproductionNumberWanted
