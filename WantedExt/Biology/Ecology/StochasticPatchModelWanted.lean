/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.StochasticPatchModel

/-!
# Lyapunov exponent classification of stochastic patch models

Statements about the patch models of `Domains.Biology.Ecology.StochasticPatchModel`:

* `deterministic_classification`: Theorem 2.1, the classification of the deterministic model by the
  spectral radius of `D Λ(0)`; the Beverton–Holt and Hassell responses satisfy its hypotheses
  (`bhGrowth_isPatchGrowth` and `hassellGrowth_isPatchGrowth` are proved in the `Domains` module);
* `exists_growthRate`: the metapopulation growth rate of the linearised stochastic model exists;
* `bevertonHolt_classification`, `bevertonHolt_averagedModel`,
  `hassell_classification`, `hassell_averagedModel`: Theorems 2.3 and 2.4: extinction for
  `M < 0`, convergence in distribution to a positive random vector for `M > 0`, and the
  deterministic model with the averaged parameters, which has a unique globally attracting fixed
  point, `0` or positive;
* `growthRate_exists_uniformDispersal`, `growthRate_uniformDispersal`,
  `growthRate_one_ge_mean`: the slow and fast dispersal subsection.

## Corrections of the source

* The threshold of Theorem 2.1 is `λ(D Λ(0)) > 1` (the printed statement compares the spectral
  radius with `0`, which is automatic for a primitive positive matrix).
* The noise-induced change `H = ∑ E N_i(∞) - ∑ N̄_i` of Theorems 2.3 and 2.4 is defined when
  `E r_i`, `E κ_i` and `E N_i(∞)` are finite (the logarithmic moment of Assumption 2.3 does not
  imply that the averaged model exists). The fixed point `N̄` of the averaged model is `0` when
  `λ(D̄ Λ̄(0)) ≤ 1` (Theorem 2.1 ii), which `M > 0` does not exclude when the dispersal and the
  growth rates are correlated; so the statement is about the averaged model alone.
* The inequality `M(1) ≥ (1 / n) ∑ E ln r_i` is strict unless `r_1 = ⋯ = r_n` almost surely, in
  which case both sides are equal.

## Modelling choices

* `M` is in `[-∞, ∞)` (`EReal`): the assumptions of the Beverton–Holt and Hassell models bound
  `E ln⁺` only, and the logarithm of a product of random matrices can have the limit `-∞`.
* The growth rate is for initial vectors that are nonnegative and nonzero (for a signed vector the
  logarithm of the sum is not defined); for the primitive models it does not depend on the vector.
* "Decreasing" and "increasing" in Theorem 2.1 are read as strictly decreasing and strictly
  increasing, as the Beverton–Holt and Hassell responses are; Ivlev's response `r (1 - e^{-b x})`
  that the source lists with them is increasing and zero at `0`, so it does not satisfy them and is
  not stated.
* The source normalises the dispersal matrix by columns in model (1) and Theorem 2.1 (`d i j` is
  the fraction moving from `j` to `i`) but by rows in Assumptions 2.3 and 2.4; Theorem 2.1 is
  stated for either normalisation, and the environment assumptions are as printed (rows).

## References

* A. Hening and S. Sabharwal, *Population size in stochastic multi-patch ecological models*,
  Journal of Mathematical Biology 92 (2026), 43, <https://doi.org/10.1007/s00285-026-02365-7>;
  open copy arXiv:2511.19743v1, whose numbering is used.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.StochasticPatchModelWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open Domains.Biology.Ecology.StochasticPatchModel

variable {n : ℕ}

/-- **Classification of the deterministic patch model** (Theorem 2.1). Let the dispersal matrix `D`
be primitive with column sums `1` (`D i j` is the fraction that moves from the patch `j` to the
patch `i`) or with row sums `1`, and let every `f j` satisfy `IsPatchGrowth`. If the spectral
radius of `D Λ(0)` exceeds `1` there is `N̄ > 0` with `N(t) → N̄` for every `N(0) ∈ ℝ^n_{++}`;
if it is at most `1`, then `N(t) → 0` for every `N(0) ∈ ℝ^n_+`.

Source: Hening–Sabharwal (2026), Theorem 2.1 (with the threshold `1` for `0`, see the module doc).
-/
theorem_wanted deterministic_classification (D : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ → ℝ)
    (hD : D.IsPrimitive) (hnorm : (∀ j, ∑ i, D i j = 1) ∨ ∀ i, ∑ j, D i j = 1)
    (hf : ∀ j, IsPatchGrowth (f j)) :
    (1 < spectralRadiusReal (D * Matrix.diagonal fun j => f j 0) →
      ∃ Nbar : Fin n → ℝ, (∀ i, 0 < Nbar i) ∧ ∀ N₀ : Fin n → ℝ, (∀ i, 0 < N₀ i) →
        Tendsto (fun t : ℕ => (patchStep D f)^[t] N₀) atTop (𝓝 Nbar)) ∧
    (spectralRadiusReal (D * Matrix.diagonal fun j => f j 0) ≤ 1 →
      ∀ N₀ : Fin n → ℝ, (∀ i, 0 ≤ N₀ i) →
        Tendsto (fun t : ℕ => (patchStep D f)^[t] N₀) atTop (𝓝 0))

/-- **Existence of the metapopulation growth rate.** Let `(ξ t)` be i.i.d., `D(ξ 0)` almost surely
primitive, `Λ(0, ξ 0)` almost surely with a strictly positive diagonal and
`E |ln ‖D(ξ 0) Λ(0, ξ 0)‖| < ∞` (Assumption 2.1; the norm is the entrywise `ℓ¹` norm). Then there
is an `M ∈ [-∞, ∞)` such that for every nonnegative nonzero `Ñ(0)` almost surely
`(1 / t) ln (Ñ₁(t) + ⋯ + Ñ_n(t)) → M`.

The growth of the norm of the products of the random matrices, `ln ‖X_{t-1} ⋯ X_0‖`, is the
Furstenberg–Kesten theorem
(`WantedExt.Biology.Ecology.FurstenbergKestenWanted.furstenberg_kesten`); what is stated here is
that the growth of `ln (Ñ₁(t) + ⋯ + Ñ_n(t))` is the same for every nonnegative nonzero initial
vector.

Source: Hening–Sabharwal (2026), Assumption 2.1 and the sentence after it (Benaïm and Schreiber
2009). -/
theorem_wanted exists_growthRate (fit : PatchEnv n → Fin n → ℝ → ℝ)
    (disp : PatchEnv n → Matrix (Fin n) (Fin n) ℝ) (hdisp : Measurable fun e i j => disp e i j)
    (hfit : ∀ j, Measurable fun e => fit e j 0) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → PatchEnv n) (hξ : IsIID μ ξ)
    (hD : ∀ᵐ ω ∂μ, (disp (ξ 0 ω)).IsPrimitive)
    (hΛ : ∀ᵐ ω ∂μ, ∀ j, 0 < fit (ξ 0 ω) j 0)
    (hint : Integrable (fun ω => Real.log
      (matNorm fun i j => disp (ξ 0 ω) i j * fit (ξ 0 ω) j 0)) μ) :
    ∃ M : EReal, ∀ Ñ₀ : Fin n → ℝ, (∀ i, 0 ≤ Ñ₀ i) → Ñ₀ ≠ 0 → HasGrowthRate fit disp μ ξ Ñ₀ M

/-- **Beverton–Holt model with random dispersal** (Theorem 2.3). Under Assumption 2.3 the
metapopulation growth rate `M ∈ [-∞, ∞)` exists; if `M < 0` then almost surely `N(t) → 0` from
every nonnegative initial state; if `M > 0` there is a probability measure `ν`, concentrated on
the vectors with positive coordinates, such that `N(t)` converges in distribution to `ν` from
every positive initial state.

Source: Hening–Sabharwal (2026), Theorem 2.3. -/
theorem_wanted bevertonHolt_classification [NeZero n] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → PatchEnv n)
    (h : IsBHEnvironment μ ξ) :
    ∃ M : EReal, (∀ Ñ₀ : Fin n → ℝ, (∀ i, 0 ≤ Ñ₀ i) → Ñ₀ ≠ 0 →
        HasGrowthRate bhFitness dispersal μ ξ Ñ₀ M) ∧
      (M < 0 → ∀ N₀ : Fin n → ℝ, (∀ i, 0 ≤ N₀ i) →
        ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ => patchTraj bhFitness dispersal ξ N₀ ω t) atTop (𝓝 0)) ∧
      (0 < M → ∃ ν : ProbabilityMeasure (Fin n → ℝ),
        (∀ᵐ x ∂(ν : Measure (Fin n → ℝ)), ∀ i, 0 < x i) ∧
        ∀ N₀ : Fin n → ℝ, (∀ i, 0 < N₀ i) →
          TendstoInDistribution (fun (t : ℕ) ω => patchTraj bhFitness dispersal ξ N₀ ω t) atTop
            (id : (Fin n → ℝ) → (Fin n → ℝ)) (fun _ => μ) (ν : Measure (Fin n → ℝ)))

/-- **The averaged Beverton–Holt model** (Theorem 2.3). Under Assumption 2.3, if `E r_i` and `E κ_i`
are finite for every `i`, the deterministic model with the averaged parameters `(E r, E κ, E d)`
has a unique globally attracting fixed point `N̄ ≥ 0`: every positive initial state converges to
`N̄`, and `N̄` is the only fixed point with positive coordinates. `N̄ = 0` when the spectral
radius of `D̄ Λ̄(0)` is at most `1` and `N̄ > 0` otherwise (Theorem 2.1). With `N(∞)` the
stationary law of `bevertonHolt_classification` and `E N_i(∞)` finite, the noise-induced change
in the expected total size is `H = ∑ E N_i(∞) - ∑ N̄_i`.

Source: Hening–Sabharwal (2026), Theorem 2.3 (with the moment conditions of the module doc). -/
theorem_wanted bevertonHolt_averagedModel [NeZero n] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → PatchEnv n)
    (h : IsBHEnvironment μ ξ) (hr : ∀ i, Integrable (fun ω => (ξ 0 ω).1 i) μ)
    (hκ : ∀ i, Integrable (fun ω => (ξ 0 ω).2.1 i) μ) :
    ∃ Nbar : Fin n → ℝ, (∀ i, 0 ≤ Nbar i) ∧
      (∀ N₀ : Fin n → ℝ, (∀ i, 0 < N₀ i) →
        Tendsto (fun t : ℕ => (envStep bhFitness dispersal (averageEnv μ ξ))^[t] N₀) atTop
          (𝓝 Nbar)) ∧
      ∀ N : Fin n → ℝ, (∀ i, 0 < N i) →
        envStep bhFitness dispersal (averageEnv μ ξ) N = N → N = Nbar

/-- **Hassell model with random dispersal** (Theorem 2.4). Under Assumption 2.4 the conclusions of
`bevertonHolt_classification` hold for the Hassell response.

Source: Hening–Sabharwal (2026), Theorem 2.4. -/
theorem_wanted hassell_classification [NeZero n] (c : ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → PatchEnv n)
    (h : IsHassellEnvironment c μ ξ) :
    ∃ M : EReal, (∀ Ñ₀ : Fin n → ℝ, (∀ i, 0 ≤ Ñ₀ i) → Ñ₀ ≠ 0 →
        HasGrowthRate (hassellFitness c) dispersal μ ξ Ñ₀ M) ∧
      (M < 0 → ∀ N₀ : Fin n → ℝ, (∀ i, 0 ≤ N₀ i) →
        ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ => patchTraj (hassellFitness c) dispersal ξ N₀ ω t) atTop
          (𝓝 0)) ∧
      (0 < M → ∃ ν : ProbabilityMeasure (Fin n → ℝ),
        (∀ᵐ x ∂(ν : Measure (Fin n → ℝ)), ∀ i, 0 < x i) ∧
        ∀ N₀ : Fin n → ℝ, (∀ i, 0 < N₀ i) →
          TendstoInDistribution
            (fun (t : ℕ) ω => patchTraj (hassellFitness c) dispersal ξ N₀ ω t) atTop
            (id : (Fin n → ℝ) → (Fin n → ℝ)) (fun _ => μ) (ν : Measure (Fin n → ℝ)))

/-- **The averaged Hassell model** (Theorem 2.4). Under Assumption 2.4, if `E α_i` and `E K_i` are
finite for every `i`, the deterministic model with the averaged parameters has a unique globally
attracting fixed point `N̄ ≥ 0`, as in `bevertonHolt_averagedModel`; the noise-induced change in the
expected total size is `H = ∑ E N_i(∞) - ∑ N̄_i` when `E N_i(∞)` is finite.

Source: Hening–Sabharwal (2026), Theorem 2.4. -/
theorem_wanted hassell_averagedModel [NeZero n] (c : ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → PatchEnv n)
    (h : IsHassellEnvironment c μ ξ) (hα : ∀ i, Integrable (fun ω => (ξ 0 ω).1 i) μ)
    (hK : ∀ i, Integrable (fun ω => (ξ 0 ω).2.1 i) μ) :
    ∃ Nbar : Fin n → ℝ, (∀ i, 0 ≤ Nbar i) ∧
      (∀ N₀ : Fin n → ℝ, (∀ i, 0 < N₀ i) →
        Tendsto (fun t : ℕ => (envStep (hassellFitness c) dispersal (averageEnv μ ξ))^[t] N₀)
          atTop (𝓝 Nbar)) ∧
      ∀ N : Fin n → ℝ, (∀ i, 0 < N i) →
        envStep (hassellFitness c) dispersal (averageEnv μ ξ) N = N → N = Nbar

/-- **The metapopulation growth rate under uniform dispersal exists.** Let the environment be
i.i.d. with `r i > 0` almost surely and `E ln r_i` finite for every `i`. Then for every dispersed
fraction `η ∈ [0, 1]` the Beverton–Holt model with the dispersal matrix `(1 - η) I + η U_n` has a
metapopulation growth rate `M η` from the initial vector with all coordinates `1`.

Source: Hening–Sabharwal (2026), Section 2.4. -/
theorem_wanted growthRate_exists_uniformDispersal [NeZero n] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → PatchEnv n) (hξ : IsIID μ ξ)
    (hr : ∀ᵐ ω ∂μ, ∀ i, 0 < (ξ 0 ω).1 i)
    (hlog : ∀ i, Integrable (fun ω => Real.log ((ξ 0 ω).1 i)) μ) :
    ∃ M : ℝ → ℝ, ∀ η ∈ Icc (0 : ℝ) 1,
      HasGrowthRate bhFitness (uniformDisp η) μ ξ (fun _ => 1) (M η : EReal)

/-- **Slow and fast dispersal.** In the situation of `growthRate_exists_uniformDispersal`, every
function `M` of the dispersed fraction `η ∈ [0, 1]` with `M η` the metapopulation growth rate is
continuous, with `M 0 = max_i E ln r_i` and `M 1 = E ln ((1 / n) ∑ᵢ r_i)`.

Source: Hening–Sabharwal (2026), Section 2.4. -/
theorem_wanted growthRate_uniformDispersal [NeZero n] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : ℕ → Ω → PatchEnv n) (hξ : IsIID μ ξ)
    (hr : ∀ᵐ ω ∂μ, ∀ i, 0 < (ξ 0 ω).1 i)
    (hlog : ∀ i, Integrable (fun ω => Real.log ((ξ 0 ω).1 i)) μ) (M : ℝ → ℝ)
    (hM : ∀ η ∈ Icc (0 : ℝ) 1,
      HasGrowthRate bhFitness (uniformDisp η) μ ξ (fun _ => 1) (M η : EReal)) :
    ContinuousOn M (Icc 0 1) ∧ M 0 = ⨆ i, ∫ ω, Real.log ((ξ 0 ω).1 i) ∂μ ∧
      M 1 = ∫ ω, Real.log ((n : ℝ)⁻¹ * ∑ i, (ξ 0 ω).1 i) ∂μ

/-- **Jensen's inequality for the fully mixed growth rate.** For positive growth rates `r i` with
`E ln r_i` finite, `E ln ((1 / n) ∑ᵢ r_i) ≥ (1 / n) ∑ᵢ E ln r_i`, with equality if and only if
`r_1 = ⋯ = r_n` almost surely.

Source: Hening–Sabharwal (2026), Section 2.4 (the source prints the inequality as strict, which
fails when the `r i` coincide). -/
theorem_wanted growthRate_one_ge_mean [NeZero n] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Fin n → Ω → ℝ) (hr : ∀ i, Measurable (r i))
    (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 < r i ω) (hlog : ∀ i, Integrable (fun ω => Real.log (r i ω)) μ) :
    (n : ℝ)⁻¹ * ∑ i, ∫ ω, Real.log (r i ω) ∂μ ≤ ∫ ω, Real.log ((n : ℝ)⁻¹ * ∑ i, r i ω) ∂μ ∧
      ((n : ℝ)⁻¹ * ∑ i, ∫ ω, Real.log (r i ω) ∂μ = ∫ ω, Real.log ((n : ℝ)⁻¹ * ∑ i, r i ω) ∂μ ↔
        ∀ᵐ ω ∂μ, ∀ i j, r i ω = r j ω)

end WantedExt.Biology.Ecology.StochasticPatchModelWanted
