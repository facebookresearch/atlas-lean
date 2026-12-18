/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Biology.Demography.LifetimeReproductiveOutput

@[expose] public section

namespace WantedExt.Biology.LifetimeReproductiveOutputWanted

open MeasureTheory ProbabilityTheory Domains.Biology.Demography.LifetimeReproductiveOutput
open scoped BigOperators ENNReal Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **Variance, coefficient of variation, Crow's index and skewness of lifetime reproductive
output.** For the same process, the variance of lifetime output from state `j` is
`V = ρ₂ − ρ₁²`; when every mean `ρ₁ j` is nonzero, the coefficient of variation is
`CV = diag(ρ₁)⁻¹ √V`; at a state with nonzero mean, Crow's opportunity for selection is
`I = CV²`; and at a state with positive variance, the skewness is
`(ρ₃ − 3 ρ₂ ρ₁ + 2 ρ₁³) V^(−3/2)`. All are computed from the actual lifetime output.
Here the process has at least one living and at least one dead state (`0 < τ`, `0 < α`), the
column-stochastic transition matrix `P = [U 0; M 1]` has `ρ(U) < 1`, and every reward law out of
a living state has finite moments of every positive order.

Sources: H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive
output", PLoS ONE 6(6) (2011), e20809, Analysis and Proposition 1, Eqs. (10)–(13),
https://doi.org/10.1371/journal.pone.0020809; S. F. van Daalen and H. Caswell,
"Lifetime reproductive output: individual stochasticity, variance, and sensitivity analysis",
Theoretical Ecology 10 (2017), 355–374, Theorem 1, Eqs. (2)–(4), (10)–(24),
https://doi.org/10.1007/s12080-017-0335-2. -/
theorem_wanted lifetime_reproductive_output_statistics
    (τ α : ℕ) (hτ : 0 < τ) (hα : 0 < α)
    (U : Matrix (Fin τ) (Fin τ) ℝ) (M : Matrix (Fin α) (Fin τ) ℝ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α))
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) :
    let ρ := lifetimeMoments μ
    let V := fun j => variance lifetimeOutput (μ j)
    let CV := fun j => Real.sqrt (V j) / ρ 1 j
    let I := fun j => V j / (ρ 1 j) ^ 2
    let Sk := fun j => (∫ ω, (lifetimeOutput ω - ρ 1 j) ^ 3 ∂μ j) /
      Real.rpow (V j) (3 / 2 : ℝ)
    (V = ρ 2 - ρ 1 * ρ 1) ∧
    ((∀ j, ρ 1 j ≠ 0) →
      CV = (Matrix.diagonal (ρ 1))⁻¹.mulVec (fun j => Real.sqrt (V j))) ∧
    (∀ j, ρ 1 j ≠ 0 → I j = CV j * CV j) ∧
    (∀ j, 0 < V j →
      Sk j = (ρ 3 j - 3 * ρ 2 j * ρ 1 j + 2 * (ρ 1 j) ^ 3) *
        Real.rpow (V j) (-3 / 2 : ℝ))

/-- **Mean lifetime reproductive output of a newborn and `R₀`.** For the same process, suppose
all offspring are born in the single stage `newborn`, with nonnegative fecundities `f`, so that
`F = e_newborn fᵀ`, and the mean reward of a transition out of living state `j` is `f j`. Then
`ρ₁ = Nᵀ f`, `ρ₁(newborn) = f · N e_newborn`, and `ρ₁(newborn) = R₀ = ρ(F N)` with
`N = (1 − U)⁻¹`, the basic reproduction number `R0 F (1 − U)` of the next-generation matrix.
Here the process has at least one living and at least one dead state (`0 < τ`, `0 < α`), the
column-stochastic transition matrix `P = [U 0; M 1]` has `ρ(U) < 1`, and every reward law out of
a living state has finite moments of every positive order.

Sources: H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive
output", PLoS ONE 6(6) (2011), e20809, Analysis and Proposition 1, Eqs. (10)–(13),
https://doi.org/10.1371/journal.pone.0020809; S. F. van Daalen and H. Caswell,
"Lifetime reproductive output: individual stochasticity, variance, and sensitivity analysis",
Theoretical Ecology 10 (2017), 355–374, Theorem 1, Eqs. (2)–(4), (10)–(24),
https://doi.org/10.1007/s12080-017-0335-2. -/
theorem_wanted lifetime_reproductive_output_R0
    (τ α : ℕ) (hτ : 0 < τ) (hα : 0 < α)
    (U : Matrix (Fin τ) (Fin τ) ℝ) (M : Matrix (Fin α) (Fin τ) ℝ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α))
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) :
    let R := rewardMoments q
    let N := (1 - U)⁻¹
    let ρ := lifetimeMoments μ
    ∀ (newborn : Fin τ) (f : Fin τ → ℝ) (F : Matrix (Fin τ) (Fin τ) ℝ),
      (∀ j, 0 ≤ f j) → F = Matrix.vecMulVec (Pi.single newborn 1) f →
      R 1 = (fun _ s => Sum.elim f (fun _ => 0) s) →
      ρ 1 = N.transpose.mulVec f ∧
      ρ 1 newborn = dotProduct f (N.mulVec (Pi.single newborn 1)) ∧
      ρ 1 newborn = MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 F (1 - U)

end WantedExt.Biology.LifetimeReproductiveOutputWanted
