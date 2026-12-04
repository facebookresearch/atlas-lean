/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ScVI

/-! # Checks for the zero-inflated negative binomial likelihood of the scVI model -/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.ScVI.Tests

open MeasureTheory ProbabilityTheory
open scoped unitInterval

private theorem gamma_two : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num

/-- The inflation probability `1/4`. -/
def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

-- With inflation `1/4`, size `θ = 1`, frequency `ρ = 1` and scaling factor `ℓ = 1` (so `μ = 1`
-- and `θ / (θ + μ) = 1/2`), an observed zero has probability `1/4 + 3/4 · 1/2 = 5/8`; without the
-- inflation it would be `1/2`. The scaling factor is exercised at `ℓ = 2` and `ℓ = 4` below.
example : (geneLatentLaw quarter 1 1 1).real (observe ⁻¹' {0}) = 5 / 8 := by
  rw [geneLatentLaw_real_observe_zero _ one_pos one_pos zero_le_one]
  norm_num [quarter]

-- Same parameters: `P(x = 1) = 3/4 · Γ(2) / (Γ(1) 1!) · 1/2 · 1/2 = 3/16`.
example : (geneLatentLaw quarter 1 1 1).real (observe ⁻¹' {1}) = 3 / 16 := by
  rw [geneLatentLaw_real_observe_of_ne_zero _ one_pos one_pos zero_le_one one_ne_zero]
  norm_num [quarter, gamma_two]

-- Same parameters: the observed zero is an inflation zero with probability
-- `(1/4) / (5/8) = 2/5`.
example : (geneLatentLaw quarter 1 1 1)[|observe ⁻¹' {0}].real {ω | ω.1 = true} = 2 / 5 := by
  rw [geneLatentLaw_cond_inflation _ one_pos one_pos zero_le_one]
  norm_num [quarter]

-- Shape `θ = 2` and mean `ρ = 1/2` (rate `4`) with `ℓ = 2`: the negative binomial component
-- has mean `ℓ ρ = 1` and variance `1 + 1² / 2 = 3/2`, whatever the inflation.
example : ∫ ω, (ω.2.2 : ℝ) ∂geneLatentLaw quarter 2 (1 / 2) 2 = 1 := by
  rw [integral_count_geneLatentLaw _ two_pos (by norm_num) zero_le_two]
  norm_num

example : variance (fun ω : Bool × ℝ × ℕ => (ω.2.2 : ℝ)) (geneLatentLaw 1 2 (1 / 2) 2) = 3 / 2 := by
  rw [variance_count_geneLatentLaw _ two_pos (by norm_num) zero_le_two]
  norm_num

-- Same parameters without inflation: `P(x = 2) = Γ(4) / (Γ(2) 2!) · (2/3)² · (1/3)² = 4/27`.
example : (geneLatentLaw 0 2 (1 / 2) 2).real (observe ⁻¹' {2}) = 4 / 27 := by
  rw [geneLatentLaw_real_observe_of_ne_zero _ two_pos (by norm_num) zero_le_two two_ne_zero]
  have h4 : Real.Gamma (2 + 2) = 6 := by
    rw [show (2 : ℝ) + 2 = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  push_cast
  rw [h4, Real.rpow_two]
  norm_num [gamma_two, Nat.factorial]

-- Zero scaling factor: every count is zero, `P(x = 0) = 1` for any inflation.
example : (geneLatentLaw quarter 1 1 0).real (observe ⁻¹' {0}) = 1 := by
  rw [geneLatentLaw_real_observe_zero _ one_pos one_pos le_rfl]
  norm_num [quarter]

-- Certain inflation: an observed zero is an inflation zero with probability one.
example : (geneLatentLaw 1 1 1 1)[|observe ⁻¹' {0}].real {ω | ω.1 = true} = 1 := by
  rw [geneLatentLaw_cond_inflation _ one_pos one_pos zero_le_one]
  norm_num

/-- A model with one latent dimension, one batch and two genes: frequencies `(1/4, 3/4)`,
inflation probabilities `(1/4, 0)`, inverse dispersions `(1, 2)`, and the scaling factor prior
`LogNormal(0, 1)`. It witnesses that the model's hypotheses are satisfiable. -/
def twoGenes : Model 1 Unit (Fin 2) where
  freq _ _ := ![1 / 4, 3 / 4]
  dropout _ _ := ![quarter, 0]
  invDisp := ![1, 2]
  libLogMean _ := 0
  libLogVar _ := 1
  freq_pos _ _ g := by fin_cases g <;> norm_num
  sum_freq _ _ := by norm_num [Fin.sum_univ_two]
  invDisp_pos g := by fin_cases g <;> norm_num
  measurable_freq _ _ := measurable_const
  measurable_dropout _ _ := measurable_const

-- At `ℓ = 4` the gene means are `(1, 3)`. The count vector `(0, 1)` has mass
-- `(1/4 + 3/4 · 1/2) · NB(1; 2, 3) = 5/8 · 24/125 = 3/25`.
example : (twoGenes.zinbLikelihood () (0, 4)).real {![0, 1]} = 3 / 25 := by
  rw [Model.zinbLikelihood_real_singleton _ _ _ (by norm_num)]
  norm_num [Fin.prod_univ_two, twoGenes, quarter, negBinomialReal, Real.rpow_two]

-- The joint law of the hierarchy is a probability law, and the conditional law of the count
-- vector given `(z, ℓ)` is the closed-form likelihood for almost every `(z, ℓ)`.
example : IsProbabilityMeasure (twoGenes.cellLaw ()) := inferInstance

example : ∀ᵐ zl ∂twoGenes.latentPrior (),
    condDistrib (fun ω => counts ω.2) Prod.fst (twoGenes.cellLaw ()) zl =
      twoGenes.zinbLikelihood () zl :=
  twoGenes.condDistrib_counts_ae_eq ()

example : iIndepFun (fun g (x : Fin 2 → ℕ) => x g) (twoGenes.zinbLikelihood () (0, 4)) :=
  twoGenes.iIndepFun_zinbLikelihood () 0 (by norm_num)

end Domains.Biology.Omics.ScVI.Tests
