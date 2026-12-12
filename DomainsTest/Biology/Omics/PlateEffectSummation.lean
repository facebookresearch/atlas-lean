/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.PlateEffectSummation
import Mathlib.Tactic.FinCases

/-!
# Plate effect summation tests

`DomainsTest.Biology.Omics.PlateEffectSummation.testPlate` has two cells on plate zero and
one on plate one in each of two groups. The corollaries
`DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_moments`,
`DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_independence`,
`DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_normalization` and
`DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_negative_binomial` specialize every
conclusion to this design, with variance `1 / 4`, two expressed genes, nonempty plates and a
two-cell negative-binomial sample. The private helpers
`DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_zero`,
`DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_one`,
`DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_two`,
`DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_cells_zero` and
`DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_cells_one` calculate plate membership;
`DomainsTest.Biology.Omics.PlateEffectSummation.TestModel` packages the model hypotheses.
The sample size is two even though the group has three
cells; its conditional squared coefficient of variation strictly improves on a single cell.

Source: A. T. L. Lun and J. C. Marioni, "Overcoming confounding plate effects in differential
expression analyses of single-cell RNA-seq data", Biostatistics 18 (2017), Sections 2.1 and 3,
https://doi.org/10.1093/biostatistics/kxw055.
-/

@[expose] public section

namespace DomainsTest.Biology.Omics.PlateEffectSummation

open MeasureTheory ProbabilityTheory
open Domains.Biology.Omics.PlateEffects
open WantedExt.Biology.PlateEffectSummationWanted
open scoped BigOperators Topology

private def testPlate : Fin 2 → Fin 3 → Fin 2 := fun _ j => if j = 2 then 1 else 0

private theorem testPlate_zero (g : Fin 2) : testPlate g 0 = 0 := by simp [testPlate]

private theorem testPlate_one (g : Fin 2) : testPlate g 1 = 0 := by simp [testPlate]

private theorem testPlate_two (g : Fin 2) : testPlate g 2 = 1 := by simp [testPlate]

private theorem testPlate_cells_zero (g : Fin 2) :
    plateCells (testPlate g) 0 = {0, 1} := by
  ext j
  fin_cases j <;> simp [plateCells, testPlate]

private theorem testPlate_cells_one (g : Fin 2) :
    plateCells (testPlate g) 1 = {2} := by
  ext j
  fin_cases j <;> simp [plateCells, testPlate]

private structure TestModel (Ω S : Type*) {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace S] (P : Measure Ω) [IsProbabilityMeasure P] where
  m : MeasurableSpace Ω
  hm : m ≤ mΩ
  δ : Fin 2 → Fin 2 → Fin 2 → Ω → ℝ
  θ : Fin 2 → Fin 3 → Ω → ℝ
  Y : Fin 2 → Fin 2 → Fin 3 → Ω → ℝ
  μ : Fin 2 → Fin 2 → ℝ
  hμ : ∀ i g, 0 < μ i g
  hcount : ∀ i g j, ∀ᵐ ω ∂P, ∃ l : ℕ, Y i g j ω = l
  hmodel : ∀ i g, IsPlateEffectModel m P (testPlate g) (δ i g) (θ g) (Y i g)
    (μ i g) (1 / 4)
  hconditioning : m = MeasurableSpace.comap
    (fun ω => ((fun i g k => δ i g k ω), fun g j => θ g j ω)) inferInstance
  hδ : iIndepFun (fun p : Fin 2 × Fin 2 => fun ω i => δ i p.1 p.2 ω) P
  hθ : iIndepFun (fun p : (Σ _ : Fin 2, Fin 3) => θ p.1 p.2) P
  hθδ : IndepFun (fun ω i g k => δ i g k ω) (fun ω g j => θ g j ω) P
  hind : iCondIndepFun m hm (fun p : Fin 2 × (Σ _ : Fin 2, Fin 3) =>
    Y p.1 p.2.1 p.2.2) P
  U : Fin 2 × Fin 2 → Ω → S
  hU : ∀ p, Measurable[mΩ] (U p)
  hnoise : iIndepFun U P
  f : Fin 2 → Fin 2 → Fin 3 → S → ℝ
  hf : ∀ i g j, Measurable (f i g j)
  hlocal : ∀ i g j, Y i g j =ᵐ[P] fun ω => f i g j (U (g, testPlate g j) ω)

/-- `DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_moments`
checks unequal plate sizes and strict variance underestimation. -/
private theorem testPlate_moments
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : TestModel Ω S P) :
    (∀ i g j, (∫ ω, M.Y i g j ω ∂P) = M.μ i g) ∧
    (∀ i g, (Var[M.Y i g 0; P] + Var[M.Y i g 1; P]) / 4 <
      Var[fun ω => (M.Y i g 0 ω + M.Y i g 1 ω) / 2; P]) ∧
    (∀ i g, (∫ ω, plateSum (testPlate g) (M.Y i g) 0 ω ∂P) = 2 * M.μ i g ∧
      (∫ ω, plateSum (testPlate g) (M.Y i g) 1 ω ∂P) = M.μ i g) ∧
    (∀ i g, (∫ ω, plateSum (testPlate g) (M.Y i g) 0 ω ∂P) / 2 = M.μ i g) := by
  obtain ⟨hmean, _, _, hstrict, _, hpsum, hnorm, _⟩ :=
    plate_effect_summation (fun _ : Fin 2 => Fin 3)
      P M.m M.hm testPlate M.δ M.θ M.Y M.μ (1 / 4) (by norm_num)
      M.hμ M.hcount
      M.hmodel M.hconditioning M.hδ M.hθ M.hθδ M.hind M.U M.hU M.hnoise
      M.f M.hf M.hlocal
  have hz (g : Fin 2) : (plateCells (testPlate g) 0).Nonempty := by
    rw [testPlate_cells_zero]; simp
  refine ⟨hmean, ?_, ?_, ?_⟩
  · intro i g
    simpa only [Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide),
      Finset.card_pair (show (0 : Fin 3) ≠ 1 by decide), Nat.cast_ofNat,
      show (2 : ℝ) ^ 2 = 4 by norm_num] using hstrict i g {0, 1} 0 1 (by simp) (by simp) (by decide)
      ((testPlate_zero g).trans (testPlate_one g).symm)
  · intro i g
    constructor
    · simpa [testPlate_cells_zero] using hpsum i g 0
    · simpa [testPlate_cells_one] using hpsum i g 1
  · intro i g
    simpa [testPlate_cells_zero] using hnorm i g 0 (hz g)

/-- `DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_independence`
checks shared-plate dependence, cross-plate independence, and unequal gene effects. -/
private theorem testPlate_independence
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : TestModel Ω S P) :
    (∀ i g, cov[M.Y i g 0, M.Y i g 1; P] = (M.μ i g) ^ 2 / 4 ∧
      0 < cov[M.Y i g 0, M.Y i g 1; P] ∧ ¬IndepFun (M.Y i g 0) (M.Y i g 1) P) ∧
    (∀ i i', IndepFun (M.Y i 0 0) (M.Y i' 1 0) P ∧
      IndepFun (M.Y i 0 0) (M.Y i' 0 2) P) ∧
    (∀ i, iIndepFun (fun p : Fin 2 × Fin 2 =>
      plateSum (testPlate p.1) (M.Y i p.1) p.2) P) ∧
    (∀ g j, ∀ᵐ ω ∂P, M.δ 0 g (testPlate g j) ω ≠ M.δ 1 g (testPlate g j) ω →
      ¬∃ scale : ℝ,
        scale * (M.δ 0 g (testPlate g j) ω * M.θ g j ω * M.μ 0 g) = M.θ g j ω * M.μ 0 g ∧
        scale * (M.δ 1 g (testPlate g j) ω * M.θ g j ω * M.μ 1 g) = M.θ g j ω * M.μ 1 g) := by
  obtain ⟨_, hcov, hcross, _, hindep, _, _, _, _, _, _, _, hscale⟩ :=
    plate_effect_summation (fun _ : Fin 2 => Fin 3)
      P M.m M.hm testPlate M.δ M.θ M.Y M.μ (1 / 4) (by norm_num)
      M.hμ M.hcount
      M.hmodel M.hconditioning M.hδ M.hθ M.hθδ M.hind M.U M.hU M.hnoise
      M.f M.hf M.hlocal
  refine ⟨?_, ?_, hindep, fun g j => hscale 0 1 g j⟩
  · intro i g
    simpa only [div_eq_mul_inv, one_mul] using
      hcov i g 0 1 (by decide) ((testPlate_zero g).trans (testPlate_one g).symm)
  · intro i i'
    exact ⟨hcross i i' 0 1 0 0 (by simp),
      hcross i i' 0 0 0 2 (by simp [testPlate_zero, testPlate_two])⟩

/-- `DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_normalization`
checks both normalization schemes and both directions of the null equivalence. -/
private theorem testPlate_normalization
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : TestModel Ω S P) :
    (∀ i, Real.log (((∫ ω, plateSum (testPlate 0) (M.Y i 0) 0 ω ∂P) / 2) /
      (∫ ω, plateSum (testPlate 1) (M.Y i 1) 1 ω ∂P)) = Real.log (M.μ i 0 / M.μ i 1)) ∧
    (∀ i g, Integrable (fun ω => plateSum (testPlate g) (M.Y i g) 0 ω /
      plateSum (testPlate g) (M.θ g) 0 ω) P →
      (∫ ω, plateSum (testPlate g) (M.Y i g) 0 ω / plateSum (testPlate g) (M.θ g) 0 ω ∂P) =
        M.μ i g) ∧
    (∀ i, Integrable (fun ω => plateSum (testPlate 0) (M.Y i 0) 0 ω /
      plateSum (testPlate 0) (M.θ 0) 0 ω) P →
      Integrable (fun ω => plateSum (testPlate 1) (M.Y i 1) 1 ω /
        plateSum (testPlate 1) (M.θ 1) 1 ω) P →
      Real.log ((∫ ω, plateSum (testPlate 0) (M.Y i 0) 0 ω /
        plateSum (testPlate 0) (M.θ 0) 0 ω ∂P) /
      (∫ ω, plateSum (testPlate 1) (M.Y i 1) 1 ω /
        plateSum (testPlate 1) (M.θ 1) 1 ω ∂P)) = Real.log (M.μ i 0 / M.μ i 1)) ∧
    (∀ i, (M.μ i 0 = M.μ i 1) ↔
      (∫ ω, plateSum (testPlate 0) (M.Y i 0) 0 ω ∂P) / 2 =
        (∫ ω, plateSum (testPlate 1) (M.Y i 1) 1 ω ∂P)) := by
  obtain ⟨hmean, _, _, _, _, _, hnorm, hlog, hbias, hbiaslog, hnull, _⟩ :=
    plate_effect_summation (fun _ : Fin 2 => Fin 3)
      P M.m M.hm testPlate M.δ M.θ M.Y M.μ (1 / 4) (by norm_num)
      M.hμ M.hcount
      M.hmodel M.hconditioning M.hδ M.hθ M.hθδ M.hind M.U M.hU M.hnoise
      M.f M.hf M.hlocal
  have hz (g : Fin 2) : (plateCells (testPlate g) 0).Nonempty := by
    rw [testPlate_cells_zero]; simp
  have ho (g : Fin 2) : (plateCells (testPlate g) 1).Nonempty := by
    rw [testPlate_cells_one]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simpa [testPlate_cells_zero, testPlate_cells_one] using
      (hlog i 0 1 0 1 0 2 (hz 0) (ho 1)).1.trans (hlog i 0 1 0 1 0 2 (hz 0) (ho 1)).2
  · exact fun i g hint => hbias i g 0 (hz g) hint
  · intro i hint hint'
    simpa only [hmean] using hbiaslog i 0 1 0 1 0 2 (hz 0) (ho 1) hint hint'
  · intro i
    have hall : (∀ g g', M.μ i g = M.μ i g') ↔
        ∀ g g' k k', (plateCells (testPlate g) k).Nonempty →
          (plateCells (testPlate g') k').Nonempty →
          (∫ ω, plateSum (testPlate g) (M.Y i g) k ω ∂P) /
              (plateCells (testPlate g) k).card =
            (∫ ω, plateSum (testPlate g') (M.Y i g') k' ω ∂P) /
              (plateCells (testPlate g') k').card := hnull i
    constructor
    · intro heq
      have hgroups : ∀ g g', M.μ i g = M.μ i g' := by
        intro g g'
        fin_cases g <;> fin_cases g' <;> simp [heq]
      simpa [testPlate_cells_zero, testPlate_cells_one] using
        hall.mp hgroups 0 1 0 1 (hz 0) (ho 1)
    · intro heq
      have hnormalized : ∀ g g' k k', (plateCells (testPlate g) k).Nonempty →
          (plateCells (testPlate g') k').Nonempty →
          (∫ ω, plateSum (testPlate g) (M.Y i g) k ω ∂P) /
              (plateCells (testPlate g) k).card =
            (∫ ω, plateSum (testPlate g') (M.Y i g') k' ω ∂P) /
              (plateCells (testPlate g') k').card := by
        have h0 : (∫ ω, plateSum (testPlate 0) (M.Y i 0) 0 ω ∂P) / 2 = M.μ i 0 := by
          simpa [testPlate_cells_zero] using hnorm i 0 0 (hz 0)
        have h1 : (∫ ω, plateSum (testPlate 1) (M.Y i 1) 1 ω ∂P) = M.μ i 1 := by
          simpa [testPlate_cells_one] using hnorm i 1 1 (ho 1)
        have hmeans : M.μ i 0 = M.μ i 1 := by
          simpa only [h0, h1] using heq
        intro g g' k k' hk hk'
        rw [hnorm i g k hk, hnorm i g' k' hk']
        fin_cases g <;> fin_cases g' <;> simp [hmeans]
      exact hall.mpr hnormalized 0 1

/-- `DomainsTest.Biology.Omics.PlateEffectSummation.testPlate_negative_binomial`
checks single-effect conditional moments and strict CV improvement for two sampled cells. -/
private theorem testPlate_negative_binomial
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : TestModel Ω S P) :
    (∀ i g (φ : ℝ), 0 < φ → ConditionalIIDNegBinomial (mΩ := mΩ) P (M.δ i g 0)
      (fun ω => M.μ i g * M.δ i g 0 ω) (M.Y i g) {0, 1} φ →
      let md := MeasurableSpace.comap (M.δ i g 0) inferInstance
      ∀ᵐ ω ∂P,
        Var[fun ω => M.Y i g 0 ω + M.Y i g 1 ω; P | md] ω =
          2 * (M.μ i g * M.δ i g 0 ω) + 2 * φ * (M.μ i g * M.δ i g 0 ω) ^ 2 ∧
        P[fun ω => M.Y i g 0 ω + M.Y i g 1 ω | md] ω = 2 * (M.μ i g * M.δ i g 0 ω) ∧
        Var[fun ω => M.Y i g 0 ω + M.Y i g 1 ω; P | md] ω /
          (P[fun ω => M.Y i g 0 ω + M.Y i g 1 ω | md] ω) ^ 2 =
          1 / (2 * (M.μ i g * M.δ i g 0 ω)) + φ / 2 ∧
        1 / (2 * (M.μ i g * M.δ i g 0 ω)) + φ / 2 <
          1 / (M.μ i g * M.δ i g 0 ω) + φ ∧
        Filter.Tendsto (fun n : ℕ => 1 / (n * (M.μ i g * M.δ i g 0 ω)) + φ / n)
          Filter.atTop (𝓝 0)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnb, _⟩ :=
    plate_effect_summation (fun _ : Fin 2 => Fin 3)
      P M.m M.hm testPlate M.δ M.θ M.Y M.μ (1 / 4) (by norm_num)
      M.hμ M.hcount
      M.hmodel M.hconditioning M.hδ M.hθ M.hθδ M.hind M.U M.hU M.hnoise
      M.f M.hf M.hlocal
  intro i g φ hφ hnb'
  have h := hnb i g 0 {0, 1} φ (by simp)
    (by simp [testPlate_zero, testPlate_one]) hφ hnb'
  filter_upwards [h] with ω hω
  simpa using hω

end DomainsTest.Biology.Omics.PlateEffectSummation
