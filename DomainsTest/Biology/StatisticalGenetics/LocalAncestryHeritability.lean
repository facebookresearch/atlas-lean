/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.LocalAncestryHeritability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Local-ancestry heritability at interior frequencies

`DomainsTest.Biology.StatisticalGenetics.LocalAncestryHeritability.varying_two_snps` specializes the
public theorem at mean ancestry one half, allele frequencies one quarter and three quarters, and
positive global ancestry variance one sixteenth.
`DomainsTest.Biology.StatisticalGenetics.LocalAncestryHeritability.constant_two_snps` uses two
nonzero effects and checks ancestry heritability one eighth.
`DomainsTest.Biology.StatisticalGenetics.LocalAncestryHeritability.zero_effects` checks total
division at zero SNP heritability. A two-point global ancestry distribution verifies the
varying-ancestry parameters directly.

## Main results

The three corollaries above apply
`WantedExt.Biology.LocalAncestryHeritabilityWanted.ancestryHeritability_eq` to models satisfying
its Bernoulli laws and independence hypotheses. They distinguish varying ancestry,
almost-sure constant ancestry, and zero effects.

## References

N. Zaitlen, B. Pasaniuc, S. Sankararaman et al., "Leveraging population admixture to
characterize the heritability of complex traits", Nature Genetics 46 (2014), Online Methods,
equations (1)–(15), https://doi.org/10.1038/ng.3139.
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.LocalAncestryHeritability

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.LocalAncestryHeritabilityWanted

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def frequencies (_ : Fin 2) (k : Fin 2) : unitInterval :=
  if k = 0 then ⟨1 / 4, by constructor <;> norm_num⟩
  else ⟨3 / 4, by constructor <;> norm_num⟩

private lemma frequencies_interior (s k : Fin 2) :
    0 < (frequencies s k : ℝ) ∧ (frequencies s k : ℝ) < 1 := by
  fin_cases k <;> norm_num [frequencies]

private structure Model (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  Θ : Ω → unitInterval
  measurable_Θ : Measurable Θ
  mean : (∫ ω, (Θ ω : ℝ) ∂μ) = 1 / 2
  A : Fin 2 → Fin 2 → Ω → Fin 2
  measurable_A : ∀ s h, Measurable (A s h)
  ancestry_law : ∀ s, ∀ᵐ q ∂μ.map Θ,
    condDistrib (fun ω => (A s 0 ω, A s 1 ω)) Θ μ q =
      (bernoulliMeasure (1 : Fin 2) 0 q).prod (bernoulliMeasure (1 : Fin 2) 0 q)
  Z : Fin 2 → Fin 2 → Fin 2 → Ω → Fin 2
  measurable_Z : ∀ s h k, Measurable (Z s h k)
  allele_law : ∀ s h k, HasLaw (Z s h k) (bernoulliMeasure (1 : Fin 2) 0 (frequencies s k)) μ
  allele_independent : ∀ s, iIndepFun (fun hk : Fin 2 × Fin 2 => Z s hk.1 hk.2) μ
  allele_ancestry_independent : ∀ s,
    IndepFun (fun ω (hk : Fin 2 × Fin 2) => Z s hk.1 hk.2 ω)
      (fun ω => (Θ ω, fun sh : Fin 2 × Fin 2 => A sh.1 sh.2 ω)) μ

private theorem varying_two_snps {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (hv : variance (fun ω => (M.Θ ω : ℝ)) M.μ = 1 / 16) :
    ∀ s, (∫ ω, genotypeDosage M.A M.Z s ω ∂M.μ) = 1 ∧
      (∫ ω, ancestryDosage M.A s ω ∂M.μ) = 1 ∧
      variance (ancestryDosage M.A s) M.μ = 5 / 8 ∧
      variance (genotypeDosage M.A M.Z s) M.μ = 17 / 32 := by
  let : IsProbabilityMeasure M.μ := M.probability
  have h := ancestryHeritability_eq M.μ M.Θ (1 / 2) M.measurable_Θ (by constructor <;> norm_num)
    M.mean frequencies frequencies_interior M.A M.measurable_A M.ancestry_law M.Z M.measurable_Z
    M.allele_law M.allele_independent M.allele_ancestry_independent
  intro s
  have hs := h.1 s
  norm_num [frequencies, hv] at hs
  exact hs

private theorem constant_two_snps {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (hc : ∀ᵐ ω ∂M.μ, (M.Θ ω : ℝ) = 1 / 2) (ε : Ω → ℝ) (hε : MemLp ε 2 M.μ)
    (hne : IndepFun ε (fun ω =>
      (fun s => genotypeDosage M.A M.Z s ω, fun s => ancestryDosage M.A s ω)) M.μ)
    (hy : variance (phenotype M.μ (genotypeDosage M.A M.Z) (fun _ => 1 / 2) ε) M.μ = 1)
    (hcov : ∀ s t, s ≠ t → covariance (ancestryDosage M.A s) (ancestryDosage M.A t) M.μ = 0) :
    (∀ s, variance (ancestryDosage M.A s) M.μ = 1 / 2 ∧
      variance (genotypeDosage M.A M.Z s) M.μ = 1 / 2) ∧
    ancestryHeritability M.μ (ancestryDosage M.A)
      (phenotype M.μ (genotypeDosage M.A M.Z) (fun _ => 1 / 2) ε) = 1 / 8 := by
  let : IsProbabilityMeasure M.μ := M.probability
  have h := (ancestryHeritability_eq M.μ M.Θ (1 / 2) M.measurable_Θ
    (by constructor <;> norm_num) M.mean frequencies frequencies_interior M.A M.measurable_A
    M.ancestry_law M.Z M.measurable_Z M.allele_law M.allele_independent
    M.allele_ancestry_independent).2 hc
  have hv : ∀ s, variance (ancestryDosage M.A s) M.μ = 1 / 2 ∧
      variance (genotypeDosage M.A M.Z s) M.μ = 1 / 2 := by
    intro s
    have hs := h.1 s
    norm_num [frequencies] at hs
    exact hs
  have hr := h.2 (fun _ => 1 / 2) ε hε hne hy (fun s t hst _ _ => hcov s t hst)
  have hF : causalDifferentiation M.μ (genotypeDosage M.A M.Z) frequencies
      (fun _ => 1 / 2) = 1 / 2 := by
    unfold causalDifferentiation snpHeritability
    simp only [Fin.sum_univ_two]
    rw [(hv 0).2, (hv 1).2]
    norm_num [frequencies]
  norm_num [hF, snpHeritability, Fin.sum_univ_two] at hr
  exact ⟨hv, hr⟩

private theorem zero_effects {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (hc : ∀ᵐ ω ∂M.μ, (M.Θ ω : ℝ) = 1 / 2) (ε : Ω → ℝ) (hε : MemLp ε 2 M.μ)
    (hne : IndepFun ε (fun ω =>
      (fun s => genotypeDosage M.A M.Z s ω, fun s => ancestryDosage M.A s ω)) M.μ)
    (hy : variance (phenotype M.μ (genotypeDosage M.A M.Z) (fun _ => 0) ε) M.μ = 1) :
    ancestryHeritability M.μ (ancestryDosage M.A)
      (phenotype M.μ (genotypeDosage M.A M.Z) (fun _ => 0) ε) = 0 := by
  let : IsProbabilityMeasure M.μ := M.probability
  have h := (ancestryHeritability_eq M.μ M.Θ (1 / 2) M.measurable_Θ
    (by constructor <;> norm_num) M.mean frequencies frequencies_interior M.A M.measurable_A
    M.ancestry_law M.Z M.measurable_Z M.allele_law M.allele_independent
    M.allele_ancestry_independent).2 hc
  have hr := h.2 (fun _ => 0) ε hε hne hy (by intro s t _ hs; exact (hs rfl).elim)
  simpa [snpHeritability] using hr

private noncomputable def two_point_ancestry (t : Fin 2) : unitInterval :=
  if t = 0 then ⟨1 / 4, by constructor <;> norm_num⟩
  else ⟨3 / 4, by constructor <;> norm_num⟩

example : (∫ t, (two_point_ancestry t : ℝ) ∂bernoulliMeasure (1 : Fin 2) 0 half) = 1 / 2 := by
  norm_num [integral_bernoulliMeasure, half, two_point_ancestry, smul_eq_mul]

example : variance (fun t => (two_point_ancestry t : ℝ))
    (bernoulliMeasure (1 : Fin 2) 0 half) = 1 / 16 := by
  rw [variance_eq_sub (MemLp.of_discrete (p := 2))]
  simp only [Pi.pow_apply]
  norm_num [integral_bernoulliMeasure, half, two_point_ancestry, smul_eq_mul]

end DomainsTest.Biology.StatisticalGenetics.LocalAncestryHeritability
