/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Kernel.Defs
public import MathlibExt.Probability.ChineseRestaurant
public import MathlibExt.Probability.DirichletProcess
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Three-level hierarchical Dirichlet process model of expression programs

The GeneProgram model draws a corpus-level mixture of programs, a mixture for each tissue
group from that corpus mixture, and a mixture for each sample from its group's mixture.
The grouping itself is random. We use the Chinese restaurant partition law, the unlabeled
form of the Dirichlet process prior for groups. Each observation draws a program from its
sample mixture and then draws a gene (or a gene with a temporal pattern) from that program.

## References

* G. K. Gerber, R. D. Dowell, T. S. Jaakkola, and D. K. Gifford, *Automated discovery of
  functional generality of human gene expression programs*, PLoS Computational Biology 3
  (2007), e148, Figure 3 and Protocol S1. <https://doi.org/10.1371/journal.pcbi.0030148>
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant (crp)

namespace Domains.Biology.Omics

variable {Program Observation : Type*} [MeasurableSpace Program] [MeasurableSpace Observation]

private abbrev TissuePartition (D : ℕ) := Finpartition (Finset.univ : Finset (Fin D))

private abbrev ExpressionProgramState {D : ℕ} (n : Fin D → ℕ) :=
  Σ π : TissuePartition D, ProbabilityMeasure Program ×
    (π.parts → ProbabilityMeasure Program) × (Fin D → ProbabilityMeasure Program) ×
    ((d : Fin D) → Fin (n d) → Program × Observation)

private noncomputable def dpLaw (α : ℝ) (hα : 0 < α) (base : ProbabilityMeasure Program) :
    Measure (ProbabilityMeasure Program) :=
  (dirichletProcess α hα base.toMeasure).comap ProbabilityMeasure.toMeasure

private noncomputable def conditionalExpressionProgramLaw {D : ℕ} (n : Fin D → ℕ)
    (π : TissuePartition D) (H : ProbabilityMeasure Program)
    (γ α₀ α₁ : ℝ) (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (emit : Kernel Program Observation) : Measure (ExpressionProgramState (Program := Program)
      (Observation := Observation) n) :=
  (dpLaw γ hγ H).bind fun corpus ↦
    (Measure.pi fun _ : π.parts ↦ dpLaw α₀ hα₀ corpus).bind fun group ↦
      (Measure.pi fun d : Fin D ↦
        dpLaw α₁ hα₁ (group ⟨π.part d, π.part_mem.mpr (Finset.mem_univ d)⟩)).bind fun sample ↦
        (Measure.pi fun d : Fin D ↦ Measure.pi fun _ : Fin (n d) ↦
          (sample d).toMeasure.bind fun p ↦ (emit p).map (Prod.mk p)).map
          fun draws ↦ ⟨π, corpus, group, sample, draws⟩

/-- **Three-level hierarchical Dirichlet process model of expression programs**
(Gerber et al., 2007, Figure 3 and Protocol S1). For `D` tissue samples with observation counts
`n`, the joint probability law first draws the partition of samples from the Chinese restaurant
law of concentration `η`. It draws the corpus mixture from `DP(γ, H)`, a mixture for each block
independently from `DP(α₀, corpus)` given the corpus mixture, and a mixture for each sample
independently from `DP(α₁, group)` given the mixture of its block. Each observation, conditionally
independently given the sample mixtures, draws a program from its sample's mixture and an
observation from that program's kernel `emit`.

The outcome records the partition, all three levels of mixtures, and each program–observation
pair. `H` and `emit` describe program parameters and their distributions over observations;
inferring the model from data is not part of this definition. -/
def_wanted expressionProgramLaw {D : ℕ} (n : Fin D → ℕ) (H : ProbabilityMeasure Program)
    (η γ α₀ α₁ : ℝ) (hη : 0 < η) (hγ : 0 < γ) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (emit : Kernel Program Observation) [IsMarkovKernel emit] :
    {law : ProbabilityMeasure (ExpressionProgramState (Program := Program)
      (Observation := Observation) n) // law.toMeasure = Measure.sum fun π ↦
        crp η hη D π • conditionalExpressionProgramLaw n π H γ α₀ α₁ hγ hα₀ hα₁ emit}

end Domains.Biology.Omics
