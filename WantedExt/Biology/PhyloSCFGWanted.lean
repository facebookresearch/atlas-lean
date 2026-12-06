/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.RNA.PhyloSCFG

@[expose] public section

namespace WantedExt.Biology.PhyloSCFGWanted

open Cslib.Bioinformatics.Phylogenetics
open Cslib.Bioinformatics.RNA Nussinov PhyloSCFG
open ProbabilityTheory Finset

/-- Every branch length is nonnegative; zero-length branches are permitted. -/
def nonnegativeBranchLengths {Lf : Type*} : BranchLengthTree Lf → Prop
  | .leaf _ => True
  | .node a l b r => 0 ≤ a ∧ nonnegativeBranchLengths l ∧
      0 ≤ b ∧ nonnegativeBranchLengths r

/-- Disjoint fold intervals cover every pair. Each interval's endpoints form a pair in `σ`;
positions outside the intervals may be unpaired. -/
def HasFoldComponents (σ : Finset (ℕ × ℕ)) : Prop :=
  ∃ folds : Finset (ℕ × ℕ), folds.Nonempty ∧ folds ⊆ σ ∧
    (∀ f ∈ folds, ∀ g ∈ folds, f ≠ g → f.2 < g.1 ∨ g.2 < f.1) ∧
    ∀ p ∈ σ, ∃ f ∈ folds, f.1 ≤ p.1 ∧ p.2 ≤ f.2

open Classical in
/-- **Phylogenetic SCFG probabilities and EvoFold's fold potential score.** An alignment has
`m` homologous sequences and `L` columns on a rooted tree with nonnegative branch lengths.
The single-nucleotide model has four states, and the paired model has sixteen states.
Unpaired and paired emissions are the corresponding CTMC leaf likelihoods; the joint
probability is the grammar's structure prior times the independent emission likelihoods,
and the alignment likelihood sums over noncrossing secondary structures.

A grammar is represented by its probability of generating the length and structure.
The fRNA prior decomposes as `priorStruct σ + (if σ = ∅ then c * w else 0)`.
The structural contribution is supported on nonempty sequences of disjoint folds, each
closed by a pair of its first and last positions (`HasFoldComponents`), with unpaired
positions allowed between folds and within loops and bulges. The nonstructural contribution
has positive component weight `c` and length weight `w`. The background is that same
nonstructural component alone, with prior `if σ = ∅ then w else 0`, sharing `Q₁, π₁`
with fRNA. Both root distributions are probability vectors; no equation between the
single-nucleotide root distribution and the paired marginals is imposed.
The paired parameters `Q₂, π₂` are supplied by the source's compensatory-substitution
model; the probability identities also hold for other stochastic paired models.
Production rules, fitted rates, and inside/CYK algorithms are abstracted away.

Prediction maximizes joint probability, with ties permitted. In particular, the empty
structure has positive prior and is predicted whenever its joint probability dominates
every admissible structure. The score is the log likelihood ratio, divided by `L` for
ranking candidates. Positions are zero-based. Prior mass at a fixed length is at most one
because length is generated too. Positive likelihoods and `L > 0` specify the statistical
domains of the ordinary logarithmic ratio and length normalization.

Sources: J. S. Pedersen et al., "Identification and classification of conserved RNA secondary
structures in the human genome", PLoS Computational Biology (2006), e33, Materials and
Methods, "EvoFold algorithm", "The phylo-SCFGs", "Structure and score predictions", and
Protocol S1, https://doi.org/10.1371/journal.pcbi.0020033; B. Knudsen and J. Hein,
"RNA secondary structure prediction using stochastic context-free grammars and evolutionary
history", Bioinformatics 15 (1999), 446–454, https://doi.org/10.1093/bioinformatics/15.6.446. -/
public theorem_wanted phyloSCFG_and_foldPotentialScore
    (m L : ℕ) (hL : 0 < L) (T : BranchLengthTree (Fin m))
    (hT : nonnegativeBranchLengths T)
    (Q₁ : Matrix (Fin 4) (Fin 4) ℝ) (π₁ : Fin 4 → ℝ)
    (Q₂ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) (π₂ : Fin 4 × Fin 4 → ℝ)
    (hQ₁ : IsRateMatrix Q₁) (hQ₂ : IsRateMatrix Q₂)
    (hπ₁ : ∀ s, 0 ≤ π₁ s) (hπ₁_sum : ∑ s, π₁ s = 1)
    (hπ₂ : ∀ s, 0 ≤ π₂ s) (hπ₂_sum : ∑ s, π₂ s = 1)
    (prior priorStruct : Finset (ℕ × ℕ) → ℝ) (c w : ℝ)
    (hc : 0 < c) (hc_mass : c ≤ 1) (hw : 0 < w) (hw_mass : w ≤ 1)
    (hstruct : ∀ σ, 0 ≤ priorStruct σ) (hstruct_empty : priorStruct ∅ = 0)
    (hstruct_support : ∀ σ, priorStruct σ ≠ 0 →
      IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σ ∧
        HasFoldComponents σ)
    (hprior_decomposition : ∀ σ,
      prior σ = priorStruct σ + (if σ = ∅ then c * w else 0))
    (hprior_mass : ∑ σ ∈ PartitionFunction.structures (fun _ _ : Unit => True) 0
      (List.replicate L ()), prior σ ≤ 1)
    (x : ℕ → Fin m → Fin 4)
    (hfRNA : 0 < marginalProb T Q₁ π₁ Q₂ π₂ prior L x)
    (hbg : 0 < marginalProb T Q₁ π₁ Q₂ π₂
      (fun σ => if σ = ∅ then w else 0) L x) :
    (∀ (i : ℕ), i < L →
      T.columnLik Q₁ π₁ (x i) =
        FelsensteinPruning.likelihood (fun l => Pi.single (x i l) 1) (T.toTree Q₁) π₁) ∧
    (∀ (i j : ℕ), i < j → j < L →
      T.columnLik Q₂ π₂ (fun l => (x i l, x j l)) =
        FelsensteinPruning.likelihood (fun l => Pi.single (x i l, x j l) 1)
          (T.toTree Q₂) π₂) ∧
    (∀ σ, IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σ →
      jointProb T Q₁ π₁ Q₂ π₂ prior L x σ =
        prior σ * (∏ i ∈ range L with ∀ p ∈ σ, p.1 ≠ i ∧ p.2 ≠ i,
          T.columnLik Q₁ π₁ (x i)) *
          ∏ p ∈ σ, T.columnLik Q₂ π₂ (fun l => (x p.1 l, x p.2 l))) ∧
    (marginalProb T Q₁ π₁ Q₂ π₂ prior L x =
      ∑ σ ∈ PartitionFunction.structures (fun _ _ : Unit => True) 0
        (List.replicate L ()), jointProb T Q₁ π₁ Q₂ π₂ prior L x σ) ∧
    (marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x =
      w * ∏ i ∈ range L, T.columnLik Q₁ π₁ (x i)) ∧
    (prior ∅ = c * w ∧ 0 < prior ∅) ∧
    (jointProb T Q₁ π₁ Q₂ π₂ prior L x ∅ =
      c * marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x) ∧
    (∃ σhat, IsPredictedStructure T Q₁ π₁ Q₂ π₂ prior L x σhat) ∧
    (∀ σhat, IsPredictedStructure T Q₁ π₁ Q₂ π₂ prior L x σhat ↔
      IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σhat ∧
        ∀ σ, IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σ →
          jointProb T Q₁ π₁ Q₂ π₂ prior L x σ ≤
            jointProb T Q₁ π₁ Q₂ π₂ prior L x σhat) ∧
    ((∀ σ, IsStructure (fun _ _ : Unit => True) 0 (List.replicate L ()) σ →
      jointProb T Q₁ π₁ Q₂ π₂ prior L x σ ≤ jointProb T Q₁ π₁ Q₂ π₂ prior L x ∅) →
      IsPredictedStructure T Q₁ π₁ Q₂ π₂ prior L x ∅) ∧
    (foldPotentialScore T Q₁ π₁ Q₂ π₂ prior w L x =
      Real.log (marginalProb T Q₁ π₁ Q₂ π₂ prior L x /
        marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x)) ∧
    (normalizedFoldPotentialScore T Q₁ π₁ Q₂ π₂ prior w L x =
      Real.log (marginalProb T Q₁ π₁ Q₂ π₂ prior L x /
        marginalProb T Q₁ π₁ Q₂ π₂ (fun σ => if σ = ∅ then w else 0) L x) / (L : ℝ))

end WantedExt.Biology.PhyloSCFGWanted
