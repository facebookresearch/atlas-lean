/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.FeatureTypeGraphicalLassoWanted

open scoped BigOperators

inductive FeatureType
  | TE
  | IR
  deriving DecidableEq

/-- Statistical association labels: transcription co-regulation, expression–splicing association,
and splicing co-regulation, respectively. These labels do not assert causality. -/
inductive AssociationType
  | transcription
  | expressionSplicing
  | splicing
  deriving DecidableEq

/-- One TE feature per gene and one IR feature per retained isoform. -/
abbrev Feature {Gene Isoform : Type*} (geneOf : Isoform → Gene) (dropped : Gene → Isoform) :=
  Gene ⊕ {i : Isoform // i ≠ dropped (geneOf i)}

def featureGene {Gene Isoform : Type*} (geneOf : Isoform → Gene) (dropped : Gene → Isoform) :
    Feature geneOf dropped → Gene
  | .inl g => g
  | .inr i => geneOf i.val

def featureType {Gene Isoform : Type*} {geneOf : Isoform → Gene} {dropped : Gene → Isoform} :
    Feature geneOf dropped → FeatureType
  | .inl _ => .TE
  | .inr _ => .IR

noncomputable def totalExpression {Gene Isoform Sample : Type*} [Fintype Isoform]
    [DecidableEq Gene] (geneOf : Isoform → Gene) (abundance : Sample → Isoform → ℝ)
    (s : Sample) (g : Gene) : ℝ :=
  ∑ i, if geneOf i = g then abundance s i else 0

noncomputable def rawFeatures {Gene Isoform Sample : Type*} [Fintype Isoform]
    [DecidableEq Gene] (geneOf : Isoform → Gene) (dropped : Gene → Isoform)
    (abundance : Sample → Isoform → ℝ) (r : Feature geneOf dropped) (s : Sample) : ℝ :=
  match r with
  | .inl g => totalExpression geneOf abundance s g
  | .inr i => abundance s i.val / totalExpression geneOf abundance s (geneOf i.val)

/-- Centered sample covariance with denominator `n - 1`; its use below requires `n ≥ 2`. -/
noncomputable def sampleCovariance {F Sample : Type*} [Fintype Sample]
    (X : F → Sample → ℝ) : Matrix F F ℝ :=
  fun r c =>
    (∑ s, (X r s - Finset.univ.expect (X r)) * (X c s - Finset.univ.expect (X c))) /
      ((Fintype.card Sample : ℝ) - 1)

noncomputable def penaltyMatrix {F Gene : Type*} [DecidableEq F] [DecidableEq Gene]
    (gene : F → Gene) (kind : F → FeatureType)
    (lambdaD lambdaS lambdaTT lambdaTI lambdaII : NNReal) : Matrix F F ℝ :=
  fun r c =>
    if r = c then (lambdaD : ℝ)
    else if gene r = gene c then (lambdaS : ℝ)
    else match kind r, kind c with
      | .TE, .TE => (lambdaTT : ℝ)
      | .TE, .IR => (lambdaTI : ℝ)
      | .IR, .TE => (lambdaTI : ℝ)
      | .IR, .IR => (lambdaII : ℝ)

/-- The entrywise penalty sums over all ordered pairs, including diagonal entries. -/
noncomputable def graphicalLassoObjective {F : Type*} [Fintype F] [DecidableEq F]
    (S Λ Θ : Matrix F F ℝ) : ℝ :=
  -Real.log (Matrix.det Θ) + Matrix.trace (S * Θ) +
    ∑ r, ∑ c, |Matrix.hadamard Λ Θ r c|

def associationType : FeatureType → FeatureType → AssociationType
  | .TE, .TE => .transcription
  | .TE, .IR => .expressionSplicing
  | .IR, .TE => .expressionSplicing
  | .IR, .IR => .splicing

open Classical in
/-- Feature-type-penalized graphical lasso transcriptome-wide network, given any positive-definite
minimizer of the stated objective. TE is total isoform abundance and IR is abundance divided by
TE; one least-abundant isoform per gene is omitted before normalization and sample covariance.
The output labels precisely the distinct features with nonzero estimated precision entries:
TE–TE indicates transcription co-regulation, either TE–IR orientation indicates an association
between expression and splicing, and IR–IR indicates splicing co-regulation, without causality.

Explicit modeling conventions for details unspecified by the page: isoforms are ranked by
abundance summed across samples; `dropped` may choose any tied minimum. Inputs have nonnegative
abundances and positive gene totals, so zero-total samples are outside this interface.
`normalize` is supplied by the caller; no normalization algorithm is prescribed. Covariance uses
`n - 1` with at least two samples. The five penalty weights are nonnegative. A minimizer is
supplied with feasibility and minimality certificates. Existence and uniqueness are not asserted.

Sources: A. Saha, Y. Kim, A. D. H. Gewirtz, et al., "Co-expression networks reveal the
tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858,
https://doi.org/10.1101/gr.216721.116, Methods "Per-tissue Transcriptome-Wide Networks", equations
(1)–(2); J. Friedman, T. Hastie, and R. Tibshirani, "Sparse inverse covariance estimation with the
graphical lasso", Biostatistics 9 (2008), 432–441, https://doi.org/10.1093/biostatistics/kxm045. -/
def_wanted transcriptomeWideNetwork
    {Gene Isoform Sample : Type*} [Fintype Gene] [Fintype Isoform] [Fintype Sample]
    [DecidableEq Gene] [DecidableEq Isoform]
    (geneOf : Isoform → Gene) (abundance : Sample → Isoform → ℝ)
    (habundance : ∀ s i, 0 ≤ abundance s i)
    (htotal : ∀ s g, 0 < totalExpression geneOf abundance s g)
    (hsamples : 2 ≤ Fintype.card Sample)
    (dropped : Gene → Isoform) (hdropped : ∀ g, geneOf (dropped g) = g)
    (hleast : ∀ g i, geneOf i = g → (∑ s, abundance s (dropped g)) ≤ ∑ s, abundance s i)
    (normalize :
      (Feature geneOf dropped → Sample → ℝ) → Feature geneOf dropped → Sample → ℝ)
    (S : Matrix (Feature geneOf dropped) (Feature geneOf dropped) ℝ)
    (hcovariance : S = sampleCovariance (normalize (rawFeatures geneOf dropped abundance)))
    (lambdaD lambdaS lambdaTT lambdaTI lambdaII : NNReal)
    (Θhat : Matrix (Feature geneOf dropped) (Feature geneOf dropped) ℝ)
    (hpositive : Θhat.PosDef)
    (hminimal : IsMinOn
      (graphicalLassoObjective S
        (penaltyMatrix (featureGene geneOf dropped) featureType
          lambdaD lambdaS lambdaTT lambdaTI lambdaII))
      {Θ | Θ.PosDef} Θhat) :
    {labels : Feature geneOf dropped → Feature geneOf dropped → Option AssociationType //
      ∀ r c, labels r c =
        if r ≠ c ∧ Θhat r c ≠ 0 then
          some (associationType (featureType r) (featureType c))
        else none}

end WantedExt.Biology.FeatureTypeGraphicalLassoWanted
