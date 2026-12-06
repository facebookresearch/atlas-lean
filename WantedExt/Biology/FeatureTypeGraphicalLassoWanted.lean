/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef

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

/-- Given a map assigning each isoform to its gene and one chosen isoform of each gene, the
features are one total-expression (TE) feature per gene and one isoform-ratio (IR) feature per
isoform other than its gene's chosen isoform. -/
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

/-- The centered sample covariance of features `r, c` observed on `n` samples, with
denominator `n - 1`: the first index of `X` is the feature and the second the sample. For
`n ≤ 1` the value is `0`, since division by zero gives zero. -/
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

/-- The weighted graphical lasso objective `−log det Θ + tr(SΘ) + Σ_{r,c} |Λ_rc Θ_rc|` of matrices
`S`, `Λ`, `Θ`; the penalty sums over all ordered pairs, diagonal included. It is meant for
positive definite `Θ`; elsewhere `Real.log` uses `log 0 = 0` and `log x = log |x|`. -/
noncomputable def graphicalLassoObjective {F : Type*} [Fintype F] [DecidableEq F]
    (S Λ Θ : Matrix F F ℝ) : ℝ :=
  -Real.log (Matrix.det Θ) + Matrix.trace (S * Θ) +
    ∑ r, ∑ c, |Matrix.hadamard Λ Θ r c|

def associationType : FeatureType → FeatureType → AssociationType
  | .TE, .TE => .transcription
  | .TE, .IR => .expressionSplicing
  | .IR, .TE => .expressionSplicing
  | .IR, .IR => .splicing

end WantedExt.Biology.FeatureTypeGraphicalLassoWanted
