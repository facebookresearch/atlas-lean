/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Conditional clade probability estimate of tree posteriors -/

@[expose] public section

namespace WantedExt.Biology.ConditionalCladeProbabilityWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped ENNReal

/-- The clades and internal clade splits of a planar drawing. -/
def drawingData {α : Type*} [DecidableEq α] :
    PlaneTree α → Finset (Finset α) × Finset (Finset α × Sym2 (Finset α))
  | .leaf a => ({{a}}, ∅)
  | .node l r =>
      (insert (l.leaves + r.leaves).toFinset ((drawingData l).1 ∪ (drawingData r).1),
       insert ((l.leaves + r.leaves).toFinset, s(l.leaves.toFinset, r.leaves.toFinset))
         ((drawingData l).2 ∪ (drawingData r).2))

private theorem drawingData_swap {α : Type*} [DecidableEq α] {s t : PlaneTree α}
    (h : PlaneTree.Swap s t) : drawingData s = drawingData t := by
  induction h with
  | root l r =>
      simp [drawingData, add_comm, Finset.union_comm, Sym2.eq_swap]
  | left r h ih => simp only [drawingData, swap_leaves h, ih]
  | right l h ih => simp only [drawingData, swap_leaves h, ih]

/-- Equivalent planar drawings have the same clades and unordered internal splits. -/
theorem drawingData_equiv {α : Type*} [DecidableEq α] {s t : PlaneTree α}
    (h : Relation.EqvGen PlaneTree.Swap s t) : drawingData s = drawingData t := by
  induction h with
  | rel s t h => exact drawingData_swap h
  | refl => rfl
  | symm s t h ih => exact ih.symm
  | trans s t v h h' ih ih' => exact ih.trans ih'

/-- Clades and unordered internal splits, independent of the planar drawing. -/
def treeData {α : Type*} [DecidableEq α] {X : Finset α} :
    RootedBinaryTree X → Finset (Finset α) × Finset (Finset α × Sym2 (Finset α)) :=
  Quotient.lift (fun t => drawingData t.1) (fun _ _ h => drawingData_equiv h)

/-- A candidate is amalgamable when each of its clades occurs in some sampled tree.
Its splits need not themselves have been observed. -/
def Amalgamable {α : Type*} [DecidableEq α] {X : Finset α} {N : ℕ}
    (sample : Fin N → RootedBinaryTree X) (T : RootedBinaryTree X) : Prop :=
  ∀ γ ∈ (treeData T).1, ∃ i : Fin N, γ ∈ (treeData (sample i)).1

/-- Empirical frequency of an unordered internal split conditional on its parent clade.
For an unobserved clade the quotient is totalized to zero. -/
noncomputable def conditionalCladeFrequency {α : Type*} [DecidableEq α] {X : Finset α}
    {N : ℕ} (sample : Fin N → RootedBinaryTree X)
    (γ : Finset α) (split : Sym2 (Finset α)) : ℝ≥0∞ :=
  ((Finset.univ.filter fun i => (γ, split) ∈ (treeData (sample i)).2).card : ℝ≥0∞) /
    ((Finset.univ.filter fun i => γ ∈ (treeData (sample i)).1).card : ℝ≥0∞)

/-- Product of empirical conditional frequencies, one factor for each internal clade. -/
noncomputable def cladeProduct {α : Type*} [DecidableEq α] {X : Finset α} {N : ℕ}
    (sample : Fin N → RootedBinaryTree X) (T : RootedBinaryTree X) : ℝ≥0∞ :=
  ∏ split ∈ (treeData T).2, conditionalCladeFrequency sample split.1 split.2

/-- All clades appearing in the sample. -/
def observedClades {α : Type*} [DecidableEq α] {X : Finset α} {N : ℕ}
    (sample : Fin N → RootedBinaryTree X) : Finset (Finset α) :=
  Finset.univ.biUnion fun i => (treeData (sample i)).1

/-- The observed unordered splits of a specified parent clade, without multiplicities. -/
def observedSplits {α : Type*} [DecidableEq α] {X : Finset α} {N : ℕ}
    (sample : Fin N → RootedBinaryTree X) (γ : Finset α) : Finset (Sym2 (Finset α)) :=
  ((Finset.univ.biUnion fun i => (treeData (sample i)).2).filter
    fun split => split.1 = γ).image Prod.snd

/-- The tree context outside the subtree rooted at `γ`: ancestral splits and the splits
of other branches. The split at `γ` and all its descendant splits are omitted. -/
def outsideSplits {α : Type*} [DecidableEq α] {X : Finset α}
    (γ : Finset α) (T : RootedBinaryTree X) : Finset (Finset α × Sym2 (Finset α)) :=
  (treeData T).2.filter fun split => ¬ split.1 ⊆ γ

/-- Exact posterior probability of an unordered split conditional on its parent clade.
A clade with zero posterior probability has conditional probability zero. -/
noncomputable def posteriorConditionalCladeProbability {α : Type*} [DecidableEq α]
    {X : Finset α} (μ : PMF (RootedBinaryTree X))
    (γ : Finset α) (split : Sym2 (Finset α)) : ℝ≥0∞ :=
  μ.toOuterMeasure {T | (γ, split) ∈ (treeData T).2} /
    μ.toOuterMeasure {T | γ ∈ (treeData T).1}

/-- Given that a nonsingleton clade is present, its split and its outside tree context
are independent. This is the event-mass identity for conditional independence, with
denominators cleared; no condition is imposed at a zero-probability clade. -/
def ConditionalCladeIndependent {α : Type*} [DecidableEq α] {X : Finset α}
    (μ : PMF (RootedBinaryTree X)) : Prop :=
  ∀ (γ : Finset α), γ ⊆ X → 2 ≤ γ.card →
    ∀ (split : Sym2 (Finset α)) (context : Finset (Finset α × Sym2 (Finset α))),
      μ.toOuterMeasure {T | (γ, split) ∈ (treeData T).2 ∧ outsideSplits γ T = context} *
          μ.toOuterMeasure {T | γ ∈ (treeData T).1} =
        μ.toOuterMeasure {T | (γ, split) ∈ (treeData T).2} *
          μ.toOuterMeasure {T | γ ∈ (treeData T).1 ∧ outsideSplits γ T = context}

/-- Product of exact posterior conditional split probabilities over internal clades. -/
noncomputable def posteriorCladeProduct {α : Type*} [DecidableEq α] {X : Finset α}
    (μ : PMF (RootedBinaryTree X)) (T : RootedBinaryTree X) : ℝ≥0∞ :=
  ∏ split ∈ (treeData T).2, posteriorConditionalCladeProbability μ split.1 split.2

/-- A nonnegative score that factorizes into local weights at internal clade splits. -/
noncomputable def scoreProduct {α : Type*} [DecidableEq α] {X : Finset α}
    (w : Finset α → Sym2 (Finset α) → ℝ≥0∞) (T : RootedBinaryTree X) : ℝ≥0∞ :=
  ∏ split ∈ (treeData T).2, w split.1 split.2

/-- The product of the two child-clade values, independent of their order. -/
noncomputable def childProduct {α : Type*} (R : Finset α → ℝ≥0∞)
    (split : Sym2 (Finset α)) : ℝ≥0∞ :=
  Sym2.lift ⟨fun A B => R A * R B, fun A B => mul_comm (R A) (R B)⟩ split

/-- Finite evaluation of the observed-clade recursion. `maximize = false` sums split
contributions; `maximize = true` takes their maximum. Singleton clades have value one,
and at depth zero every other clade has value zero. -/
noncomputable def cladeSteps {α : Type*} [DecidableEq α] {X : Finset α} {N : ℕ}
    (sample : Fin N → RootedBinaryTree X)
    (w : Finset α → Sym2 (Finset α) → ℝ≥0∞) (maximize : Bool) :
    ℕ → Finset α → ℝ≥0∞
  | 0, γ => if γ.card = 1 then 1 else 0
  | n + 1, γ =>
      if γ.card = 1 then 1 else
        let term := fun split => conditionalCladeFrequency sample γ split * w γ split *
          childProduct (cladeSteps sample w maximize n) split
        if maximize then (observedSplits sample γ).sup term
        else ∑ split ∈ observedSplits sample γ, term split

/-- The sum or maximum recursion evaluated with the clade cardinality as a depth bound.
Observed splits have nonempty disjoint children of smaller cardinality. -/
noncomputable def cladeRecursion {α : Type*} [DecidableEq α] {X : Finset α} {N : ℕ}
    (sample : Fin N → RootedBinaryTree X)
    (w : Finset α → Sym2 (Finset α) → ℝ≥0∞) (maximize : Bool) (γ : Finset α) : ℝ≥0∞ :=
  cladeSteps sample w maximize γ.card γ

/-- The conditional clade probability (CCP) estimate for a nonempty finite sample of
rooted binary trees on a nonempty finite taxon set is a PMF on amalgamable trees, with
mass equal to the product of empirical conditional split frequencies. Those frequencies
sum to one at each observed internal clade. A candidate with an unobserved split has
mass zero; a one-taxon tree has the empty product, one. Leaf labels occur exactly once,
and internal nodes have two nonempty child clades. Sample nonemptiness is required.

For every posterior satisfying conditional clade independence, its mass at every tree
equals the product of its exact conditional split probabilities. The empirical product
is the plug-in estimate obtained by replacing these probabilities with sample frequencies;
no independence assumption is needed for the empirical estimate to normalize.

For every nonnegative factorizing score, the weighted sum and maximum over amalgamable
trees equal the two observed-clade recursions at the full taxon set. Singleton values are
one. Each internal value sums, or maximizes, frequency times local weight times the two
child values. Every observed child is smaller than its parent, so clade-size evaluation
requires no enumeration of trees. The supremum is attained. The unit score gives root
sum one. Nonnegative weights include reconciliation likelihoods; this condition is
needed for the multiplicative maximum recursion.

Sources: B. Larget, "The estimation of tree posterior probabilities using conditional
clade probability distributions", Systematic Biology 62 (2013), 501–511,
https://doi.org/10.1093/sysbio/syt014; G. J. Szöllősi, E. Tannier, V. Daubin and B. Boussau,
"The inference of gene trees with species trees" (2015), Figure 6 and the section on
amalgamation of reconciled gene trees, https://doi.org/10.1093/sysbio/syu048;
S. Höhna and A. J. Drummond, "Guided tree topology proposals for Bayesian phylogenetic
inference", Systematic Biology 61 (2012), 1–11, https://doi.org/10.1093/sysbio/syr074. -/
public def_wanted conditionalCladeProbabilityEstimate {α : Type*} [DecidableEq α]
    (X : Finset α) (hX : X.Nonempty) (N : ℕ) (hN : 0 < N)
    (sample : Fin N → RootedBinaryTree X) :
    {p : PMF {T : RootedBinaryTree X // Amalgamable sample T} //
      (∀ T : {T : RootedBinaryTree X // Amalgamable sample T},
        p T = cladeProduct sample T.1) ∧
      (∀ γ ∈ observedClades sample, 2 ≤ γ.card →
        ∑ split ∈ observedSplits sample γ, conditionalCladeFrequency sample γ split = 1) ∧
      (∀ μ : PMF (RootedBinaryTree X), ConditionalCladeIndependent μ →
        ∀ T : RootedBinaryTree X, μ T = posteriorCladeProduct μ T) ∧
      (∀ γ ∈ observedClades sample, ∀ A B : Finset α,
        s(A, B) ∈ observedSplits sample γ →
          A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = γ ∧
            A.card < γ.card ∧ B.card < γ.card) ∧
      (∀ w : Finset α → Sym2 (Finset α) → ℝ≥0∞,
        (∀ (maximize : Bool) γ, γ ∈ observedClades sample →
          cladeRecursion sample w maximize γ =
            if γ.card = 1 then 1 else
              let term := fun split => conditionalCladeFrequency sample γ split * w γ split *
                childProduct (cladeRecursion sample w maximize) split
              if maximize then (observedSplits sample γ).sup term
              else ∑ split ∈ observedSplits sample γ, term split) ∧
        ((∑' T : {T : RootedBinaryTree X // Amalgamable sample T},
          p T * scoreProduct w T.1) = cladeRecursion sample w false X) ∧
        ((⨆ T : {T : RootedBinaryTree X // Amalgamable sample T},
          p T * scoreProduct w T.1) = cladeRecursion sample w true X) ∧
        (∃ T : {T : RootedBinaryTree X // Amalgamable sample T},
          p T * scoreProduct w T.1 = cladeRecursion sample w true X)) ∧
      cladeRecursion sample (fun _ _ => 1) false X = 1}

end WantedExt.Biology.ConditionalCladeProbabilityWanted
