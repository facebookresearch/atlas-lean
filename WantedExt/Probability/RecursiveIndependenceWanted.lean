/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.RecursiveIndependence
public import MathlibExt.Probability.Statistics.RecursiveIndependenceConsistency
public import CSLibExt.MachineLearning.GraphicalModels.DSeparation
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Population theorems for recursive independence testing

Nilsson, Peña, Björkegren and Tegnér, *Detecting multivariate differentially expressed genes*,
BMC Bioinformatics 8 (2007), 150, Eq. (2), Theorems 1–3 and Supplement 1.

Peña, Nilsson, Björkegren and Tegnér, *Identifying the Relevant Nodes Without Learning
the Model*, Proc. UAI (2006), arXiv:1206.6847, Theorem 5, give a sufficient condition for
pointwise closure under conditioning:
the full remaining vector has the same independencies in every stratum. The closure statements
below use strictly positive finite discrete laws. Theorem 6 of that reference concerns
Lebesgue measure on multinomial DAG parameters; it is not a statement about draws of the
conditioning coordinates and is not formalized here.
-/

@[expose] public section

namespace MathlibExt.Probability.RecursiveIndependence

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.GraphicalModels

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]

/-- For a PCWT joint law, a predictor is conditionally relevant in some context exactly when
it is reachable from the response through pairwise *unconditional* dependencies (Theorem 1).
This is not a criterion for necessity in a minimal predictor. -/
theorem_wanted relevant_iff_marginal_path (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (ν : ∀ i, Measure (E i)) [∀ i, SigmaFinite (ν i)] (h : IsPCWT μ ν) (y k : V) :
    Relevant μ y k ↔ k ≠ y ∧ Relation.ReflTransGen (MarginalEdge μ) y k

/-- Statistical form of the consistency conclusion. With a fixed set of predictors and a
PCWT law, the probability of any disagreement between RIT and the set defined by Eq. (2)
tends to zero when every marginal decision (nulls and alternatives) is consistent. -/
theorem_wanted tendsto_relevance_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (ν : ∀ i, Measure (E i))
    [∀ i, SigmaFinite (ν i)] (hp : IsPCWT μ ν) (y : V)
    (P : ℕ → Measure Ω) [∀ m, IsProbabilityMeasure (P m)]
    (test : ℕ → Ω → V → V → Bool) (output : ℕ → Ω → Finset V)
    (run : ∀ m ω, ∃ c, SearchRun (test m ω) {y} (Finset.univ.erase y) (output m ω) c)
    (consistent : ∀ i j, Filter.Tendsto (fun m => P m {ω |
      ¬ (test m ω i j = true ↔ MarginalEdge μ i j)}) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => P m {ω | ∃ k, ¬ (k ∈ output m ω ↔ Relevant μ y k)})
      Filter.atTop (nhds 0)

/-- A positive law faithful to a DAG is PCWT (Theorem 2). Faithfulness is the equivalence
between conditional independence and d-separation for every disjoint triple, not just the
one-way global Markov property. -/
theorem_wanted isPCWT_of_faithful (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (ν : ∀ i, Measure (E i)) [∀ i, SigmaFinite (ν i)] (h₁ : μ ≪ Measure.pi ν)
    (h₂ : Measure.pi ν ≪ μ) (G : Digraph V) (hG : G.IsAcyclic)
    (hf : ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
      (BlockCI μ A B S ↔ DSeparated G (A : Set V) (B : Set V) S)) : IsPCWT μ ν

section FiniteTables

variable [Nonempty V] [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  [∀ i, DiscreteMeasurableSpace (E i)]

/-- Marginal clause of Peña et al., Theorem 5, for positive finite tables. Retaining an
arbitrary block preserves PCWT; no context-invariance assumption is needed. Counting measure
on each coordinate makes positivity a requirement on every joint cell. -/
theorem_wanted isPCWT_marginal (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (h : IsPCWT μ (fun _ => Measure.count)) (K : Finset V) :
    IsPCWT (μ.map K.restrict) (fun _ => Measure.count)

/-- Conditional clause of Peña et al., Theorem 5, for positive finite tables. Suppose the
conditional law of the **entire complement** of `T` has the same conditional independencies
at all assignments of `T`. Then at each assignment the conditional law is PCWT. Each
assignment has positive mass in this discrete setting. Further coordinates can subsequently
be omitted by the marginal clause. Context invariance is a sufficient hypothesis. -/
theorem_wanted isPCWT_conditional_of_invariant (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (h : IsPCWT μ (fun _ => Measure.count)) (T : Finset V) :
    let K := Tᶜ
    let κ := condDistrib (K.restrict (π := E)) T.restrict μ
    (∀ t u : (∀ i : T, E i), ∀ A B C : Finset K, Disjoint A B → Disjoint A C → Disjoint B C →
      (BlockCI (κ t) A B C ↔ BlockCI (κ u) A B C)) →
    ∀ t : (∀ i : T, E i), IsPCWT (κ t) (fun _ => Measure.count)

end FiniteTables

end MathlibExt.Probability.RecursiveIndependence
