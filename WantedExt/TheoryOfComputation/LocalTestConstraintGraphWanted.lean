/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.LocalTestWanted
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

namespace LocalTestConstraintGraphWanted

open LocalTestWanted

abbrev Labelling (P Γ R Q : Type*) := (P → Γ) × (R → Q → Γ)

def edgeEndpoints {P Γ R Q : Type*} (T : LocalTest P Γ R Q)
    (e : R × Q) : (P ⊕ R) × (P ⊕ R) :=
  (Sum.inr e.1, Sum.inl (T.query e))

def edgeSatisfied {P Γ R Q : Type*} (T : LocalTest P Γ R Q)
    (σ : Labelling P Γ R Q) (e : R × Q) : Prop :=
  T.decision e.1 (σ.2 e.1) = true ∧ σ.2 e.1 e.2 = σ.1 (T.query e)

noncomputable def violationFraction {P Γ R Q : Type*} [Fintype R] [Fintype Q]
    (T : LocalTest P Γ R Q) (σ : Labelling P Γ R Q) : ℝ := by
  classical
  exact ((Finset.univ.filter fun e : R × Q => ¬ edgeSatisfied T σ e).card : ℝ) /
    Fintype.card (R × Q)

noncomputable def unsat {P Γ R Q : Type*} [Fintype R] [Fintype Q]
    (T : LocalTest P Γ R Q) : ℝ :=
  sInf (Set.range (violationFraction T))

noncomputable def maxAcceptance {P Γ R Q : Type*} [Fintype R] [Nonempty R]
    (T : LocalTest P Γ R Q) : ℝ :=
  sSup (Set.range T.acceptanceProb)

/-- **Local tests as constraint graphs.** Let `T` have finite proof positions `P`, a finite
nonempty alphabet `Γ`, and finite nonempty seed and query spaces `R` and `Q`. Its constraint
graph has vertices `P ⊕ R`: positions carry labels in `Γ`, and seeds carry claimed tuples in
`Q → Γ`. Its edges are indexed by `R × Q`, with `edgeEndpoints T (r, i)` joining seed `r` to
position `T.query (r, i)`. Repeated queries remain distinct edges. The edge is satisfied exactly
when `T.decision r` accepts the claimed tuple and its `i`-th entry equals the position label.

The graph is satisfiable if and only if some proof has uniform acceptance probability one.
Every labelling `σ` violates at least `(1 - T.acceptanceProb σ.1) / |Q|` of the edges, where
`σ.1` is the proof on the position vertices and the fraction counts all `|R| * |Q|` edges.
Consequently, `unsat T ≥ (1 - maxAcceptance T) / |Q|`. Here `unsat T` is the infimum of the
violation fractions and `maxAcceptance T` the supremum of the proof acceptance probabilities;
finiteness and the nonempty alphabet make these an attained minimum and maximum.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009.

Source: I. Dinur, “The PCP Theorem by Gap Amplification”, *Journal of the ACM* 54(3), 2007. -/
theorem_wanted local_test_constraint_graph_wanted
    {P Γ R Q : Type*} [Fintype P] [Fintype Γ] [Nonempty Γ]
    [Fintype R] [Nonempty R] [Fintype Q] [Nonempty Q] (T : LocalTest P Γ R Q) :
    ((∃ σ : Labelling P Γ R Q, ∀ e : R × Q, edgeSatisfied T σ e) ↔
      ∃ π : P → Γ, T.acceptanceProb π = 1) ∧
    (∀ σ : Labelling P Γ R Q,
      (1 - T.acceptanceProb σ.1) / (Fintype.card Q : ℝ) ≤ violationFraction T σ) ∧
    (1 - maxAcceptance T) / (Fintype.card Q : ℝ) ≤ unsat T ∧
    IsGreatest (Set.range T.acceptanceProb) (maxAcceptance T) ∧
    IsLeast (Set.range (violationFraction T)) (unsat T)

end LocalTestConstraintGraphWanted
