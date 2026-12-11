/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetDefs

/-!
# INDEPENDENT DOMINATING SET for hereditary sat graphs: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.IndependentDominatingSetHereditarySatWanted` use, moved here
unchanged so that their proofs can import them.

Source:
I. E. Zverovich, "Satgraphs and independent domination. Part 1", Theoretical Computer Science
352(1-3) (2006), 47-56, doi:10.1016/j.tcs.2005.08.038;
ISGCI, Information System on Graph Classes and their Inclusions, class hereditary sat (gc_1218,
https://www.graphclasses.org/classes/gc_1218.html), problem Independent dominating set;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat

/-- `G` is a hereditary sat graph: for some set `A` with complement `B`, `A` is a clique, every
vertex of `B` has at most one neighbour in `B`, and there is no triangle with one vertex in `A`
and two in `B`. -/
def IsHereditarySat {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ A : Finset (Fin n), G.IsClique (A : Set (Fin n)) ∧
    (∀ v w₁ w₂, v ∉ A → w₁ ∉ A → w₂ ∉ A → G.Adj v w₁ → G.Adj v w₂ → w₁ = w₂) ∧
      ∀ a b c, a ∈ A → b ∉ A → c ∉ A → G.Adj a b → G.Adj a c → ¬ G.Adj b c

/-- Well-formedness of an instance: the parent's (a simple edge list on `Fin n`), the graph is a
hereditary sat graph, and `0 < K ≤ n`. -/
def WellFormed (i : IndependentDominatingSet.IndependentDominatingSetInstance) : Prop :=
  IndependentDominatingSet.WellFormed i ∧ IsHereditarySat (IndependentDominatingSet.Graph i) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- INDEPENDENT DOMINATING SET for hereditary sat graphs as a decision problem over bitstrings. -/
noncomputable def independentDominatingSetHereditarySatDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := IndependentDominatingSet.IndependentDominatingSetInstance) x with
  | some i => decide (WellFormed i ∧ IndependentDominatingSet.IndependentDominatingSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetHereditarySat
