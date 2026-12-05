/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
public import CSLibExt.Complexity.NPComplete.MaxCutDefs

/-!
# MAX CUT on interval graphs: definitions

The definitions that the statements of `WantedExt.Complexity.NPComplete.MaxCutIntervalGraphsWanted`
use, moved here so that their proofs can import them.

INSTANCE: an interval graph `G = (V, E)` (simple, undirected) and an integer `k` with
`1 ≤ k ≤ |E|`. QUESTION: does `G` have a cut of size at least `k`, i.e. a partition of `V` into
`A` and `B` with at least `k` edges between `A` and `B`? (Adhikary, Bose, Mukherjee and Roy,
Section 2, decision version of Max Cut; Theorem 1: Max Cut is NP-complete on interval graphs.)

The instance, the simple-edge-list conditions, and the question are those of MAXIMUM CUT
(`CSLibExt.Complexity.NPComplete.MaxCutDefs`, whose question counts edges), reused here as
in `SimpleMaxCutDegreeThreeWanted`. An interval graph is the intersection graph of closed
intervals on the real line, the repository's `IntervalGraphCompletion.IsIntervalGraph` (also
used by `AchromaticNumberIntervalGraphsWanted`), applied to `Cslib.Complexity.Karp.edgeGraph`.
The edge list has no repeated edge, so `|E|` is its length.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
R. Adhikary, K. Bose, S. Mukherjee and B. Roy, "Complexity of maximum cut on interval graphs",
Discrete & Computational Geometry 70(2) (2023), 307-322, doi:10.1007/s00454-022-00472-y
(SoCG 2021; preprint arXiv:2006.00061).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutIntervalGraphs

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion (IsIntervalGraph)

/-- An instance: the vertex count `n`, the edge list, and the bound `k`; this is the MAXIMUM
CUT instance type. -/
abbrev MaxCutIntervalGraphsInstance := MaxCutInstance

/-- Well-formedness of an instance: a well-formed MAXIMUM CUT instance (a simple edge list on
the vertices `0, ..., n - 1`) whose graph is an interval graph, and `1 ≤ k ≤ |E|`. -/
def WellFormed (i : MaxCutIntervalGraphsInstance) : Prop :=
  MaxCut.WellFormed i ∧ IsIntervalGraph (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧
    1 ≤ i.2.2 ∧ i.2.2 ≤ i.2.1.length

/-- A partition `A = S`, `B = V - S` with at least `k` edges between the two sets (the MAXIMUM
CUT question). -/
def MaxCutIntervalGraphsFeasible (i : MaxCutIntervalGraphsInstance) : Prop :=
  MaxCutFeasible i

open Classical in
/-- MAX CUT on interval graphs as a decision problem over bitstrings. -/
noncomputable def maxCutIntervalGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MaxCutIntervalGraphsInstance) x with
  | some i => decide (WellFormed i ∧ MaxCutIntervalGraphsFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MaxCutIntervalGraphs
