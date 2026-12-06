/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsDefs

/-!
# INTEGRAL FLOW WITH HOMOLOGOUS ARCS with unit capacities: definitions

These are the definitions that the statements of
`WantedExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesWanted` use, moved here
from that module so that their proofs can import them from `CSLibExt`.

INSTANCE: a directed graph `G = (V, A)`, specified vertices `s` and `t`, capacity `c(a) = 1`
for each `a ∈ A`, a requirement `R ∈ ℤ⁺`, and a set `H ⊆ A × A` of "homologous" pairs of arcs.
QUESTION: is there a flow function `f : A → ℤ₀⁺` such that (1) `f(a) ≤ c(a)` for all `a ∈ A`,
(2) for each `v ∈ V - {s, t}`, flow is conserved at `v`, (3) for all pairs `⟨a, a'⟩ ∈ H`,
`f(a) = f(a')`, and (4) the net flow into `t` is at least `R`?

Garey and Johnson record in the comment to [ND35] that the problem "remains NP-complete if
`c(a) = 1` for all `a ∈ A`", by modifying the construction of Even, Itai and Shamir (their
reduction from 3SAT to two-commodity integral flow). With unit capacities a feasible flow is a
0-1 flow, a polynomial certificate, so the problem is in NP.

This is INTEGRAL FLOW WITH HOMOLOGOUS ARCS (`IntegralFlowHomologousArcsWanted`) restricted to
unit capacities. The instance type, the parent well-formedness
(`IntegralFlowHomologousArcs.WellFormed`: arcs on the vertices `0, ..., n - 1` without
self-loops or repeated arcs, positive capacities, `s` and `t` vertices, `0 < R`, and
`H ⊆ A × A`) and the question (`IntegralFlowHomologousArcs.IntegralFlowHomologousArcsFeasible`)
are the parent's, unchanged; the restriction adds to `WellFormed` that every arc record
`(u, v, c)` has capacity `c = 1`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND35] INTEGRAL FLOW WITH
HOMOLOGOUS ARCS, p. 215, comment ("Remains NP-complete if c(a) = 1 for all a ∈ A (by modifying
the construction in [Even, Itai, and Shamir, 1976])");
S. Even, A. Itai and A. Shamir, "On the complexity of timetable and multicommodity flow
problems", SIAM Journal on Computing 5 (1976), 691-703, doi:10.1137/0205048.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities

open IntegralFlowHomologousArcs
  (IntegralFlowHomologousArcsInstance IntegralFlowHomologousArcsFeasible)

/-- Well-formedness of an instance: a well-formed INTEGRAL FLOW WITH HOMOLOGOUS ARCS instance
in which every arc has capacity `1`. -/
def WellFormed (i : IntegralFlowHomologousArcsInstance) : Prop :=
  IntegralFlowHomologousArcs.WellFormed i ∧ ∀ a ∈ i.2.1, a.2.2 = 1

open Classical in
/-- INTEGRAL FLOW WITH HOMOLOGOUS ARCS with unit capacities as a decision problem over
bitstrings. -/
noncomputable def integralFlowHomologousArcsUnitCapacitiesDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := IntegralFlowHomologousArcsInstance) x with
  | some i => decide (WellFormed i ∧ IntegralFlowHomologousArcsFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities
