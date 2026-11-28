/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# WEIGHTED RADIUS with 0/1 lengths and K = 1 is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT65] WEIGHTED DIAMETER (p. 205),
comment "If C consists entirely of 0's and 1's, then both the diameter and radius versions are
solvable in polynomial time for trees, but are NP-complete for general graphs, even if K is fixed
at 2 (diameter) or 1 (radius)" (credited there to Perl and Zaks, 1978);
Y. Perl and S. Zaks, "On the complexity of edge labelings for trees", Theoretical Computer
Science 19 (1982), 1-16, doi:10.1016/0304-3975(82)90011-1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.WeightedRadiusTreesWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne

open MetaMathlibExt.Complexity.NPComplete.WeightedDiameter (WeightedDiameterInstance)

/-!
# WEIGHTED RADIUS with 0/1 lengths and K = 1 is NP-complete

INSTANCE: a graph `G = (V, E)` and a collection `C` of `|E|` integers, each `0` or `1`.
QUESTION: is there a one-to-one function `f : E → C` such that, if `f(e)` is taken as the length
of edge `e`, then `G` has radius `1` or less, i.e., there is a vertex `c ∈ V` such that every
`v ∈ V` is joined to `c` by a path in `G` of length `1` or less?

This is the radius version of WEIGHTED DIAMETER ([GT65], `WeightedDiameterWanted`) on general
graphs, restricted to collections `C` consisting entirely of `0`s and `1`s and to the bound
`K = 1`. The instance type and `WeightedDiameter.WellFormed` (a simple edge list on `Fin n`,
`|C| = |E|`, `0 < K`) are the parent's, and the question is
`WeightedRadiusTrees.WeightedRadiusFeasible` (some rearrangement `ℓ` of `C` and some centre `c`
joined to every vertex by a path of length at most `K`), all unchanged; `WellFormed` adds that
every member of `C` is `0` or `1` and that `K = 1`. Garey and Johnson record that this restriction
is solvable in polynomial time for trees. The empty graph has no centre, so it is a no-instance.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- Well-formedness of an instance: the parent's (a simple edge list on `Fin n`, `|C| = |E|`,
`0 < K`), every member of `C` is `0` or `1`, and `K = 1`. -/
def WellFormed (i : WeightedDiameterInstance) : Prop :=
  WeightedDiameter.WellFormed i ∧ (∀ c ∈ i.2.2.1, c = 0 ∨ c = 1) ∧ i.2.2.2 = 1

open Classical in
/-- WEIGHTED RADIUS with 0/1 lengths and `K = 1` as a decision problem over bitstrings. -/
noncomputable def weightedRadiusZeroOneDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := WeightedDiameterInstance) x with
  | some i => decide (WellFormed i ∧ WeightedRadiusTrees.WeightedRadiusFeasible i)
  | none => false

/-- **WEIGHTED RADIUS with 0/1 lengths belongs to NP for `K = 1`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted weightedRadiusZeroOne_mem_NP :
    weightedRadiusZeroOneDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to WEIGHTED RADIUS with 0/1 lengths for `K = 1`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT65], comment (Perl and Zaks,
1978). -/
public theorem_wanted satDec_polyManyOneRed_weightedRadiusZeroOne :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec weightedRadiusZeroOneDec

end MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne
