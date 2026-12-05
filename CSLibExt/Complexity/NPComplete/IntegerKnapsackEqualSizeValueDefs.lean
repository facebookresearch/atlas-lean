/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.UnboundedKnapsackDefs

/-!
# INTEGER KNAPSACK with `s(u) = v(u)`: definitions

These are the definitions that the `theorem_wanted` statement of
`WantedExt.Complexity.NPComplete.IntegerKnapsackEqualSizeValueWanted` uses, moved here from that
module so that its proof can import them from `CSLibExt`.

INSTANCE: a finite set `U`, for each `u ∈ U` a size `s(u) ∈ Z⁺` and a value `v(u) ∈ Z⁺` with
`s(u) = v(u)`, and positive integers `B` and `K`.
QUESTION: is there an assignment of a non-negative integer `c(u)` to each `u ∈ U` such that
`∑_{u ∈ U} c(u) · s(u) ≤ B` and such that `∑_{u ∈ U} c(u) · v(u) ≥ K`?

This is the restriction of [MP10] INTEGER KNAPSACK stated in its comment. INTEGER KNAPSACK is
`CSLibExt.Complexity.NPComplete.UnboundedKnapsackDefs` (items as `(s(u), v(u))` pairs, the
capacity `B`, the target `K`; multiplicities `c(u)` as a list of naturals); its instance type and
`UnboundedKnapsackFeasible` are reused unchanged. That module has no well-formedness condition
(it admits zero sizes and bounds); here `WellFormed` states the source's instance class: every
item has `s(u) = v(u)` and `s(u) > 0`, and `B, K > 0`. Numbers use the binary encoding (the
problem is solvable in pseudo-polynomial time, as the comment notes).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP10] INTEGER KNAPSACK, comment
(p. 247): "Remains NP-complete if `s(u) = v(u)` for all `u ∈ U`" (reference of the entry:
[Lueker, 1975], G. S. Lueker, "Two NP-complete problems in nonnegative integer programming",
Report 178, Computer Science Laboratory, Princeton University (1975); transformation from
SUBSET SUM).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegerKnapsackEqualSizeValue

open UnboundedKnapsack (UnboundedKnapsackInstance UnboundedKnapsackFeasible)

/-- Well-formedness of an instance: every item `(s(u), v(u))` has `s(u) = v(u)` and
`0 < s(u)`, and `B` and `K` are positive. -/
def WellFormed (i : UnboundedKnapsackInstance) : Prop :=
  (∀ u ∈ i.1, u.1 = u.2 ∧ 0 < u.1) ∧ 0 < i.2.1 ∧ 0 < i.2.2

open Classical in
/-- INTEGER KNAPSACK with `s(u) = v(u)` as a decision problem over bitstrings. -/
noncomputable def integerKnapsackEqualSizeValueDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := UnboundedKnapsackInstance) x with
  | some i => decide (WellFormed i ∧ UnboundedKnapsackFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IntegerKnapsackEqualSizeValue
