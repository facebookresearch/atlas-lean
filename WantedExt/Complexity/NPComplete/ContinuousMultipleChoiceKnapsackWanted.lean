/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONTINUOUS MULTIPLE CHOICE KNAPSACK is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP11] CONTINUOUS
MULTIPLE CHOICE KNAPSACK;
T. Ibaraki, "Approximate algorithms for the multiple-choice continuous knapsack
problems", Journal of the Operations Research Society of Japan 23 (1980), 28-63,
doi:10.15807/jorsj.23.28.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack

/-!
# CONTINUOUS MULTIPLE CHOICE KNAPSACK is NP-complete

INSTANCE: a finite set `U`, for each `u ∈ U` a size `s(u) ∈ ℤ⁺` and a value `v(u) ∈ ℤ⁺`, a
partition of `U` into disjoint sets `U₁, U₂, …, Uₘ`, and positive integers `B` and `K`.
QUESTION: is there a choice of a unique element `uᵢ ∈ Uᵢ`, `1 ≤ i ≤ m`, and an assignment of
rational numbers `rᵢ`, `0 ≤ rᵢ ≤ 1`, to these elements, such that `∑ rᵢ s(uᵢ) ≤ B` and
`∑ rᵢ v(uᵢ) ≥ K`?

The partition is given block by block: a list of `m` nonempty lists, block `Uᵢ` listing its
elements as (size, value) pairs. The choice is a list with one entry from each block, in block
order (`List.Forall₂ (· ∈ ·)`, the shape of CSLibExt's
`Cslib.Algorithms.Lean.MultipleChoiceKnapsack.IsSelection`), and `rᵢ` is the `i`-th entry of a
list of rationals of the same length. The problem is NP-complete in the ordinary sense for the
binary encoding of the numbers (it is solvable in pseudo-polynomial time).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **CONTINUOUS MULTIPLE CHOICE KNAPSACK belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted continuousMultipleChoiceKnapsack_mem_NP :
    continuousMultipleChoiceKnapsackDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CONTINUOUS MULTIPLE CHOICE KNAPSACK.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MP11]; Ibaraki (1980). -/
public theorem_wanted satDec_polyManyOneRed_continuousMultipleChoiceKnapsack :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec continuousMultipleChoiceKnapsackDec

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack
