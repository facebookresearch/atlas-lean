/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NUMERICAL MATCHING WITH TARGET SUMS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SP17] NUMERICAL MATCHING WITH
TARGET SUMS, p. 224 ("Reference: Transformation from NUMERICAL 3-DIMENSIONAL MATCHING.
Comment: NP-complete in the strong sense, but solvable in polynomial time if
B₁ = B₂ = ⋯ = B_m.").
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NumericalMatchingWithTargetSumsDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums

/-!
# NUMERICAL MATCHING WITH TARGET SUMS is NP-complete

INSTANCE: disjoint sets `X` and `Y`, each containing `m` elements, a size `s(a) ∈ ℤ⁺` for each
element `a ∈ X ∪ Y`, and a target vector `⟨B₁, B₂, …, B_m⟩` with positive integer entries.
QUESTION: can `X ∪ Y` be partitioned into `m` disjoint sets `A₁, A₂, …, A_m`, each containing
exactly one element from each of `X` and `Y`, such that, for `1 ≤ i ≤ m`,
`∑_{a ∈ A_i} s(a) = B_i`?

The elements of `X` and of `Y` are each indexed by `Fin m`, one per listed size. A partition
of the stated kind is `A_k = {x_{σ k}, y_{τ k}}` for permutations `σ` and `τ` of `Fin m`.
NP-complete in the strong sense; all numbers use the binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- **NUMERICAL MATCHING WITH TARGET SUMS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted numericalMatchingWithTargetSums_mem_NP :
    numericalMatchingWithTargetSumsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to NUMERICAL MATCHING WITH TARGET SUMS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SP17]. -/
public theorem_wanted satDec_polyManyOneRed_numericalMatchingWithTargetSums :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec numericalMatchingWithTargetSumsDec

end MetaMathlibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums
