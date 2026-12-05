/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConstrainedPartition.Hardness
public import CSLibExt.Complexity.NPComplete.ConstrainedPartition.Membership

/-!
# CONSTRAINED PARTITION is NP-complete

INSTANCE: a finite set `A`, a size `s(a) ∈ ℤ⁺` for each `a ∈ A`, an element `a₀ ∈ A`, a subset
`S ⊆ A`, and a positive integer `K`. QUESTION: is there a partition of `A`, i.e. a subset
`A' ⊆ A` with `∑_{a ∈ A'} s(a) = ∑_{a ∈ A - A'} s(a)`, such that at least `K` elements of `S`
are on the same side of the partition as `a₀`?

Membership: a certificate is one bit per position of `A`. The verifier checks, in polynomial time
on the raw input, that the input decodes to a well-formed instance, that the selected sizes sum to
half the total, that `a₀` is selected, and that at least `K` distinct selected positions occur in
`S`. Selecting `a₀` loses nothing, since the complement of an equal split is an equal split.

Hardness: PARTITION reduces to CONSTRAINED PARTITION by dropping the zero sizes, multiplying the
others by `4`, adding two sizes `1`, and taking `a₀ = 0 ∈ S = [0]` and `K = 1`.

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000),
entry MAXIMUM CONSTRAINED PARTITION;
D. Zuckerman, "On unapproximable versions of NP-complete problems", SIAM Journal on Computing
25 (1996), 1293-1304, doi:10.1137/S0097539794266407, Theorem 3.1, problem 20 (CONSTRAINED MAX
PARTITION);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SP12] PARTITION (the special case `a₀ ∈ S`,
`K = 1`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition

/-- **CONSTRAINED PARTITION is NP-complete.** Source: Crescenzi and Kann, MAXIMUM CONSTRAINED
PARTITION; Zuckerman (1996), problem 20. The special case `a₀ ∈ S`, `K = 1` is PARTITION, Garey
and Johnson (1979), [SP12]. -/
theorem constrainedPartition_npComplete :
    constrainedPartitionDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L constrainedPartitionDec :=
  ⟨Membership.constrainedPartitionDec_mem_NP, constrainedPartition_npHard⟩

end MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition
