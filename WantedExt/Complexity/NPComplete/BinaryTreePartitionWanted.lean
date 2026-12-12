/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.BinaryTreePartitionDefs

/-!
# Strong NP-completeness of BINARY TREE PARTITION

A BINARY TREE PARTITION instance is a finite list of positive integer weights. The question is
whether its indexed weights form a rooted full binary tree in which every internal node is the sum
of its two children. `BinaryTreePartitionFeasible` reuses the proved tree model and conflict-free
triangle characterization in `MathlibExt.Combinatorics.Tree.BinaryTreePartition`.

The source proves strong NP-completeness by reduction from NUMERICAL MATCHING WITH TARGET SUMS. The
concrete instance map is `numericalMatchingReduction`: for `m` entries and `c = 4(m + 1)`, it sends
`x`, `y`, and target values `b` to `cx + 1`, `cy + 3`, and `cb + 4`, and appends the cumulative sums
of the transformed targets after the first. The residue classes force every transformed `x` to be
paired with a transformed `y` below a transformed target; the cumulative targets make the remaining
chain.

Strong NP-completeness is stated for `unaryBinaryTreePartitionDec`, where every numeric weight is a
list of `true`s. On well-formed nonempty inputs, `unaryNumericalMatchingReduction` is the same
explicit construction on unary source numbers. It maps the valid empty source instance to the
singleton yes-instance and every malformed source encoding to the empty no-instance, preserving the
concrete languages on all inputs. A nonempty output has `4m - 1` weights, and
`unaryNumericalMatchingReduction_size` records a concrete cubic bound on every unary output. Thus
the formal statement does not conflate ordinary binary-encoded NP-completeness with strong
NP-completeness.

Following `WantedExt/README.md`, membership in NP and hardness are separate target statements. The
hardness leaf is SAT, an already-proved NP-complete language; the source construction is obtained by
composing a strong reduction to NUMERICAL MATCHING WITH TARGET SUMS with the concrete map above.

Source: I. Hajirasouliha, A. Mahmoody and B. J. Raphael, *A combinatorial approach for analyzing
intra-tumor heterogeneity from high-throughput sequencing data*, Bioinformatics 30 (2014),
Theorems 3--5, <https://doi.org/10.1093/bioinformatics/btu284>.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryTreePartition

/-- **Correctness of the total unary numerical-matching reduction.** The reduction preserves the
concrete decision languages on every decoded instance, malformed ones included. A well-formed
nonempty instance uses the source construction; the valid empty instance maps to the singleton
BINARY TREE PARTITION yes-instance, and a malformed instance maps to the empty no-instance. Every
output is a well-formed unary BINARY TREE PARTITION instance.

Source: Hajirasouliha, Mahmoody and Raphael (2014), Theorem 5 and its proof for nonempty instances;
the empty and malformed boundary cases follow directly from the concrete decision languages. -/
public theorem_wanted unaryNumericalMatchingReduction_spec
    (i : UnaryNumericalMatchingInstance) :
    UnaryWellFormed (unaryNumericalMatchingReduction i) ∧
      ((UnaryNumericalMatchingWellFormed i ∧ UnaryNumericalMatchingFeasible i) ↔
        UnaryBinaryTreePartitionFeasible (unaryNumericalMatchingReduction i))

/-- **The explicit strong reduction has polynomial unary output size.** The structural size of the
output is at most a cubic polynomial in the structural size of the unary numerical-matching input.
The source proves only that its nonempty construction is polynomial; it does not prove the literal
constant `16` below. That intentionally loose bound is derived for this formal model and covers all
three transformed blocks, the cumulative target block, one unit of outer-list overhead per output
weight, the singleton empty-input output, and malformed inputs. -/
public theorem_wanted unaryNumericalMatchingReduction_size (i : UnaryNumericalMatchingInstance) :
    unaryBinaryTreePartitionSize (unaryNumericalMatchingReduction i) ≤
      16 * (unaryNumericalMatchingSize i + 1) ^ 3

/-- **Unary BINARY TREE PARTITION belongs to NP.** A certificate is the parent--children relation on
the weight indices. Its size is polynomial in the explicit list of unary weights, and positivity,
the rooted full-binary-tree conditions, and every children-sum equality are checked in polynomial
time. -/
public theorem_wanted unaryBinaryTreePartitionDec_mem_NP :
    unaryBinaryTreePartitionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to unary BINARY TREE PARTITION.** There is a polynomial-time many-one reduction
from SAT to the unary-weight decision problem that preserves the answer on every bitstring. Since
the target's numeric values are written in unary, this is the strong NP-hardness statement.

Source: Hajirasouliha, Mahmoody and Raphael (2014), Theorem 5 and its proof; Garey and Johnson,
*Computers and Intractability* (1979), problem SP17 for the strong NP-completeness of NUMERICAL
MATCHING WITH TARGET SUMS. -/
public theorem_wanted satDec_polyManyOneRed_unaryBinaryTreePartitionDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec unaryBinaryTreePartitionDec

end MetaMathlibExt.Complexity.NPComplete.BinaryTreePartition
