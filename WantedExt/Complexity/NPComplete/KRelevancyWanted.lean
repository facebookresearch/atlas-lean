/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# K-RELEVANCY is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [MP7] K-RELEVANCY, p. 246, crediting
S. P. Reiss and D. P. Dobkin, "The complexity of linear programming", Report No. 69, Dept. of
Computer Science, Yale University (1976) (transformation from X3C; NP-complete in the strong
sense).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KRelevancyDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KRelevancy

open MetaMathlibExt.Complexity.NPComplete.IntegerProgramming (toInt)

/-!
# K-RELEVANCY is NP-complete

INSTANCE: a finite set `X` of pairs `(x, b)`, where `x` is an `m`-tuple of integers and `b` is an
integer, and a positive integer `K ≤ |X|`.
QUESTION: is there a subset `X' ⊆ X` with `|X'| ≤ K` such that, for all `m`-tuples `y` of
rational numbers, if `x · y ≤ b` for all `(x, b) ∈ X'`, then `x · y ≤ b` for all `(x, b) ∈ X`?

`X` is a list of constraints in the encoding of INTEGER PROGRAMMING (`IntegerProgramming.toInt`
reads an integer from a `(positive part, negative part)` pair); `WellFormed` asks the decoded
constraints to be pairwise distinct, so the list is a set and its length is `|X|`. A subset
`X'` is a set of positions in the list.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **K-RELEVANCY belongs to NP.** A certificate is the chosen set $S$ of at most $K$
constraints together with, for each constraint $(x, b)$ of $X$, nonnegative Farkas multipliers
$\lambda$ over $S$ with $\sum_k \lambda_k x_k = x$ and $\sum_k \lambda_k b_k \le b$, or a single
multiplier vector showing that $S$ has no rational solution. The multipliers can be taken basic,
so Cramer's rule bounds their size polynomially. -/
public theorem_wanted kRelevancy_mem_NP :
    kRelevancyDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to K-RELEVANCY.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MP7]; Reiss and Dobkin (1976).
-/
public theorem_wanted satDec_polyManyOneRed_kRelevancy :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kRelevancyDec

end MetaMathlibExt.Complexity.NPComplete.KRelevancy
