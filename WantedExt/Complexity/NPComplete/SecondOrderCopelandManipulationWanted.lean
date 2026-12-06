/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SECOND-ORDER COPELAND MANIPULATION (unique winner) is NP-complete

Source:
J. J. Bartholdi III, C. A. Tovey and M. A. Trick, "The computational difficulty of manipulating
an election", Social Choice and Welfare 6 (1989), 227-241, doi:10.1007/BF00295861,
Section 4, Theorem 3 (Existence of a Winning Preference for second-order Copeland).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SecondOrderCopelandManipulationDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers)

/-!
# SECOND-ORDER COPELAND MANIPULATION (unique winner) is NP-complete

INSTANCE: a set `C` of candidates, a distinguished candidate `p ∈ C`, and a collection `V` of
sincere votes, each a strict, transitive and complete preference order on `C`.
QUESTION: is there a preference order `P` on `C` for one additional voter (the manipulator)
such that `p` is the unique winner of the election with votes `V` and `P` under second-order
Copeland?

Second-order Copeland (Bartholdi, Tovey and Trick 1989, Section 4): a candidate `a` wins the
pairwise contest against `b` when a majority of the voters prefers `a` to `b`; the Copeland
score of `a` is the number of pairwise contests `a` wins minus the number it loses; the
second-order score of `a` is the sum of the Copeland scores of the candidates `a` defeats. The
winner has the highest Copeland score, ties broken by the highest second-order score. So `p` is
the unique winner when every other candidate has a smaller Copeland score than `p`, or the same
Copeland score and a smaller second-order score.

This is Existence of a Winning Preference for second-order Copeland (Bartholdi, Tovey and
Trick, Theorem 3) in its unique-winner form. Their Section 3 question asks for a preference
that "will ensure that `c` will be the winner"; their hardness proof establishes the
unique-winner form: Theorem 3 reduces from Tournament Outcome, and the proof of Theorem 2 shows
that "there is a set of outcomes for the remaining contests `R` which will make `c` the unique
winner if-and-only-if the instance of 3,4-SAT is satisfiable". The co-winner form (`p` among
the winners) is not formalized here. Their Theorem 4 (a manipulator with given sincere
preferences and a fixed tie-breaking order among candidates) is also a different statement.

Pairwise majority is `MathlibExt.GameTheory.SocialChoice.CondorcetCycle.MajorityPrefers`
(strictly more than half of the voters strictly prefer `a` to `b`), on a profile of the shared
strict total orders `MathlibExt.Order.StrictTotalOrder`
(`MathlibExt.GameTheory.SocialChoice.ArrowWanted.Profile`). Strictly more than half preferring
`a` to `b` is the same as more voters preferring `a` to `b` than `b` to `a`, since every voter
ranks the two strictly.

Candidates are distinct natural numbers listed in `C`. A sincere vote is a list ordering the
candidates from most to least preferred, that is, a permutation of `C`. The election has the
`|V|` sincere voters, numbered in the order of `V`, plus the manipulator, the last voter; the
manipulator's order `P` is any strict total order on `C`. `V` is a list (a multiset: equal votes
may repeat).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SECOND-ORDER COPELAND MANIPULATION (unique winner) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted secondOrderCopelandManipulation_mem_NP :
    secondOrderCopelandManipulationDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SECOND-ORDER COPELAND MANIPULATION (unique winner).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bartholdi, Tovey and Trick (1989), Theorems 2 and 3. -/
public theorem_wanted satDec_polyManyOneRed_secondOrderCopelandManipulation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec secondOrderCopelandManipulationDec

end MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation
