/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# THREE-DIMENSIONAL STABLE MATCHING is NP-complete

Source:
C. Ng and D. S. Hirschberg, "Three-dimensional stable matching problems", SIAM Journal on
Discrete Mathematics 4 (1991), 245-252, doi:10.1137/0404023;
problem definition as restated by R. Ostrovsky and W. Rosenbaum, "It's not easy being three:
the approximability of three-dimensional stable matching problems", arXiv:1412.1130 (2014),
Section 2.1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeDimensionalStableMatchingDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching

/-!
# THREE-DIMENSIONAL STABLE MATCHING is NP-complete

The three-gender stable marriage problem (3GSM). INSTANCE: three disjoint sets `A` (women),
`B` (men) and `D` (dogs) with `|A| = |B| = |D| = n`; every woman `a ∈ A` has a strict total
order over the pairs `B × D`, every man over `A × D`, and every dog over `A × B`. A family is a
triple `abd` with `a ∈ A`, `b ∈ B`, `d ∈ D`; a marriage is a set of `n` pairwise disjoint
families, so that every agent lies in exactly one family. A triple `abd` is unstable for a
marriage `M` if `a`, `b` and `d` each strictly prefer the triple `abd` to their assigned family
in `M`: `a` prefers `bd` to its partners in `M`, `b` prefers `ad` to its partners, and `d`
prefers `ab` to its partners. QUESTION: is there a stable marriage, i.e., a marriage with no
unstable triple?

The agents of each gender are `0, ..., n - 1`. An agent's preference is the list of all `n²`
pairs of agents of the other two genders, each exactly once, from most to least preferred, so
`x` is preferred to `y` when `x` occurs before `y`. A marriage is given by two bijections
`μ ν : Fin n ≃ Fin n`: woman `a` is in the family `(a, μ a, ν a)`. Then man `b` is in the family
of woman `μ⁻¹ b` and dog `d` in the family of woman `ν⁻¹ d`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP` (`threeDimensionalStableMatching_mem_NP`) and a polynomial-time many-one
reduction `Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`), in
`satDec_polyManyOneRed_threeDimensionalStableMatching`. `Cslib.Complexity.NPHard.of_polyManyOneRed`,
applied to `Cslib.Complexity.CookLevin.Hardness.satDec_npHard`, turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership.
-/

/-- **THREE-DIMENSIONAL STABLE MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted threeDimensionalStableMatching_mem_NP :
    threeDimensionalStableMatchingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to THREE-DIMENSIONAL STABLE MATCHING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Ng and Hirschberg (1991). -/
public theorem_wanted satDec_polyManyOneRed_threeDimensionalStableMatching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeDimensionalStableMatchingDec

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching
