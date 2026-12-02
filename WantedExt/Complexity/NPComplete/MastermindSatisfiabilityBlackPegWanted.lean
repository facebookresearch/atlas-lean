/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MASTERMIND SATISFIABILITY with black-peg results is NP-complete

Source:
M. T. Goodrich, "On the algorithmic complexity of the Mastermind game with black-peg
results", Information Processing Letters 109(13) (2009), 675-678,
doi:10.1016/j.ipl.2009.02.021, arXiv:0904.4911 (Section 2, Theorem 1).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPegDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg

open MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability (blackPegs)

/-!
# MASTERMIND SATISFIABILITY with black-peg results is NP-complete

Goodrich's single-count (black-peg) Mastermind satisfiability. Codes are vectors of length
`N` over an alphabet of `K` colors, and a guess `Vᵢ` is scored only by its black count
`b(Vᵢ) = |{j : Vᵢ[j] = V[j]}|`, the number of positions where it matches the hidden vector
`V` (`MastermindSatisfiability.blackPegs`, the black half of the double-count score).

INSTANCE: a sequence of guesses `V₁, …, V_m` of length `N` over `K` colors, with responses
`b(V₁), …, b(V_m)`. QUESTION: is there a vector `V` that satisfies all of these responses?

Colors are `0, …, K - 1`. A guess is a list of `N` colors; the hidden vector is a function
`Fin N → Fin K`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MASTERMIND SATISFIABILITY with black-peg results belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted mastermindSatisfiabilityBlackPeg_mem_NP :
    mastermindSatisfiabilityBlackPegDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MASTERMIND SATISFIABILITY with black-peg results.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Goodrich (2009), Theorem 1 (membership: guess `V` and check
every response; hardness: a reduction from 3-DIMENSIONAL MATCHING). -/
public theorem_wanted satDec_polyManyOneRed_mastermindSatisfiabilityBlackPeg :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mastermindSatisfiabilityBlackPegDec

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg
