/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# RUBIK'S SQUARE is NP-complete

Source:
E. D. Demaine, S. Eisenstat and M. Rudoy, "Solving the Rubik's Cube Optimally is NP-complete",
35th Symposium on Theoretical Aspects of Computer Science (STACS 2018), LIPIcs 96 (2018),
24:1-24:13, doi:10.4230/LIPIcs.STACS.2018.24, Problem 1 (the Rubik's Square problem).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RubiksSquareDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RubiksSquare

/-!
# RUBIK'S SQUARE is NP-complete

The `n × n` Rubik's Square (the `n × n × 1` Rubik's Cube) is an `n × n` array of unit cubies;
every cubie face on the outside of the puzzle carries a sticker of one of six colours. A move
flips a single row or column of cubies through space by a rotation in the long direction
(Demaine, Eisenstat and Rudoy, Section 2.1): the half turn about the axis that lies in the plane
of the square and is perpendicular to the row or column, so that the cubie at `(x, y)` of a
flipped row moves to `(-x, y)` in coordinates centred at the origin (Section 2.3), turned upside
down. The puzzle is solved when each of its six faces is monochromatic in a different colour. Given a configuration and a number `k`, the question is
whether the configuration can be solved in `k` moves or fewer.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **RUBIK'S SQUARE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted rubiksSquare_mem_NP :
    rubiksSquareDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to RUBIK'S SQUARE.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Demaine, Eisenstat and Rudoy (2018), Problem 1. -/
public theorem_wanted satDec_polyManyOneRed_rubiksSquare :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rubiksSquareDec

end MetaMathlibExt.Complexity.NPComplete.RubiksSquare
