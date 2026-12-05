/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TATAMIBARI is NP-complete

Source:
A. Adler, J. Bosboom, E. D. Demaine, M. L. Demaine, Q. C. Liu and J. Lynch, "Tatamibari is
NP-complete", 10th International Conference on Fun with Algorithms (FUN 2021), LIPIcs 157
(2020), 1:1-1:24, doi:10.4230/LIPIcs.FUN.2021.1 (arXiv:2003.08331).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TatamibariDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

/-!
# TATAMIBARI is NP-complete

INSTANCE: a rectangular `m × n` grid of unit-square cells, some `k` of which contain one of
three kinds of clues: `+` ("square"), `-` ("horizontal") and `|` ("vertical").
QUESTION: is there a set of `k` grid-aligned rectangles such that
1. the rectangles are disjoint;
2. the rectangles together cover all cells of the puzzle;
3. each rectangle contains exactly one clue;
4. the rectangle containing a `+` clue is a square (equal width and height);
5. the rectangle containing a `-` clue has greater width than height;
6. the rectangle containing a `|` clue has greater height than width; and
7. no four rectangles share the same corner?

Cells are `(r, c)` with row `r < m` and column `c < n`. The clues are listed; the rectangle of
a solution that contains clue `j` is called rectangle `j`. Since there are `k` rectangles, each
containing exactly one of the `k` clues, and the rectangles are disjoint, this numbering is a
bijection between the rectangles and the clues. Corners are points of the integer lattice:
the rectangle with top-left cell `(r, c)`, height `h` and width `w` has corners `(r, c)`,
`(r + h, c)`, `(r, c + w)` and `(r + h, c + w)`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **TATAMIBARI belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem_wanted tatamibari_mem_NP :
    tatamibariDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TATAMIBARI.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Adler, Bosboom, Demaine, Demaine, Liu and Lynch (2020). -/
public theorem_wanted satDec_polyManyOneRed_tatamibari :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tatamibariDec

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
