/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EDGE-MATCHING PUZZLE is NP-complete

Source:
E. D. Demaine and M. L. Demaine, "Jigsaw puzzles, edge matching, and polyomino packing:
connections and complexity", Graphs and Combinatorics 23 (2007), suppl. 1, 195-208,
doi:10.1007/s00373-007-0713-4 (Theorem 3).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzleDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle

/-!
# EDGE-MATCHING PUZZLE is NP-complete

INSTANCE: `n` unit square tiles with a color on each edge, and a target rectangle.
QUESTION: can the tiles, each used exactly once and possibly rotated, fill the rectangle so
that adjacent tiles have matching colors along their common edge?

A tile is `(t, r, b, l)`: its top, right, bottom and left colors. Rotating a tile a quarter turn
clockwise moves its top color to the right side (`rotate`); a placed tile is turned by `0` to `3`
quarter turns (tiles are not reflected). The rectangle has `h` rows and `w` columns; position
`(y, x)` is row `y` (top to bottom) and column `x` (left to right). A solution is a bijection from
positions to tiles plus a rotation per position, such that the right color of each placed tile
equals the left color of the tile to its right, and its bottom color equals the top color of the
tile below it. The outer boundary is unconstrained. A bijection exists only when `n = h w`.

Demaine and Demaine prove NP-completeness for a `√n × √n` square box (Theorem 3); square boxes
are rectangles, so the rectangle version is NP-hard too, and it is in NP.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **EDGE-MATCHING PUZZLE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted edgeMatchingPuzzle_mem_NP :
    edgeMatchingPuzzleDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to EDGE-MATCHING PUZZLE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Demaine and Demaine (2007), Theorem 3. -/
public theorem_wanted satDec_polyManyOneRed_edgeMatchingPuzzle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec edgeMatchingPuzzleDec

end MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle
