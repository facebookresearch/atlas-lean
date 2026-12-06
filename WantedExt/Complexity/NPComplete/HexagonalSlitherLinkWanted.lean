/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HEXAGONAL SLITHER LINK is NP-complete

Source:
J. Kölker, "Selected Slither Link variants are NP-complete", Journal of Information
Processing 20(3) (2012), 709-712, doi:10.2197/ipsjjip.20.709, Theorem 3.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HexagonalSlitherLinkDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HexagonalSlitherLink

/-!
# HEXAGONAL SLITHER LINK is NP-complete

Kölker (2012), Section 1: "Let `G = (V, E)` be a plane graph and `F_c` a set of faces in `G`,
the clues, and let `v : F_c → ℕ` be a function giving the clue values. The Slither Link decision
problem is this: decide whether there is a set of edges `C ⊆ E` such that `C` is a cycle and
such that for all faces `F ∈ F_c` the number of edges in `C` incident to `F` equals `v(F)`."
Section 6 restricts `G` to a class of hexagonal grids: "we have `w` columns of `h` hexagons,
each column's starting hexagon alternatingly to the southeast or northeast of its left hand
neighbour" (Fig. 6 and Fig. 7, `w = 6`, `h = 5`: the hexagons have horizontal top and bottom
sides, consecutive hexagons of a column share a horizontal side, and the second column starts to
the southeast of the first). Theorem 3: "The Hexagonal Slither Link decision problem is
NP-complete."

INSTANCE: integers `w, h ≥ 1` and a clue value for some of the `wh` hexagons of the hexagonal
grid with `w` columns of `h` hexagons.
QUESTION: is there a cycle `C` in the grid such that every clue hexagon has exactly as many of
its six sides in `C` as its clue value?

Representation. Hexagon `r` of column `c` (`r = 0` at the top) is the hexagon `(c, r)`. With
`y₀ = 2r + c % 2`, its corners, clockwise from the top left, are the points `(c, y₀)`,
`(c + 1, y₀)`, `(c + 1, y₀ + 1)`, `(c + 1, y₀ + 2)`, `(c, y₀ + 2)` and `(c, y₀ + 1)` of `ℕ × ℕ`
(`x` to the right, `y` downwards; `(c, y₀ + 1)` and `(c + 1, y₀ + 1)` are the left and right
corners). So hexagon `(c, r + 1)` lies below hexagon `(c, r)`, sharing the side
`(c, y₀ + 2)`-`(c + 1, y₀ + 2)`, and for even `c` hexagon `(c + 1, r)` lies to the southeast of
hexagon `(c, r)`, for odd `c` to the northeast. The grid is the `SimpleGraph (ℕ × ℕ)` whose
edges are the sides of its `wh` hexagons; other points are isolated vertices. Its bounded faces
are the hexagons. The clues are given as the grid itself, column by column, `h` entries per
column: `0` for no clue and `v + 1` for clue value `v`; so the instance size is proportional to
`wh`, matching the unary encoding of `w` and `h` in the source. Clues sit on the hexagons, the
bounded faces, as in the reduction. A cycle `C ⊆ E` is the edge set of a cycle `c` of the graph
(`SimpleGraph.Walk.IsCycle`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `hexagonalSlitherLinkDec` in `Cslib.Complexity.NP`,
and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to
`hexagonalSlitherLinkDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved NP-complete.
`Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into NP-completeness.
-/

/-- **HEXAGONAL SLITHER LINK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted hexagonalSlitherLink_mem_NP :
    hexagonalSlitherLinkDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to HEXAGONAL SLITHER LINK.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Kölker (2012), Theorem 3. -/
public theorem_wanted satDec_polyManyOneRed_hexagonalSlitherLink :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hexagonalSlitherLinkDec

end MetaMathlibExt.Complexity.NPComplete.HexagonalSlitherLink
