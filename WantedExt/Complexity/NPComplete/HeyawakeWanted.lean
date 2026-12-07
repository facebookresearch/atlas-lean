/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HEYAWAKE is NP-complete

Source:
M. Holzer and O. Ruepp, "The troubles of interior design: a complexity analysis of the game
Heyawake", Fun with Algorithms (FUN 2007), Lecture Notes in Computer Science 4475 (2007),
198-212, doi:10.1007/978-3-540-72914-3_18.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HeyawakeDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Heyawake

/-!
# HEYAWAKE is NP-complete

Heyawake is played on a rectangular grid of cells divided into rectangular rooms; some rooms
contain a number. Some cells are painted (shaded) so that:
1. painted cells are never orthogonally adjacent;
2. all white (unpainted) cells are interconnected;
3. a numbered room contains exactly that many painted cells (an unnumbered room may contain any
   number);
4. no straight horizontal or vertical line of consecutive white cells contains cells from more
   than two rooms.

INSTANCE: an `m × n` grid partitioned into rectangular rooms, some of them numbered.
QUESTION: can cells be painted so that rules 1-4 hold?

The grid is given explicitly, row by row: entry `c` of row `r` is the index of the room that
contains cell `(r, c)`, so the description lists every cell (a succinct encoding by room
rectangles could describe exponentially many cells). Room `k` carries `(numbered, number)`,
entry `k` of the second component. Rows are `0, …, m - 1` and columns `0, …, n - 1`.
`WellFormed` requires `m, n ≥ 1`, rows of equal length, room indices in range, every room
nonempty, and every room rectangular: with any two of its cells, a room contains every cell of
their bounding box. A painting is a function `ℕ → ℕ → Bool` read on the grid. White-cell
connectivity is `SimpleGraph.Connected` (nonempty and preconnected: the white cells form a
single polyomino) of the subgraph that the grid graph (Mathlib's `pathGraph m □ pathGraph n`,
cells adjacent when they share a side) induces on the white cells.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `heyawakeDec` in `Cslib.Complexity.NP`, and a
polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to `heyawakeDec` from SAT
(`Cslib.CookLevin.satDec`), which is already proved NP-complete.
`Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into NP-completeness.
-/

/-- **HEYAWAKE belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem_wanted heyawake_mem_NP :
    heyawakeDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to HEYAWAKE.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Holzer and Ruepp (2007). -/
public theorem_wanted satDec_polyManyOneRed_heyawake :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec heyawakeDec

end MetaMathlibExt.Complexity.NPComplete.Heyawake
