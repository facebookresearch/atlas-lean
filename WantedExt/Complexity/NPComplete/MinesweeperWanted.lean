/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINESWEEPER CONSISTENCY is NP-complete

Source:
R. Kaye, "Minesweeper is NP-complete" (2000).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinesweeperDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Minesweeper

/-!
# MINESWEEPER CONSISTENCY is NP-complete

A Minesweeper board: dimensions and a list of number clues `(row, column, number)`. The
question is whether there is a mine placement consistent with all clues: every clue cell is not
a mine and has exactly the indicated number of neighboring mines (among the eight surrounding
cells). Unrevealed cells may or may not contain mines; the clues need not come from a valid
board.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MINESWEEPER CONSISTENCY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted minesweeper_mem_NP :
    minesweeperDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINESWEEPER CONSISTENCY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: R. Kaye, "Minesweeper is NP-complete" (2000). -/
public theorem_wanted satDec_polyManyOneRed_minesweeper :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minesweeperDec

end MetaMathlibExt.Complexity.NPComplete.Minesweeper
