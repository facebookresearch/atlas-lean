/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SUDOKU is NP-complete

Source:
T. Yato and T. Seta, "Complexity and completeness of finding another solution and its
application to puzzles" (2003).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SudokuDefs


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Sudoku

/-!
# SUDOKU is NP-complete

A generalized Sudoku instance: block size `n` and an `n^2` by `n^2` grid with entries `0`
(blank) through `n^2`. The question is whether the grid can be completed so that every row,
column, and `n` by `n` block is a permutation of `1, …, n^2`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **SUDOKU belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem_wanted sudoku_mem_NP :
    sudokuDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to SUDOKU.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: T. Yato and T. Seta, "Complexity and completeness of
finding another solution and its application to puzzles" (2003). -/
public theorem_wanted satDec_polyManyOneRed_sudoku :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sudokuDec

end MetaMathlibExt.Complexity.NPComplete.Sudoku
