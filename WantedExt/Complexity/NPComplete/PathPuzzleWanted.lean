/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PATH PUZZLE (complete row and column information) is NP-complete

Source:
J. Bosboom, E. D. Demaine, M. L. Demaine, A. Hesterberg, R. Kimball and J. Kopinsky, "Path
puzzles: discrete tomography with a path constraint is hard", Graphs and Combinatorics 36
(2020), 251-267, doi:10.1007/s00373-019-02092-5.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PathPuzzle

/-!
# PATH PUZZLE (complete row and column information) is NP-complete

Bosboom, Demaine, Demaine, Hesterberg, Kimball and Kopinsky (2020): "A puzzle consists of a
(rectangular) grid of cells with two exits (or "doors") on the boundary and numerical
constraints on some subset of the rows and columns. A solution consists of a single
non-intersecting path which starts and ends at two boundary doors and which passes through a
number of cells in each constrained row and column equal to the given numerical clue."
Theorem 3.4: "Perfect-information Path Puzzle (with all row and column labels given as labels)
is NP-, #P- and ASP-hard"; the abstract states that path puzzles with complete row and column
information are strongly NP-complete. This module states the perfect-information version:
every row and every column has a clue.

The grid has `R.length` rows and `C.length` columns, numbered from `0`; `R[r]` and `C[c]` are
the clues. A door is a boundary cell together with the side of the grid it opens to
(`0` top, `1` bottom, `2` left, `3` right). The path is a path (a walk without repeated cells)
in the grid graph (the box product of two path graphs, i.e. orthogonal adjacency of cells) from
the cell of the first door to the cell of the second door.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- A door: the boundary cell `(row, column)` and the side it opens to (`0` top, `1` bottom,
`2` left, `3` right). -/
abbrev Door := (ℕ × ℕ) × ℕ

/-- An instance: row clues `R`, column clues `C`, and the two doors. -/
abbrev PathPuzzleInstance := List ℕ × List ℕ × Door × Door

/-- A cell `(row, column)` of the grid. -/
abbrev Cell (i : PathPuzzleInstance) := Fin i.1.length × Fin i.2.1.length

/-- Orthogonal adjacency of cells: the grid graph, the box product of two path graphs. -/
abbrev gridGraph (i : PathPuzzleInstance) : SimpleGraph (Cell i) :=
  SimpleGraph.pathGraph i.1.length □ SimpleGraph.pathGraph i.2.1.length

/-- A door of an `h × w` grid: its cell is in the grid and lies on the side it opens to. -/
def IsDoor (h w : ℕ) (d : Door) : Prop :=
  d.1.1 < h ∧ d.1.2 < w ∧
    ((d.2 = 0 ∧ d.1.1 = 0) ∨ (d.2 = 1 ∧ d.1.1 + 1 = h) ∨ (d.2 = 2 ∧ d.1.2 = 0) ∨
      (d.2 = 3 ∧ d.1.2 + 1 = w))

/-- Well-formedness of an instance: two different doors on the boundary of the grid. -/
def WellFormed (i : PathPuzzleInstance) : Prop :=
  IsDoor i.1.length i.2.1.length i.2.2.1 ∧ IsDoor i.1.length i.2.1.length i.2.2.2 ∧
    i.2.2.1 ≠ i.2.2.2

/-- The puzzle has a solution: a non-intersecting path in the grid graph from the cell of the
first door to the cell of the second door that passes through exactly `R[r]` cells of each row
`r` and exactly `C[c]` cells of each column `c`. -/
def PathPuzzleFeasible (i : PathPuzzleInstance) : Prop :=
  ∃ a b : Cell i, ((a.1 : ℕ), (a.2 : ℕ)) = i.2.2.1.1 ∧ ((b.1 : ℕ), (b.2 : ℕ)) = i.2.2.2.1 ∧
    ∃ W : (gridGraph i).Walk a b, W.IsPath ∧
      (∀ r : Fin i.1.length, W.support.countP (fun v => v.1 = r) = i.1[r]) ∧
      ∀ c : Fin i.2.1.length, W.support.countP (fun v => v.2 = c) = i.2.1[c]

open Classical in
/-- PATH PUZZLE as a decision problem over bitstrings. -/
noncomputable def pathPuzzleDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PathPuzzleInstance) x with
  | some i => decide (WellFormed i ∧ PathPuzzleFeasible i)
  | none => false

/-- **PATH PUZZLE with complete row and column information belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted pathPuzzle_mem_NP :
    pathPuzzleDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PATH PUZZLE with complete row and column information.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bosboom, Demaine, Demaine, Hesterberg, Kimball and Kopinsky
(2020), Theorem 3.4. -/
public theorem_wanted satDec_polyManyOneRed_pathPuzzle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pathPuzzleDec

end MetaMathlibExt.Complexity.NPComplete.PathPuzzle
