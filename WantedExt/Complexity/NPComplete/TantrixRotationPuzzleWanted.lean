/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TANTRIX ROTATION PUZZLE is NP-complete

Source:
M. Holzer and W. Holzer, "Tantrix rotation puzzles are intractable", Discrete Applied
Mathematics 144 (2004), 345-358, doi:10.1016/j.dam.2003.11.011;
D. Baumeister and J. Rothe, "The three-color and two-color Tantrix rotation puzzle problems
are NP-complete via parsimonious reductions", Information and Computation 207 (2009),
1119-1139, doi:10.1016/j.ic.2009.03.001 (arXiv:0711.1827), Section 2.2 (the formal definition
of the problem, following Holzer and Holzer).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle

/-!
# TANTRIX ROTATION PUZZLE is NP-complete

INSTANCE: a finite set of Tantrix tiles firmly placed at distinct positions of the
two-dimensional hexagonal coordinate system (the occupied region may have holes).
QUESTION: is there a rotation of the given tiles such that the colors of the lines of any two
adjacent tiles match at their joint edge?

Hexagonal coordinates (Holzer and Holzer; Baumeister and Rothe, Figure 3): two distinct points
`(a, b)` and `(c, d)` of `ℤ²` are neighbors iff `a = c` and `|b - d| = 1`, or `|a - c| = 1` and
`b = d`, or `a - c = b - d = 1`, or `a - c = b - d = -1`. The hexagons have a horizontal top
edge; going clockwise from the top, the six edges of the hexagon at `x` face the neighbors
`x + (1, 1)`, `x + (1, 0)`, `x + (0, -1)`, `x + (-1, -1)`, `x + (-1, 0)` and `x + (0, 1)`.
Edge `e` and edge `e + 3 (mod 6)` are opposite, so the joint edge of `x` and `x + d` is edge
`e` of `x` and edge `e + 3` of `x + d`, where `d` is the direction of edge `e`.

Tiles: a Tantrix tile carries three lines of three distinct colors, chosen among red, yellow,
blue and green (encoded `0`, `1`, `2`, `3`); each line joins two of the six edges, and the four
tile kinds (Sint, Brid, Chin, Rond) give 56 different tiles. As in Baumeister and Rothe, a tile
is given by its color sequence: the colors at its six edges, read clockwise. Each color then
occurs on exactly two edges (the ends of its line), and the color sequence determines the
lines. The color sequences of the 56 tiles are exactly the sequences in which three distinct
colors each occur twice, except those whose three lines are all straight (each edge colored
like the opposite edge), a pattern no Tantrix tile has. Rotating a tile shifts its color
sequence cyclically. Positions are translated so that both coordinates are nonnegative, which
changes neither adjacency nor the answer.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- An instance: the placed tiles, each a position `(a, b)` and a list of naturals read as its
color sequence (six colors, read clockwise). The data are raw: two tiles may share a position,
and a color list need not be a Tantrix tile (`IsTantrixTile`: six colors below `4`, each
twice, not repeating after three edges); distinct positions and Tantrix tiles belong to
`WellFormed`. -/
abbrev TantrixRotationPuzzleInstance := List ((ℕ × ℕ) × List ℕ)

/-- The color sequence of one of the 56 Tantrix tiles: six colors among `0, 1, 2, 3`, each
color that occurs occurs on exactly two edges (so there are three lines of distinct colors),
and the three lines are not all straight. -/
def IsTantrixTile (s : List ℕ) : Prop :=
  s.length = 6 ∧ (∀ c ∈ s, c < 4 ∧ s.count c = 2) ∧
    ¬ (s.getD 0 0 = s.getD 3 0 ∧ s.getD 1 0 = s.getD 4 0 ∧ s.getD 2 0 = s.getD 5 0)

/-- The neighbor faced by edge `e` (`0` is the top edge, then clockwise) is at this offset. -/
def edgeDir : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | 1 => (1, 0)
  | 2 => (0, -1)
  | 3 => (-1, -1)
  | 4 => (-1, 0)
  | _ => (0, 1)

/-- The color at edge `e` of a tile with color sequence `s` after rotating it by `r` steps. -/
def colorAt (s : List ℕ) (r e : ℕ) : ℕ :=
  s.getD ((e + r) % 6) 0

/-- Well-formedness of an instance: no two tiles share a position, and every tile is a Tantrix
tile. -/
def WellFormed (i : TantrixRotationPuzzleInstance) : Prop :=
  (i.map Prod.fst).Nodup ∧ ∀ t ∈ i, IsTantrixTile t.2

/-- A solution: a rotation `rot j` of every tile `j` such that whenever tile `k` is the
neighbor of tile `j` across edge `e` of tile `j`, the colors at that edge of `j` and at the
opposite edge `e + 3` of `k` agree. -/
def TantrixRotationPuzzleFeasible (i : TantrixRotationPuzzleInstance) : Prop :=
  ∃ rot : ℕ → ℕ, ∀ j < i.length, ∀ k < i.length, ∀ e < 6,
    ((i.getD k ((0, 0), [])).1.1 : ℤ) = (i.getD j ((0, 0), [])).1.1 + (edgeDir e).1 →
    ((i.getD k ((0, 0), [])).1.2 : ℤ) = (i.getD j ((0, 0), [])).1.2 + (edgeDir e).2 →
    colorAt (i.getD j ((0, 0), [])).2 (rot j) e =
      colorAt (i.getD k ((0, 0), [])).2 (rot k) ((e + 3) % 6)

open Classical in
/-- TANTRIX ROTATION PUZZLE as a decision problem over bitstrings. -/
noncomputable def tantrixRotationPuzzleDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TantrixRotationPuzzleInstance) x with
  | some i => decide (WellFormed i ∧ TantrixRotationPuzzleFeasible i)
  | none => false

/-- **TANTRIX ROTATION PUZZLE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted tantrixRotationPuzzle_mem_NP :
    tantrixRotationPuzzleDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TANTRIX ROTATION PUZZLE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Holzer and Holzer (2004); definitions as recalled by
Baumeister and Rothe (2009). -/
public theorem_wanted satDec_polyManyOneRed_tantrixRotationPuzzle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tantrixRotationPuzzleDec

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
