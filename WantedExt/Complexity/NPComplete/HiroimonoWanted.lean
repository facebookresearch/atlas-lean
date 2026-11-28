/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HIROIMONO (Goishi Hiroi) is NP-complete

Source:
D. Andersson, "HIROIMONO is NP-complete", BRICS Report Series RS-07-1, University of Aarhus
(2007), doi:10.7146/brics.v14i1.21924, Definition 1 and Theorem 1 (conference version: Fun with
Algorithms (FUN 2007), Lecture Notes in Computer Science 4475 (2007), 30-39,
doi:10.1007/978-3-540-72914-3_5).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.GeometricTravelingSalesmanWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Hiroimono

/-!
# HIROIMONO (Goishi Hiroi) is NP-complete

Andersson, Definition 1: "HIROIMONO is the problem of deciding for a given nonempty list of
distinct points in `Z²` representing a set of stones on the Cartesian grid, whether the
corresponding Hiroimono puzzle is solvable under rules (1-4)", where the puzzle asks to "move
along the grid lines and collect all the stones, while respecting the following rules: (1) We may
start at any stone. (2) When a stone is encountered, we must pick it up. (3) We may change
direction only when we pick up a stone. (4) We may not make 180° turns." Theorem 1 proves it
NP-complete (by a reduction from 3-SAT; membership is "obvious").

A solution is recorded by the order in which the stones are picked up, a permutation `order` of
the stones. By rule (3) the path between two consecutive pickups `order[k]` and `order[k + 1]`
is a straight move along one grid line, so the two stones share a row or a column; by rule (2)
every stone strictly between them on that line has already been picked up (it is among
`order.take k`), since otherwise it would be encountered first; by rule (4) the move from
`order[k]` to `order[k + 1]` does not reverse the move into `order[k]` (the componentwise signs
of the two displacement vectors are not opposite). Rule (1) leaves the first stone free.

Points of `Z²` are encoded as pairs of encoded integers `(p, q) ↦ p - q`, the encoding
`GeometricTravelingSalesman.point` of
`WantedExt.Complexity.NPComplete.GeometricTravelingSalesmanWanted`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: the list of stones, each a point of `Z²` given by two encoded integers. -/
abbrev HiroimonoInstance := List ((ℕ × ℕ) × (ℕ × ℕ))

/-- The stones as points of `ℤ × ℤ`. -/
def stones (i : HiroimonoInstance) : List (ℤ × ℤ) :=
  i.map GeometricTravelingSalesman.point

/-- Well-formedness of an instance: a nonempty list of distinct points. -/
def WellFormed (i : HiroimonoInstance) : Prop :=
  i ≠ [] ∧ (stones i).Nodup

/-- `c` lies strictly between `a` and `b` on a common vertical or horizontal grid line. -/
def StrictlyBetween (a b c : ℤ × ℤ) : Prop :=
  (a.1 = b.1 ∧ c.1 = a.1 ∧ min a.2 b.2 < c.2 ∧ c.2 < max a.2 b.2) ∨
    (a.2 = b.2 ∧ c.2 = a.2 ∧ min a.1 b.1 < c.1 ∧ c.1 < max a.1 b.1)

/-- The direction of the move from `a` to `b`: the componentwise sign of `b - a` (a unit vector
for a move along a grid line). -/
def direction (a b : ℤ × ℤ) : ℤ × ℤ :=
  ((b.1 - a.1).sign, (b.2 - a.2).sign)

/-- The puzzle is solvable: some order of picking up all the stones moves along grid lines
between consecutive stones, passes only stones already picked up, and makes no 180° turn. -/
def HiroimonoFeasible (i : HiroimonoInstance) : Prop :=
  ∃ order : List (ℤ × ℤ), order.Perm (stones i) ∧
    ∀ k, ∀ hk : k + 1 < order.length,
      (order[k].1 = order[k + 1].1 ∨ order[k].2 = order[k + 1].2) ∧
      (∀ c ∈ stones i, StrictlyBetween order[k] order[k + 1] c → c ∈ order.take k) ∧
      (0 < k → direction order[k - 1] order[k] ≠ -direction order[k] order[k + 1])

open Classical in
/-- HIROIMONO as a decision problem over bitstrings. -/
noncomputable def hiroimonoDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HiroimonoInstance) x with
  | some i => decide (WellFormed i ∧ HiroimonoFeasible i)
  | none => false

/-- **HIROIMONO (Goishi Hiroi) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted hiroimono_mem_NP :
    hiroimonoDec ∈ Cslib.Complexity.NP

/-- **3SAT reduces to HIROIMONO (Goishi Hiroi).** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Andersson (2007), Theorem 1. -/
public theorem_wanted sat3Dec_polyManyOneRed_hiroimono :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec hiroimonoDec

end MetaMathlibExt.Complexity.NPComplete.Hiroimono
