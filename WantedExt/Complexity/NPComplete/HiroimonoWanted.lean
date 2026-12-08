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
public import CSLibExt.Complexity.NPComplete.HiroimonoDefs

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

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from 3SAT (`Cslib.Complexity.Karp.sat3Dec`).
-/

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
