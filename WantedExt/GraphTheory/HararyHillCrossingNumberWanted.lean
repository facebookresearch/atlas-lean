/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Harary–Hill crossing number

Shortlist rank 201 / UnsolvedMath 3318 / `OPG-307`: the still-open Harary–Hill
formula for the ordinary topological crossing number of `K_n`.
Rank 444 / `GRAPH-021` is an exact duplicate pointing to this entry.

The transparent polygonal good-drawing model and crossing number are
`MathlibExt.Combinatorics.SimpleGraph.PolygonalDrawing`; this file states the
Harary–Hill conjecture.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.PolygonalDrawing
public import Batteries.Util.ProofWanted

@[expose] public section

open Set SimpleGraph SimpleGraph.PolygonalDrawing
open scoped BigOperators

noncomputable section

namespace MathlibExt.GraphTheory.HararyHillCrossingNumberWanted

/-- The Harary–Hill candidate value for the crossing number of `K_n`. -/
def hararyHillNumber (n : ℕ) : ℕ :=
  ((n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2)) / 4

/-- The Harary–Hill conjecture: the crossing number of `K_n` equals the
Harary–Hill number. This is the ordinary polygonal/topological crossing
number, not the rectilinear crossing number. -/
def conjecture : Prop :=
  ∀ n : ℕ, crossingNumber (completeGraph (Fin n)) = hararyHillNumber n

/--
Claimed to hold (unrefereed): The registered target is reported, unrefereed. Repo: for all n,
crossingNumber(K_n) over good polygonal drawings =
floor(n/2)floor((n-1)/2)floor((n-2)/2)floor((n-3)/2)/4 (Nat arithmetic gives 0 for n<=3). Lower
bound from the proof; matching upper bound from the classical cylindrical construction; good
polygonal drawings realize the topological crossing number. Matches. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source: M.
Balko, "Proof of the Harary-Hill conjecture: an exposition", arXiv:2610.34444 (streamlined
proof), https://arxiv.org/abs/2610.34444; G. Salazar, "The proof of the Harary-Hill conjecture:
a detailed exposition and an extension to rotation systems", arXiv:2611.03515 (complete
combinatorial proof, stronger rotation-system theorem), https://arxiv.org/abs/2611.03515;
Balogh-Layman-Lidicky-Pfender-Salazar-Spiro-Volec, arXiv:2610.25204, records the claim,
https://arxiv.org/abs/2610.25204. Moved from
`OpenConjectures/GraphTheory/HararyHillCrossingNumber`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GraphTheory.HararyHillCrossingNumberWanted
