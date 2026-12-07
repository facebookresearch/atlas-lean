/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Harary–Hill crossing number

The Harary–Hill formula for the ordinary topological crossing number of `K_n`.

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

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `OPG-307`),
CC BY 4.0. -/

/-- The Harary–Hill candidate value for the crossing number of `K_n`. -/
def hararyHillNumber (n : ℕ) : ℕ :=
  ((n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2)) / 4

/-- The Harary–Hill conjecture: the crossing number of `K_n` equals the
Harary–Hill number. This is the ordinary polygonal/topological crossing
number, not the rectilinear crossing number. -/
def conjecture : Prop :=
  ∀ n : ℕ, crossingNumber (completeGraph (Fin n)) = hararyHillNumber n

/--
`conjecture` in full, as a statement: for every `n`, the crossing number of `K_n` over good
polygonal drawings equals `hararyHillNumber n`.

Harary and Hill (1963) posed it. Ábrego, Aichholzer, Fernández-Merchant, McQuillan, Mohar, Mutzel,
Ramos, Richter and Vogtenhuber (2018, abstract) write: "The Harary--Hill conjecture, still open
after more than 50 years, asserts that the crossing number of the complete graph `K_n` is" the
Harary–Hill number. Pan and Richter (2007) proved that the crossing number of `K_11` is `100`.
Salazar's exposition (arXiv:2611.03515v2, November 2026, unrefereed) writes in its abstract: "In
October 2026 OpenAI uploaded to GitHub a proof of this conjecture." Balko's exposition
(arXiv:2610.34444v2, November 2026, unrefereed) presents, in its abstract, "a streamlined variant of
the proof of this conjecture recently announced by OpenAI (2026)".

Source: F. Harary and A. Hill, On the number of crossings in a complete graph, Proc. Edinburgh Math.
Soc. 13 (1963), no. 4, 333–338, https://doi.org/10.1017/S0013091500025645; B. M. Ábrego et al.,
Bishellable drawings of `K_n`, SIAM J. Discrete Math. 32 (2018), no. 4, 2482–2492,
https://doi.org/10.1137/17M1147974, abstract; S. Pan and R. B. Richter, The crossing number of
`K_11` is 100, J. Graph Theory 56 (2007), no. 2, 128–134, https://doi.org/10.1002/jgt.20249; M.
Balko, Proof of the Harary--Hill conjecture: an exposition, arXiv:2610.34444v2 (2026), abstract; G.
Salazar, The proof of the Harary--Hill conjecture: a detailed exposition and an extension to
rotation systems, arXiv:2611.03515v2 (2026), abstract.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GraphTheory.HararyHillCrossingNumberWanted
