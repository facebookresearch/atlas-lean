/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 705: girth threshold for unit-distance 3-colorability
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GraphTheory.ErdosProblem705Wanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `EP-705`),
CC BY 4.0. Validated from hill-photon submission. -/

namespace EP705

/-!
# Clause inventory for [EP-705] Erdős Problem 705

- `G` is a finite unit-distance graph in `ℝ²`: vertices a finite
  point set, every edge has length `1` (one-way; nonadjacent vertices
  may also lie at distance `1`).
- `G` has girth `≥ k` (no cycles of length `< k`; via `egirth`,
  which is `∞` if acyclic).
- Conclusion: `χ(G) ≤ 3` (via `chromaticNumber`).
- Question: does such a threshold `k` exist?
-/

/-- Question: is there a girth threshold forcing `χ ≤ 3` for finite
    unit-distance graphs? (record EP-705) -/
def ExistsGirthThreshold : Prop :=
  ∃ k : ℕ, ∀ (V : Finset (EuclideanSpace ℝ (Fin 2))) (G : SimpleGraph V),
    (∀ x y : V, G.Adj x y → dist x.val y.val = 1) →
    (k : ℕ∞) ≤ G.egirth →
    G.chromaticNumber ≤ 3

end EP705

/--
Resolved false: O'Donnell constructed finite unit-distance graphs in the plane with chromatic
number 4 and arbitrarily large girth. The Lean target allows any graph whose edges join points
at distance 1, so it covers every full unit-distance graph. For each k, O'Donnell's graph of
girth >= k, a finite point set whose edges all have unit length, has chromaticNumber 4 > 3. The
existence claim is refuted. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: Erdos Problems #705,
https://www.erdosproblems.com/705. Moved from `OpenConjectures/GraphTheory/ErdosProblem705`.
-/
public theorem_wanted ExistsGirthThreshold_refuted : ¬ EP705.ExistsGirthThreshold

end MathlibExt.GraphTheory.ErdosProblem705Wanted
