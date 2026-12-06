/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph

/-!
# Chromatic index of a loopless multigraph
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ChromaticIndexWanted

/-- The chromatic index of a loopless multigraph with finitely many edge identities is the
natural-valued chromatic number of its line graph. -/
public noncomputable def chromaticIndex {V E : Type*} [Finite E]
    (M : SimpleGraph.EdgeIndexedMultigraph V E) : ℕ :=
  M.lineGraph.chromaticNumber.toNat

/-- **Chromatic index of a loopless multigraph.** A proper edge colouring with `k` colours is a
map from edge identities to `Fin k` giving distinct colours to distinct edges sharing an
endpoint, including parallel edges. The chromatic index is the least natural number admitting
such a colouring. A colouring exists with `Nat.card E` colours, and the chromatic index is zero
exactly when the edge type is empty.

Sources: G. Chen, G. Jing and W. Zang, "Proof of the Goldberg–Seymour conjecture on edge–colorings
of multigraphs", Journal of Combinatorial Optimization 50(3), article 23 (2025),
doi:10.1007/s10878-025-01348-6, Sections 1 and 2.1; J. McDonald, "On Galvin orientations of line
graphs and list-edge-colouring", arXiv:1508.01820v1 (2015), Section 1. -/
public theorem_wanted chromaticIndex_spec {V E : Type*} [Finite E]
    (M : SimpleGraph.EdgeIndexedMultigraph V E) :
    (∀ k : ℕ, chromaticIndex M ≤ k ↔
      ∃ c : E → Fin k, ∀ e f : E, e ≠ f →
        (∃ v : V, M.Inc v e ∧ M.Inc v f) → c e ≠ c f) ∧
    M.lineGraph.Colorable (Nat.card E) ∧
    (chromaticIndex M = 0 ↔ IsEmpty E)

end MathlibExt.GraphTheory.ChromaticIndexWanted
