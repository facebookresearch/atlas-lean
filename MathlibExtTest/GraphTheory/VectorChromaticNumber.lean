/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.VectorChromaticNumber

/-!
# Tests for vector colorings and the vector chromatic number

On the complete graph on three vertices, the vector and strict vector chromatic numbers
are attained minima of their defining sets of parameters, the vector-coloring SDP
attains its optimum at `α = -1 / (vectorChromaticNumber G - 1)`, the SDP optimum is
negative, and the vector chromatic number is at most the strict one.
-/

namespace MathlibExtTest.GraphTheory
namespace VectorChromaticNumber

/-- The complete graph on three vertices has at least one vertex. -/
private theorem K3_card : 1 ≤ Fintype.card (Fin 3) := by decide

/-- The complete graph on three vertices has an edge. -/
private theorem K3_edge : ∃ i j, (⊤ : SimpleGraph (Fin 3)).Adj i j := by
  refine ⟨0, 1, ?_⟩
  rw [SimpleGraph.top_adj]
  decide

-- The vector chromatic number of `K₃` is attained.
example : ∃ u, (⊤ : SimpleGraph (Fin 3)).IsVectorColoring
    (⊤ : SimpleGraph (Fin 3)).vectorChromaticNumber u := by
  have h := (SimpleGraph.vectorChromaticNumber_isLeast_and_sdp (⊤ : SimpleGraph (Fin 3))
    K3_card K3_edge).1.1
  exact h

-- The vector chromatic number of `K₃` is minimal.
example (k : ℝ) (hk : ∃ u, (⊤ : SimpleGraph (Fin 3)).IsVectorColoring k u) :
    (⊤ : SimpleGraph (Fin 3)).vectorChromaticNumber ≤ k := by
  have h := (SimpleGraph.vectorChromaticNumber_isLeast_and_sdp (⊤ : SimpleGraph (Fin 3))
    K3_card K3_edge).1.2
  exact h hk

-- The strict vector chromatic number of `K₃` is attained.
example : ∃ u, (⊤ : SimpleGraph (Fin 3)).IsStrictVectorColoring
    (⊤ : SimpleGraph (Fin 3)).strictVectorChromaticNumber u := by
  have h := (SimpleGraph.vectorChromaticNumber_isLeast_and_sdp (⊤ : SimpleGraph (Fin 3))
    K3_card K3_edge).2.1.1
  exact h

-- The strict vector chromatic number of `K₃` is minimal.
example (k : ℝ) (hk : ∃ u, (⊤ : SimpleGraph (Fin 3)).IsStrictVectorColoring k u) :
    (⊤ : SimpleGraph (Fin 3)).strictVectorChromaticNumber ≤ k := by
  have h := (SimpleGraph.vectorChromaticNumber_isLeast_and_sdp (⊤ : SimpleGraph (Fin 3))
    K3_card K3_edge).2.1.2
  exact h hk

-- The vector-coloring SDP of `K₃` attains `-1 / (χᵥ - 1)`.
example : ∃ M, (⊤ : SimpleGraph (Fin 3)).VectorColoringSDPFeasible
    (-1 / ((⊤ : SimpleGraph (Fin 3)).vectorChromaticNumber - 1)) M := by
  have h := (SimpleGraph.vectorChromaticNumber_isLeast_and_sdp (⊤ : SimpleGraph (Fin 3))
    K3_card K3_edge).2.2.1
  exact h

-- The vector-coloring SDP optimum of `K₃` is minimal.
example (α : ℝ) (hα : ∃ M, (⊤ : SimpleGraph (Fin 3)).VectorColoringSDPFeasible α M) :
    -1 / ((⊤ : SimpleGraph (Fin 3)).vectorChromaticNumber - 1) ≤ α := by
  have h := (SimpleGraph.vectorChromaticNumber_isLeast_and_sdp (⊤ : SimpleGraph (Fin 3))
    K3_card K3_edge).2.2.2
  exact h hα

-- The SDP optimum of `K₃` is negative.
example : (-1 : ℝ) / ((⊤ : SimpleGraph (Fin 3)).vectorChromaticNumber - 1) < 0 := by
  have hmem := (SimpleGraph.vectorChromaticNumber_isLeast_and_sdp
    (⊤ : SimpleGraph (Fin 3)) K3_card K3_edge).1.1
  obtain ⟨u, hu⟩ := hmem
  have h1 : (1 : ℝ) < (⊤ : SimpleGraph (Fin 3)).vectorChromaticNumber := hu.1
  have hpos : (0 : ℝ) < (⊤ : SimpleGraph (Fin 3)).vectorChromaticNumber - 1 := by linarith
  exact div_neg_of_neg_of_pos (by norm_num) hpos

-- On `K₃`, the vector chromatic number is at most the strict one.
example : (⊤ : SimpleGraph (Fin 3)).vectorChromaticNumber ≤
    (⊤ : SimpleGraph (Fin 3)).strictVectorChromaticNumber := by
  have hvec := (SimpleGraph.vectorChromaticNumber_isLeast_and_sdp (⊤ : SimpleGraph (Fin 3))
    K3_card K3_edge).1.2
  have hstrict := (SimpleGraph.vectorChromaticNumber_isLeast_and_sdp
    (⊤ : SimpleGraph (Fin 3)) K3_card K3_edge).2.1.1
  obtain ⟨u, hu⟩ := hstrict
  exact hvec ⟨u, hu.1, hu.2.1, fun i j hij => le_of_eq (hu.2.2 i j hij)⟩

end VectorChromaticNumber
end MathlibExtTest.GraphTheory
