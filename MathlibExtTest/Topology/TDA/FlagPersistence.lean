/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.FlagPersistence
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.NormNum

/-! Checks for the degree-one flag-filtration model. -/

public section

open MathlibExt.Topology.TDA MathlibExt.Combinatorics.RationalSimplicialHomologyShared

namespace MathlibExtTest.Topology.TDA

/-- Even if higher faces have appeared, a stage with no new edges has no births in H₁. -/
theorem no_birth_without_new_edges (K J : Finset (Finset ℕ)) (hK : facesOfCard J 2 ⊆ K) :
    oneBirthMultiplicity K J = 0 := by
  classical
  unfold oneBirthMultiplicity
  dsimp only
  have h (e : facesOfCard J 2) : e.val ∈ K := hK e.property
  simp [h, Module.finrank_zero_of_subsingleton]

-- Four vertices: opposite parts are adjacent, but neither of the two diagonals is.
example : (balancedFlagGraph 4).Adj 0 2 ∧ (balancedFlagGraph 4).Adj 1 3 ∧
    ¬ (balancedFlagGraph 4).Adj 0 1 ∧ ¬ (balancedFlagGraph 4).Adj 2 3 := by
  unfold balancedFlagGraph
  decide

example : [1, 2, 3, 4, 5, 6].map flagPairBound = [0, 0, 0, 1, 2, 4] := by decide

-- Opposite decisions exactly at the distance between two different labelled points.
private def twoPoints : Fin 2 ↪ ℝ :=
  ⟨fun i => (i.val : ℝ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩

-- Two explicit values avoid any choice of a real-coordinate metric on a product.
example : ¬ (strictRipsGraph twoPoints 1).Adj 0 1 ∧
    ((ripsGraph 1 : SimpleGraph ℝ).comap twoPoints).Adj 0 1 := by
  have hz : twoPoints 0 = 0 := by change ((0 : ℕ) : ℝ) = 0; simp
  have ho : twoPoints 1 = 1 := by change ((1 : ℕ) : ℝ) = 1; simp
  norm_num [strictRipsGraph, ripsGraph_adj, hz, ho, Real.dist_eq]

-- A singleton has no off-diagonal critical distances.
example {X : Type*} [MetricSpace X] (p : Fin 1 ↪ X) : ripsOnePairCount p = 0 := by
  classical
  have h (e : Fin 1 × Fin 1) : ¬ e.1 < e.2 := by rw [Subsingleton.elim e.1 e.2]; simp
  simp [ripsOnePairCount, h]

end MathlibExtTest.Topology.TDA
