/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MetanetworkGibbsIdentifiability
import Mathlib.Combinatorics.SimpleGraph.Star

/-! # Boundary checks for the metanetwork Gibbs model -/

@[expose] public section

open MetanetworkGibbs Finset

private def flat (b : ℝ) : Parameters 2 Unit := ⟨fun _ => 0, fun _ => 0, fun _ => b, fun _ => 0⟩

-- With no edges, changing only the co-presence coefficient cannot change the joint law.
example : probability (⊥ : SimpleGraph (Fin 2)) (flat 0) = probability ⊥ (flat 1) ∧
    (flat 0).presence () + (flat 0).absence () ≠ (flat 1).presence () + (flat 1).absence () := by
  constructor
  · have h : logWeight (⊥ : SimpleGraph (Fin 2)) (flat 0) = logWeight ⊥ (flat 1) := by
      funext l s
      simp only [logWeight_bot, flat]
    funext z
    simp only [probability, h]
  · norm_num [flat]

-- On the edgeless graph, equal laws still recover the species-plus-site field everywhere.
example {n : ℕ} {L : Type*} [Fintype L] {p q : Parameters n L}
    (h : probability (⊥ : SimpleGraph (Fin n)) p = probability ⊥ q) (l : L) (i : Fin n) :
    p.species i + p.site l = q.species i + q.site l := by
  have hd : (⊥ : SimpleGraph (Fin n)).degree i = 0 := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_bot, card_empty]
  simpa only [hd, Nat.cast_zero, mul_zero, add_zero] using (identifiableFields ⊥ h l i).2

-- With the single edge present, the very same parameter change is detectable.
example : probability (⊤ : SimpleGraph (Fin 2)) (flat 0) ≠ probability ⊤ (flat 1) := by
  intro h
  have he : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have eq := identifiableCouplingSum ⊤ ⟨0, 1, he⟩ h ()
  norm_num [flat] at eq

-- On the three-species star the degrees are unequal. Nonzero simultaneous shifts preserve
-- the law on two sites despite changing both interaction parameters and the two intercepts.
example (p : Parameters 3 (Fin 2)) :
    let G := SimpleGraph.starGraph (0 : Fin 3)
    probability G p = probability G (shift G p 2 3) := by
  dsimp only
  apply (probability_eq_iff_shift _ ?_ _ _).2 ⟨2, 3, rfl⟩
  refine ⟨0, 1, ?_⟩
  rw [SimpleGraph.degree_starGraph_center, SimpleGraph.degree_starGraph_of_ne_center (by decide)]
  decide
