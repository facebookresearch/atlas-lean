/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MetanetworkGibbsIdentifiability

/-! # Boundary checks for the metanetwork Gibbs model -/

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

-- With the single edge present, the very same parameter change is detectable.
example : probability (⊤ : SimpleGraph (Fin 2)) (flat 0) ≠ probability ⊤ (flat 1) := by
  intro h
  have he : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have eq := (identifiableCombinations ⊤ ⟨0, 1, he⟩ h ()).1
  norm_num [flat] at eq
