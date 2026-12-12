/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.ReversibleFiniteStateLaws
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Fintype.Card

/-! Concrete laws for the reversible-law theorem: one cycle of length two, the identity law
with every state fixed, and a law that merges two states. -/

namespace ReversibleFiniteStateLawsTest

open Function Set

private def flip : Bool → Bool := fun b => !b

private theorem flip_bijective : Bijective flip :=
  ⟨fun a b h => by cases a <;> cases b <;> simp_all [flip],
    fun b => ⟨!b, by cases b <;> rfl⟩⟩

private theorem range_flip (s : Bool) : (range fun k : ℕ => flip^[k] s) = univ := by
  refine eq_univ_of_forall fun t => ?_
  rcases Bool.eq_or_eq_not t s with h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩

-- Flipping a bit is one cycle of length two: its square is the identity, and only the
-- constants are conserved, a one-dimensional algebra.
private theorem flip_one_cycle :
    (∀ s, (range fun k : ℕ => flip^[k] s).ncard = 2) ∧ flip^[2] = id ∧
      Module.finrank ℝ (conservedQuantities flip) = 1 := by
  obtain ⟨-, h2, h3, -⟩ := reversible_laws_finite_state_space ⟨true⟩ flip
  obtain ⟨-, -, -, -, hL⟩ := h2 flip_bijective
  have hcard (s : Bool) : (range fun k : ℕ => flip^[k] s).ncard = 2 := by
    rw [range_flip, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hlcm : (Finset.univ.lcm fun s => (range fun k : ℕ => flip^[k] s).ncard) = 2 := by
    simp only [hcard]
    decide
  refine ⟨hcard, hlcm ▸ hL, ?_⟩
  rw [(h3 flip_bijective).2]
  have hone : (range fun s : Bool => range fun k : ℕ => flip^[k] s) = {univ} := by
    simp only [range_flip, range_const]
  rw [hone, ncard_singleton]

-- The identity law fixes every state, so every function is conserved and the number of cycles
-- is the number of states.
private theorem id_all_fixed :
    conservedQuantities (id : Fin 3 → Fin 3) = ⊤ ∧
      Module.finrank ℝ (conservedQuantities (id : Fin 3 → Fin 3)) = 3 := by
  obtain ⟨-, -, h3, -⟩ := reversible_laws_finite_state_space ⟨0⟩ (id : Fin 3 → Fin 3)
  refine ⟨eq_top_iff.mpr fun Q _ => mem_conservedQuantities.mpr rfl, ?_⟩
  rw [(h3 bijective_id).2]
  have hfix (s : Fin 3) : (range fun k : ℕ => (id : Fin 3 → Fin 3)^[k] s) = {s} := by
    simp only [iterate_id, id_eq, range_const]
  simp only [hfix]
  rw [← image_univ, (singleton_injective.injOn).ncard_image, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private def collapse : Bool → Bool := fun _ => false

-- A law that sends both states to `false` is not injective: `true` has no predecessor, and
-- the counting measure is not invariant.
private theorem collapse_irreversible :
    (∃ t, ∀ s, collapse s ≠ t) ∧ ¬∀ A : Set Bool, (collapse ⁻¹' A).ncard = A.ncard := by
  obtain ⟨h1, -, -, h4⟩ := reversible_laws_finite_state_space ⟨true⟩ collapse
  have hni : ¬Injective collapse := fun h => Bool.false_ne_true (h rfl)
  exact ⟨(h4 hni).1, fun h => hni ((h1.out 2 5).mpr h)⟩

end ReversibleFiniteStateLawsTest
