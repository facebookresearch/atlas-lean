/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.ReversibleFiniteStateLaws
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Card

/-! Concrete laws for the reversible-law theorem: one cycle of length two, cycles of lengths
two and three, the identity law with every state fixed, and a law that merges two states. -/

namespace ReversibleFiniteStateLawsTest

open Function Set

private def notLaw : Bool → Bool := fun b => !b

private theorem notLaw_bijective : Bijective notLaw :=
  ⟨fun a b h => by cases a <;> cases b <;> simp_all [notLaw],
    fun b => ⟨!b, by cases b <;> rfl⟩⟩

private theorem range_notLaw (s : Bool) : (range fun k : ℕ => notLaw^[k] s) = univ := by
  refine eq_univ_of_forall fun t => ?_
  rcases Bool.eq_or_eq_not t s with h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩

-- Flipping a bit is one cycle of length two: its square is the identity, and only the
-- constants are conserved, a one-dimensional algebra.
private theorem notLaw_one_cycle :
    (∀ s, (range fun k : ℕ => notLaw^[k] s).ncard = 2) ∧ notLaw^[2] = id ∧
      Module.finrank ℝ (conservedQuantities ℝ ℝ notLaw) = 1 := by
  obtain ⟨-, h2, h3, -⟩ := reversible_laws_finite_state_space ⟨true⟩ notLaw
  obtain ⟨-, -, -, -, hL⟩ := h2 notLaw_bijective
  have hcard (s : Bool) : (range fun k : ℕ => notLaw^[k] s).ncard = 2 := by
    rw [range_notLaw, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hlcm : (Finset.univ.lcm fun s => (range fun k : ℕ => notLaw^[k] s).ncard) = 2 := by
    simp only [hcard]
    decide
  refine ⟨hcard, hlcm ▸ hL, ?_⟩
  rw [(h3 notLaw_bijective).2]
  have hone : (range fun s : Bool => range fun k : ℕ => notLaw^[k] s) = {univ} := by
    simp only [range_notLaw, range_const]
  rw [hone, ncard_singleton]

-- The conserved quantities may take values in any algebra: an integer-valued constant is
-- conserved by `notLaw` over `ℕ`, and the indicator of `true` is not.
private theorem notLaw_integer_quantities :
    (fun _ : Bool => (2 : ℤ)) ∈ conservedQuantities ℕ ℤ notLaw ∧
      (fun b : Bool => if b then (1 : ℤ) else 0) ∉ conservedQuantities ℕ ℤ notLaw := by
  refine ⟨mem_conservedQuantities.mpr rfl, ?_⟩
  rw [mem_conservedQuantities]
  decide

-- The identity law fixes every state, so every function is conserved and the number of cycles
-- is the number of states.
private theorem id_all_fixed :
    conservedQuantities ℝ ℝ (id : Fin 3 → Fin 3) = ⊤ ∧
      Module.finrank ℝ (conservedQuantities ℝ ℝ (id : Fin 3 → Fin 3)) = 3 := by
  obtain ⟨-, -, h3, -⟩ := reversible_laws_finite_state_space ⟨0⟩ (id : Fin 3 → Fin 3)
  refine ⟨eq_top_iff.mpr fun Q _ => mem_conservedQuantities.mpr rfl, ?_⟩
  rw [(h3 bijective_id).2]
  have hfix (s : Fin 3) : (range fun k : ℕ => (id : Fin 3 → Fin 3)^[k] s) = {s} := by
    simp only [iterate_id, id_eq, range_const]
  simp only [hfix]
  rw [← image_univ, (singleton_injective.injOn).ncard_image, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

-- A state that returns after `p > 0` steps visits only its first `p` iterates.
private theorem range_iterate_of_periodic {α : Type*} [DecidableEq α] (f : α → α) (x : α)
    {p : ℕ} (hp : 0 < p) (h : f^[p] x = x) :
    (range fun k : ℕ => f^[k] x) = ↑((Finset.range p).image fun k => f^[k] x) := by
  ext y
  simp only [mem_range, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k % p, Nat.mod_lt _ hp, IsPeriodicPt.iterate_mod_apply h k⟩
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩

private def twoThree : Fin 5 → Fin 5 := ![1, 0, 3, 4, 2]

-- Cycles of lengths two and three: the common power is their least common multiple six,
-- although neither cycle length alone returns every state.
private theorem twoThree_lcm :
    (∀ s, (range fun k : ℕ => twoThree^[k] s).ncard = if s.val < 2 then 2 else 3) ∧
      twoThree^[6] = id ∧ twoThree^[2] ≠ id ∧ twoThree^[3] ≠ id := by
  have hb : Bijective twoThree := by decide
  obtain ⟨-, h2, -, -⟩ := reversible_laws_finite_state_space ⟨0⟩ twoThree
  obtain ⟨-, -, -, -, hL⟩ := h2 hb
  have hcard (s : Fin 5) :
      (range fun k : ℕ => twoThree^[k] s).ncard = if s.val < 2 then 2 else 3 := by
    by_cases hs : s.val < 2
    · have hp : twoThree^[2] s = s := by revert s; decide
      have hc : ((Finset.range 2).image fun k => twoThree^[k] s).card = 2 := by revert s; decide
      rw [range_iterate_of_periodic twoThree s (by decide) hp, ncard_coe_finset, hc]
      simp only [hs, ↓reduceIte]
    · have hp : twoThree^[3] s = s := by revert s; decide
      have hc : ((Finset.range 3).image fun k => twoThree^[k] s).card = 3 := by revert s; decide
      rw [range_iterate_of_periodic twoThree s (by decide) hp, ncard_coe_finset, hc]
      simp only [hs, ↓reduceIte]
  have hlcm : (Finset.univ.lcm fun s => (range fun k : ℕ => twoThree^[k] s).ncard) = 6 := by
    simp only [hcard]
    decide
  exact ⟨hcard, hlcm ▸ hL, by decide, by decide⟩

private def collapse : Bool → Bool := fun _ => false

-- A law that sends both states to `false` is not injective: `true` has no predecessor, and
-- the counting measure is not invariant.
private theorem collapse_irreversible :
    (∃ t, ∀ s, collapse s ≠ t) ∧ ¬∀ A : Set Bool, (collapse ⁻¹' A).ncard = A.ncard := by
  obtain ⟨h1, -, -, h4⟩ := reversible_laws_finite_state_space ⟨true⟩ collapse
  have hni : ¬Injective collapse := fun h => Bool.false_ne_true (h rfl)
  exact ⟨(h4 hni).1, fun h => hni ((h1.out 2 5).mpr h)⟩

end ReversibleFiniteStateLawsTest
