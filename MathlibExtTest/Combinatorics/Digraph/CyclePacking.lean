/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.CyclePacking

import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Worked examples for length-constrained cycle packings

* The consistently oriented triangle `0 → 1 → 2 → 0` (no other arcs): with cycle length bound
  `2` no vertex can be packed, with bound `3` all three vertices can.
* A single vertex with a self-loop: no packing for any bound, since packings use no
  self-loops.
-/

open Function MathlibExt.Combinatorics.CyclePacking

@[expose] public section

namespace MathlibExtTest.CyclePacking

/-- The consistently oriented triangle `0 → 1 → 2 → 0`, with no other arcs. -/
def triangle : Digraph (Fin 3) where
  Adj u v := v = u + 1

theorem triangle_adj_iff (u v : Fin 3) : triangle.Adj u v ↔ v = u + 1 := Iff.rfl

theorem fin3_add_one_ne : ∀ a : Fin 3, a + 1 ≠ a := by decide
theorem fin3_add_one_add_one_ne : ∀ a : Fin 3, a + 1 + 1 ≠ a := by decide
theorem fin3_add_three : ∀ a : Fin 3, a + 1 + 1 + 1 = a := by decide
theorem fin3_add_one_add_two : ∀ a : Fin 3, a + 1 + 2 = a := by decide
theorem fin3_add_two_add_one : ∀ a : Fin 3, a + 2 + 1 = a := by decide

/-- With cycle lengths at most `2`, the only packable vertex set of the triangle is `∅`: a
selected vertex `v` would need a 2-cycle `v → v + 1 → v + 2 = v`, impossible in `Fin 3`. -/
theorem triangle_isPackable_two_iff (S : Set (Fin 3)) : IsPackable triangle 2 S ↔ S = ∅ := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    have hp : minimalPeriod σ ⟨v, hv⟩ = 2 :=
      le_antisymm (hσ ⟨v, hv⟩).2.2 (hσ ⟨v, hv⟩).2.1
    have h2 : σ^[2] ⟨v, hv⟩ = ⟨v, hv⟩ := by
      have := iterate_minimalPeriod (f := ⇑σ) (x := ⟨v, hv⟩)
      rwa [hp] at this
    have a1 : ((σ ⟨v, hv⟩ : S) : Fin 3) = v + 1 := (hσ ⟨v, hv⟩).1
    have a2 : ((σ (σ ⟨v, hv⟩) : S) : Fin 3) = ((σ ⟨v, hv⟩ : S) : Fin 3) + 1 :=
      (hσ (σ ⟨v, hv⟩)).1
    have a3 : ((σ (σ ⟨v, hv⟩) : S) : Fin 3) = v := congrArg Subtype.val h2
    rw [a2, a1] at a3
    exact fin3_add_one_add_one_ne v a3
  · rintro rfl
    exact isPackable_empty triangle 2

/-- The successor `v ↦ v + 1` on all vertices of the triangle. -/
def triangleSucc : Equiv.Perm (Set.univ : Set (Fin 3)) where
  toFun x := ⟨x.1 + 1, Set.mem_univ _⟩
  invFun x := ⟨x.1 + 2, Set.mem_univ _⟩
  left_inv x := Subtype.ext (fin3_add_one_add_two x.1)
  right_inv x := Subtype.ext (fin3_add_two_add_one x.1)

theorem triangleSucc_val (x : (Set.univ : Set (Fin 3))) :
    (triangleSucc x : Fin 3) = x + 1 := rfl

/-- `triangleSucc` is a single 3-cycle. -/
theorem minimalPeriod_triangleSucc (x : (Set.univ : Set (Fin 3))) :
    minimalPeriod triangleSucc x = 3 := by
  apply minimalPeriod_eq_prime
  · show triangleSucc (triangleSucc (triangleSucc x)) = x
    apply Subtype.ext
    rw [triangleSucc_val, triangleSucc_val, triangleSucc_val]
    exact fin3_add_three x.1
  · intro hfix
    have h : (triangleSucc x : Fin 3) = x := congrArg Subtype.val hfix
    rw [triangleSucc_val] at h
    exact fin3_add_one_ne x.1 h

/-- With bound `3` the triangle cycle packs all three vertices. -/
theorem triangle_isCyclePacking_three :
    IsCyclePacking triangle 3 Set.univ triangleSucc := fun x =>
  ⟨triangleSucc_val x, by simp [minimalPeriod_triangleSucc],
    by simp [minimalPeriod_triangleSucc]⟩

/-- The bound `3` optimum is all three vertices. -/
theorem triangle_maxCovered_three : maxCovered triangle 3 = 3 := by
  apply le_antisymm
  · simpa using maxCovered_le_card triangle 3
  · have h : IsPackable triangle 3 ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
      rw [Finset.coe_univ]
      exact ⟨triangleSucc, triangle_isCyclePacking_three⟩
    simpa using card_le_maxCovered h

/-- The bound `2` optimum is no vertex at all. -/
theorem triangle_maxCovered_two : maxCovered triangle 2 = 0 := by
  obtain ⟨S, hS, hc⟩ := exists_isPackable_card_eq_maxCovered triangle 2
  rw [← hc, Finset.card_eq_zero, ← Finset.coe_eq_empty]
  exact (triangle_isPackable_two_iff _).mp hS

/-- Raising the bound from `2` to `3` strictly increases the optimum. -/
theorem triangle_maxCovered_two_lt_three : maxCovered triangle 2 < maxCovered triangle 3 := by
  rw [triangle_maxCovered_two, triangle_maxCovered_three]
  decide

/-- One vertex with a self-loop. -/
def loopOnly : Digraph (Fin 1) where
  Adj _ _ := True

/-- A self-loop is never an exchange: nothing is packable for any bound. -/
theorem loopOnly_maxCovered (L : ℕ) : maxCovered loopOnly L = 0 := by
  obtain ⟨S, ⟨σ, hσ⟩, hc⟩ := exists_isPackable_card_eq_maxCovered loopOnly L
  rw [← hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  exact hσ.apply_ne ⟨v, hv⟩ (Subsingleton.elim _ _)

end MathlibExtTest.CyclePacking

/-! Axiom audit (no `sorryAx`, no native reduction, no custom axioms expected). -/
#print axioms MathlibExtTest.CyclePacking.triangle_maxCovered_two
#print axioms MathlibExtTest.CyclePacking.triangle_maxCovered_three
#print axioms MathlibExtTest.CyclePacking.triangle_maxCovered_two_lt_three
#print axioms MathlibExtTest.CyclePacking.loopOnly_maxCovered
#print axioms MathlibExt.Combinatorics.CyclePacking.isPackable_iff_exists_perm
#print axioms MathlibExt.Combinatorics.CyclePacking.maxCovered_eq_iff
#print axioms MathlibExt.Combinatorics.CyclePacking.isGreatest_maxCovered
#print axioms MathlibExt.Combinatorics.CyclePacking.maxCovered_mono
#print axioms MathlibExt.Combinatorics.CyclePacking.maxCovered_eq_zero_of_le_one
