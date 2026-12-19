/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Fintype.Card

/-!
# Stabilization of iterate ranges under a finite cover

Suppose an iterate of a self-map takes values in a finite set of states.
After at most the size of that set in additional steps, every orbit has
reached a periodic point. Conversely, a periodic point is in the range of
every iterate. Thus the iterate ranges stabilize to the periodic locus,
even when the ambient type is infinite.
-/

public section

namespace Function

variable {X : Type*}

/-- If the range after `k` steps is covered by `s`, each orbit is periodic
at every depth `k + m` with `s.card ≤ m`. -/
theorem iterate_mem_periodicPts_of_finiteRange (f : X → X) (k : ℕ) (s : Finset X)
    (covers : ∀ x, f^[k] x ∈ s) {m : ℕ} (hm : s.card ≤ m) (x : X) :
    f^[k + m] x ∈ periodicPts f := by
  let z := f^[k] x
  let orbit (i : Fin (s.card + 1)) : ↥s :=
    ⟨f^[i.val] z, by
      change f^[i.val] (f^[k] x) ∈ s
      rw [← iterate_add_apply, Nat.add_comm i.val k, iterate_add_apply]
      exact covers (f^[i.val] x)⟩
  have collision : ∃ i j : Fin (s.card + 1), i.val < j.val ∧ orbit i = orbit j := by
    apply Classical.byContradiction
    intro noCollision
    have inj : Injective orbit := by
      intro i j eq
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with lt | same | gt
      · exact False.elim (noCollision ⟨i, j, lt, eq⟩)
      · exact same
      · exact False.elim (noCollision ⟨j, i, gt, eq.symm⟩)
    have impossible := Fintype.card_le_of_injective orbit inj
    rw [Fintype.card_fin, Fintype.card_coe] at impossible
    exact Nat.not_succ_le_self _ impossible
  obtain ⟨i, j, hij, equal⟩ := collision
  have eq : f^[i.val] z = f^[j.val] z := congrArg Subtype.val equal
  have periodAtI : IsPeriodicPt f (j.val - i.val) (f^[i.val] z) := by
    change f^[j.val - i.val] (f^[i.val] z) = f^[i.val] z
    rw [← iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hij)]
    exact eq.symm
  have him := Nat.le_trans (Nat.le_of_lt_succ i.isLt) hm
  have comm : Semiconj (f^[m - i.val]) f f := fun y ↦
    (iterate_succ_apply f (m - i.val) y).symm.trans (iterate_succ_apply' f (m - i.val) y)
  have periodAtM := periodAtI.map comm
  rw [← iterate_add_apply, Nat.sub_add_cancel him] at periodAtM
  refine mem_periodicPts.mpr ⟨j.val - i.val, Nat.sub_pos_of_lt hij, ?_⟩
  rw [Nat.add_comm k m, iterate_add_apply]
  exact periodAtM

private theorem finiteRange_periodic_mem_range (f : X → X) {x : X}
    (hx : x ∈ periodicPts f) (n : ℕ) : x ∈ Set.range (f^[n]) := by
  obtain ⟨p, hp, returns⟩ := mem_periodicPts.mp hx
  have enough : n ≤ n * p := Nat.le_mul_of_pos_right n hp
  refine ⟨f^[n * p - n] x, ?_⟩
  rw [← iterate_add_apply, Nat.add_sub_of_le enough]
  exact returns.const_mul n

/-- Once the finite-cover bound is reached, the iterate image is exactly the periodic locus. -/
theorem range_iterate_eq_periodicPts_of_finiteRange (f : X → X) (k : ℕ) (s : Finset X)
    (covers : ∀ x, f^[k] x ∈ s) {m : ℕ} (hm : s.card ≤ m) :
    Set.range (f^[k + m]) = periodicPts f := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact iterate_mem_periodicPts_of_finiteRange f k s covers hm y
  · intro hx
    exact finiteRange_periodic_mem_range f hx (k + m)

/-- In the finite-cover setting, having preimages at every depth is equivalent to periodicity. -/
theorem iInter_range_iterate_eq_periodicPts_of_finiteRange (f : X → X) (k : ℕ) (s : Finset X)
    (covers : ∀ x, f^[k] x ∈ s) : (⋂ n : ℕ, Set.range (f^[n])) = periodicPts f := by
  ext x
  rw [Set.mem_iInter]
  constructor
  · intro allDepths
    have h := allDepths (k + s.card)
    rw [range_iterate_eq_periodicPts_of_finiteRange f k s covers (Nat.le_refl s.card)] at h
    exact h
  · intro hx n
    exact finiteRange_periodic_mem_range f hx n

end Function
