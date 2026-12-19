/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Finset.Basic

/-!
# Idempotent iterates and the periodic locus

A finite cover of the periodic points gives a common positive return time
at least as large as any prescribed bound. If every orbit reaches the periodic
locus by a uniform depth, a common return time beyond that depth makes the
corresponding iterate a retraction onto the periodic locus. Conversely, the
image of any idempotent positive iterate is exactly the periodic locus,
without any finiteness assumption.
-/

public section

namespace Function

variable {X : Type*}

private theorem common_period_on_finset (f : X → X) (s : Finset X) :
    ∃ p : ℕ, 0 < p ∧ ∀ x ∈ s, x ∈ periodicPts f → IsPeriodicPt f p x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨p, hp, fixed⟩ := ih
    by_cases ha : a ∈ periodicPts f
    · obtain ⟨q, hq, returns⟩ := mem_periodicPts.mp ha
      refine ⟨p * q, Nat.mul_pos hp hq, ?_⟩
      intro x hx periodic
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact returns.const_mul p
      · exact (fixed x hx periodic).mul_const q
    · refine ⟨p, hp, ?_⟩
      intro x hx periodic
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (ha periodic).elim
      · exact fixed x hx periodic

/-- A finite cover of the periodic locus gives common return times past any bound.
The covering set may also contain nonperiodic points. -/
theorem exists_common_period_ge_of_finitePeriodicCover (f : X → X) (s : Finset X)
    (covers : ∀ x ∈ periodicPts f, x ∈ s) (n : ℕ) :
    ∃ p : ℕ, n ≤ p ∧ 0 < p ∧ ∀ x ∈ periodicPts f, IsPeriodicPt f p x := by
  obtain ⟨p, hp, fixed⟩ := common_period_on_finset f s
  refine ⟨(n + 1) * p, (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ hp),
    Nat.mul_pos (Nat.succ_pos n) hp, ?_⟩
  exact fun x hx ↦ (fixed x (covers x hx) hx).const_mul (n + 1)

/-- An idempotent positive iterate has periodic points as its exact range. -/
theorem range_iterate_eq_periodicPts_of_idempotent (f : X → X) {p : ℕ} (positive : 0 < p)
    (idem : ∀ x, f^[p] (f^[p] x) = f^[p] x) : Set.range (f^[p]) = periodicPts f := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact mem_periodicPts.mpr ⟨p, positive, idem y⟩
  · intro hx
    obtain ⟨q, hq, returns⟩ := mem_periodicPts.mp hx
    have enough : p ≤ p * q := Nat.le_mul_of_pos_right p hq
    refine ⟨f^[p * q - p] x, ?_⟩
    rw [← iterate_add_apply, Nat.add_sub_of_le enough]
    exact returns.const_mul p

/-- Uniform entry into a finitely covered periodic locus yields a positive
idempotent iterate at or beyond the entry depth, with precisely that range. -/
theorem exists_idempotent_iterate_of_finitePeriodicCover (f : X → X) (s : Finset X)
    (covers : ∀ x ∈ periodicPts f, x ∈ s) (n : ℕ) (settled : ∀ x, f^[n] x ∈ periodicPts f) :
    ∃ p : ℕ, n ≤ p ∧ 0 < p ∧ (∀ x, f^[p] (f^[p] x) = f^[p] x) ∧
      Set.range (f^[p]) = periodicPts f := by
  obtain ⟨p, hnp, hp, fixed⟩ := exists_common_period_ge_of_finitePeriodicCover f s covers n
  have hit (x : X) : f^[p] x ∈ periodicPts f := by
    have step := settled (f^[p - n] x)
    rw [← iterate_add_apply, Nat.add_sub_of_le hnp] at step
    exact step
  have idem : ∀ x, f^[p] (f^[p] x) = f^[p] x := fun x ↦ fixed (f^[p] x) (hit x)
  exact ⟨p, hnp, hp, idem, range_iterate_eq_periodicPts_of_idempotent f hp idem⟩

end Function
