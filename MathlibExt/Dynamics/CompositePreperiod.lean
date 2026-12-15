/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# First periodic entry for opposite composites

Changing phases along `f : α → β` maps a point entering the `p`-returning
region in `k` steps of `g ∘ f` to one entering it in `k` steps of `f ∘ g`.
Conversely, a return in the rotated phase gives a return in the original
phase after one additional composite step. The first entry times thus
satisfy `target ≤ source ≤ target + 1` whenever either orbit eventually
returns at the prescribed period `p`.
-/

public section

namespace Function

variable {α β : Type*}

private theorem preperiodSemiconj (f : α → β) (g : β → α) :
    Semiconj f (g ∘ f) (f ∘ g) := fun _ ↦ rfl

/-- Forward rotation preserves entry at the same composite-step index. -/
theorem composite_preperiod_entry (f : α → β) (g : β → α) (x : α) (p k : ℕ)
    (h : IsPeriodicPt (g ∘ f) p ((g ∘ f)^[k] x)) :
    IsPeriodicPt (f ∘ g) p ((f ∘ g)^[k] (f x)) := by
  have h' := h.map (preperiodSemiconj f g)
  rwa [(preperiodSemiconj f g).iterate_right k x] at h'

/-- Entry after `k` rotated steps gives entry after `k + 1` original steps. -/
theorem composite_preperiod_entry_succ (f : α → β) (g : β → α) (x : α) (p k : ℕ)
    (h : IsPeriodicPt (f ∘ g) p ((f ∘ g)^[k] (f x))) :
    IsPeriodicPt (g ∘ f) p ((g ∘ f)^[k + 1] x) := by
  have h' := h.map (preperiodSemiconj g f)
  rw [← (preperiodSemiconj f g).iterate_right k x] at h'
  rw [iterate_succ_apply']
  exact h'

/-- Eventual return at the prescribed period is independent of the phase. -/
theorem composite_eventual_periodic_iff (f : α → β) (g : β → α) (x : α) (p : ℕ) :
    (∃ k, IsPeriodicPt (g ∘ f) p ((g ∘ f)^[k] x)) ↔
      ∃ k, IsPeriodicPt (f ∘ g) p ((f ∘ g)^[k] (f x)) := by
  constructor
  · rintro ⟨k, h⟩
    exact ⟨k, composite_preperiod_entry f g x p k h⟩
  · rintro ⟨k, h⟩
    exact ⟨k + 1, composite_preperiod_entry_succ f g x p k h⟩

/-- Comparing the first entry times requires no invertibility or finiteness. -/
theorem composite_preperiod_bounds (f : α → β) (g : β → α) (x : α) (p : ℕ) {i j : ℕ}
    (source : IsLeast {k | IsPeriodicPt (g ∘ f) p ((g ∘ f)^[k] x)} i)
    (target : IsLeast {k | IsPeriodicPt (f ∘ g) p ((f ∘ g)^[k] (f x))} j) :
    j ≤ i ∧ i ≤ j + 1 :=
  ⟨target.2 (composite_preperiod_entry f g x p i source.1),
    source.2 (composite_preperiod_entry_succ f g x p j target.1)⟩

/-- If there is an eventual return, both first entry times exist and differ
by at most one, in the stated direction. -/
theorem exists_composite_preperiod_bounds (f : α → β) (g : β → α) (x : α) (p : ℕ)
    (returns : ∃ k, IsPeriodicPt (g ∘ f) p ((g ∘ f)^[k] x)) :
    ∃ i j : ℕ,
      IsLeast {k | IsPeriodicPt (g ∘ f) p ((g ∘ f)^[k] x)} i ∧
      IsLeast {k | IsPeriodicPt (f ∘ g) p ((f ∘ g)^[k] (f x))} j ∧
      j ≤ i ∧ i ≤ j + 1 := by
  classical
  have rotated := (composite_eventual_periodic_iff f g x p).mp returns
  have hi : IsLeast {k | IsPeriodicPt (g ∘ f) p ((g ∘ f)^[k] x)} (Nat.find returns) :=
    ⟨Nat.find_spec returns, fun _ h ↦ Nat.find_min' returns h⟩
  have hj : IsLeast {k | IsPeriodicPt (f ∘ g) p ((f ∘ g)^[k] (f x))} (Nat.find rotated) :=
    ⟨Nat.find_spec rotated, fun _ h ↦ Nat.find_min' rotated h⟩
  exact ⟨_, _, hi, hj, composite_preperiod_bounds f g x p hi hj⟩

end Function
