/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Periodic points of opposite composites

For two maps `f : α → β` and `g : β → α`, the positive-period points of
`g ∘ f` and `f ∘ g` correspond under `f`. For period `n + 1`, the inverse
applies `n` copies of `f ∘ g` and then `g`. Neither original map needs to be
invertible. All return times agree at corresponding periodic points, so
this correspondence preserves the minimal period as well.
-/

public section

namespace Function

variable {α β : Type*}

private theorem phaseSemiconj (f : α → β) (g : β → α) : Semiconj f (g ∘ f) (f ∘ g) :=
  fun _ ↦ rfl

private theorem isPeriodicPt_iterated_point {F : α → α} {p : ℕ} {x : α}
    (hx : IsPeriodicPt F p x) (n : ℕ) : IsPeriodicPt F p (F^[n] x) := by
  apply hx.map
  intro y
  rw [← iterate_succ_apply F n y, iterate_succ_apply' F n y]

private theorem phase_injective_at_period (f : α → β) (g : β → α) {n : ℕ} {x y : α}
    (hx : IsPeriodicPt (g ∘ f) (n + 1) x) (hy : IsPeriodicPt (g ∘ f) (n + 1) y)
    (heq : f x = f y) : x = y := by
  have ex : (g ∘ f)^[n + 1] x = x := hx
  calc
    x = (g ∘ f)^[n + 1] x := ex.symm
    _ = (g ∘ f)^[n + 1] y := by simp only [iterate_succ_apply, comp_apply, heq]
    _ = y := hy

/-- Map a returning point to the opposite phase. The inverse rotates
back by the rest of the positive-length cycle. -/
@[expose] def rotatePeriodicPoints (f : α → β) (g : β → α) (n : ℕ) :
    {x // IsPeriodicPt (g ∘ f) (n + 1) x} ≃ {y // IsPeriodicPt (f ∘ g) (n + 1) y} where
  toFun x := ⟨f x, by exact x.property.map (phaseSemiconj f g)⟩
  invFun y := ⟨g ((f ∘ g)^[n] y), by
    exact (isPeriodicPt_iterated_point y.property n).map (phaseSemiconj g f)⟩
  left_inv := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    change g ((f ∘ g)^[n] (f x)) = x
    rw [← (phaseSemiconj f g).iterate_right n x]
    exact (iterate_succ_apply' (g ∘ f) n x).symm.trans hx
  right_inv := by
    rintro ⟨y, hy⟩
    apply Subtype.ext
    exact (iterate_succ_apply' (f ∘ g) n y).symm.trans hy

/-- At a point with a positive return time, rotating phases preserves and
reflects every return time, not just the known positive one. -/
theorem isPeriodicPt_comp_rotate_iff (f : α → β) (g : β → α) {n : ℕ} {x : α}
    (hx : IsPeriodicPt (g ∘ f) (n + 1) x) (k : ℕ) :
    IsPeriodicPt (f ∘ g) k (f x) ↔ IsPeriodicPt (g ∘ f) k x := by
  constructor
  · intro h
    change (g ∘ f)^[k] x = x
    apply phase_injective_at_period f g (isPeriodicPt_iterated_point hx k) hx
    exact ((phaseSemiconj f g).iterate_right k x).trans h
  · exact fun h ↦ h.map (phaseSemiconj f g)

/-- In particular the minimal period is independent of which phase starts the orbit. -/
theorem minimalPeriod_comp_rotate (f : α → β) (g : β → α) {n : ℕ} {x : α}
    (hx : IsPeriodicPt (g ∘ f) (n + 1) x) :
    minimalPeriod (f ∘ g) (f x) = minimalPeriod (g ∘ f) x := by
  apply Nat.dvd_antisymm
  · exact isPeriodicPt_iff_minimalPeriod_dvd.mp
      ((isPeriodicPt_minimalPeriod (g ∘ f) x).map (phaseSemiconj f g))
  · exact isPeriodicPt_iff_minimalPeriod_dvd.mp
      ((isPeriodicPt_comp_rotate_iff f g hx _).mp (isPeriodicPt_minimalPeriod (f ∘ g) (f x)))

end Function
