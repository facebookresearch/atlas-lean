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
# Lifting periods through finitely covered fibers

Along a semiconjugacy, sample an orbit above a target point every `p`
steps, where `p` is a target return time. The samples stay in one fiber.
A finite cover of that fiber bounds the sum of the transient and return
lengths, measured in samples. In particular, a periodic point with a
nonempty finitely covered fiber has a periodic lift. If the source map
is injective, the transient cancels and every lift is already periodic.
-/

public section

namespace Function.Semiconj

variable {X Y : Type*} {π : X → Y} {f : X → X} {g : Y → Y}
variable {x : X} {y : Y} {p : ℕ}

/-- A sampled orbit above a returning point has a repeated state within the finite-cover bound.
The sample index `i` and return length `r` count blocks of `p` source steps. -/
theorem exists_sampled_period_of_finiteFiberCover (h : Semiconj π f g)
    (returns : IsPeriodicPt g p y) (over : π x = y) (s : Finset X)
    (covers : ∀ z, π z = y → z ∈ s) :
    ∃ i r : ℕ, 0 < r ∧ i + r ≤ s.card ∧ π (f^[p * i] x) = y ∧
      IsPeriodicPt f (p * r) (f^[p * i] x) := by
  have stays (i : ℕ) : π (f^[p * i] x) = y := by
    calc
      π (f^[p * i] x) = g^[p * i] (π x) := h.iterate_right (p * i) x
      _ = y := by
        rw [over]
        exact returns.mul_const i
  let orbit (i : Fin (s.card + 1)) : ↥s := ⟨f^[p * i.val] x, covers _ (stays i.val)⟩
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
  obtain ⟨i, j, hij, same⟩ := collision
  have stepEq : f^[p * i.val] x = f^[p * j.val] x := congrArg Subtype.val same
  have delta : j.val - i.val + i.val = j.val := Nat.sub_add_cancel (Nat.le_of_lt hij)
  refine ⟨i.val, j.val - i.val, Nat.sub_pos_of_lt hij, ?_, stays i.val, ?_⟩
  · rw [Nat.add_comm, delta]
    exact Nat.le_of_lt_succ j.isLt
  · change f^[p * (j.val - i.val)] (f^[p * i.val] x) = f^[p * i.val] x
    rw [← iterate_add_apply, ← Nat.mul_add, delta]
    exact stepEq.symm

/-- A chosen lift of a periodic target point reaches a periodic point in the same fiber. -/
theorem exists_periodic_lift_of_finiteFiberCover (h : Semiconj π f g)
    (positive : 0 < p) (returns : IsPeriodicPt g p y) (over : π x = y) (s : Finset X)
    (covers : ∀ z, π z = y → z ∈ s) :
    ∃ i : ℕ, i < s.card ∧ π (f^[p * i] x) = y ∧ f^[p * i] x ∈ periodicPts f := by
  obtain ⟨i, r, hr, bound, stays, period⟩ :=
    h.exists_sampled_period_of_finiteFiberCover returns over s covers
  exact ⟨i, (Nat.lt_add_of_pos_right hr).trans_le bound, stays,
    mem_periodicPts.mpr ⟨p * r, Nat.mul_pos positive hr, period⟩⟩

/-- For an injective source map, a sampled return after an initial segment is already a
return at the original lift. A positive target return gives a positive source return. -/
theorem exists_period_multiple_of_injective_of_finiteFiberCover (h : Semiconj π f g)
    (inj : Injective f) (returns : IsPeriodicPt g p y) (over : π x = y) (s : Finset X)
    (covers : ∀ z, π z = y → z ∈ s) :
    ∃ r : ℕ, 0 < r ∧ r ≤ s.card ∧ IsPeriodicPt f (p * r) x := by
  obtain ⟨i, r, hr, bound, _, period⟩ :=
    h.exists_sampled_period_of_finiteFiberCover returns over s covers
  have smaller : r ≤ i + r := by
    simpa only [Nat.zero_add] using Nat.add_le_add_right (Nat.zero_le i) r
  refine ⟨r, hr, smaller.trans bound, ?_⟩
  change f^[p * r] x = x
  apply inj.iterate (p * i)
  rw [← iterate_add_apply, Nat.add_comm (p * i) (p * r), iterate_add_apply]
  exact period

end Function.Semiconj
