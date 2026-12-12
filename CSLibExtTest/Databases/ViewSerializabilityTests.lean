/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ViewSerializability

/-!
# Tests for view serializability

One data item (`Unit`) and three transactions `0, 1, 2`.
* The blind-write schedule `r₀(x) w₁(x) w₀(x) w₂(x)` is view-equivalent to the serial schedule
  `r₀(x) w₀(x) w₁(x) w₂(x)`, but it is not conflict-serializable: `r₀(x)` before `w₁(x)` and
  `w₁(x)` before `w₀(x)` put transaction `0` both before and after transaction `1`.
* The schedule `r₀(x) w₀(x) w₁(x)` is conflict-serializable, hence view-serializable.
-/

@[expose] public section

namespace Cslib.Databases.ViewSerializabilityTests

open Cslib.Databases
open scoped List

-- Statement pins.
example {n : ℕ} {X : Type*} {s s' : List (Op n X)} (h : ConflictEquiv s s') :
    ViewEquiv s s' :=
  h.viewEquiv

example {n : ℕ} {X : Type*} {s : List (Op n X)} (h : ConflictSerializable s) :
    ViewSerializable s :=
  h.viewSerializable

/-- `r₀(x)`: transaction `0` reads `x`. -/
def r0 : Op 3 Unit := ⟨0, 0, .read, ()⟩

/-- `w₀(x)`: transaction `0` writes `x`. -/
def w0 : Op 3 Unit := ⟨0, 1, .write, ()⟩

/-- `w₁(x)`: transaction `1` writes `x`. -/
def w1 : Op 3 Unit := ⟨1, 0, .write, ()⟩

/-- `w₂(x)`: transaction `2` writes `x`. -/
def w2 : Op 3 Unit := ⟨2, 0, .write, ()⟩

/-- The blind-write schedule `r₀(x) w₁(x) w₀(x) w₂(x)`. -/
def blind : List (Op 3 Unit) := [r0, w1, w0, w2]

/-- The serial schedule `r₀(x) w₀(x) w₁(x) w₂(x)`. -/
def blindSerial : List (Op 3 Unit) := [r0, w0, w1, w2]

/-- The blind-write schedule is view-serializable: `r₀(x)` reads the initial value and `w₂(x)` is
the final write in both schedules. -/
theorem viewSerializable_blind : ViewSerializable blind :=
  ⟨blindSerial, by decide, by decide⟩

/-- In a list without repeated elements, two elements do not occur in both orders. -/
private theorem pair_sublist_asymm {α : Type*} {a b : α} :
    ∀ {l : List α}, l.Nodup → [a, b] <+ l → [b, a] <+ l → False
  | [], _, h, _ => by simp at h
  | c :: l, hnd, h₁, h₂ => by
    have hc : c ∉ l := (List.nodup_cons.mp hnd).1
    rw [List.sublist_cons_iff] at h₁ h₂
    rcases h₁ with h₁ | ⟨r, hr, h₁⟩
    · rcases h₂ with h₂ | ⟨r', hr', h₂⟩
      · exact pair_sublist_asymm (List.nodup_cons.mp hnd).2 h₁ h₂
      · simp only [List.cons.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact hc (h₁.subset (by simp))
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rcases h₂ with h₂ | ⟨r', hr', -⟩
      · exact hc (h₂.subset (by simp))
      · simp only [List.cons.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact hc (List.singleton_sublist.mp h₁)

/-- The blind-write schedule is not conflict-serializable. -/
theorem not_conflictSerializable_blind : ¬ ConflictSerializable blind := by
  rintro ⟨s', hser, hperm, hord⟩
  have hs' : s'.Nodup := hperm.nodup_iff.mp (by decide)
  have h₁ : [r0, w1] <+ s' := (hord r0 w1 (Or.inr (by decide))).mp (by decide)
  have h₂ : [w1, w0] <+ s' := (hord w1 w0 (Or.inr (by decide))).mp (by decide)
  have hr0 : r0 ∈ s' := hperm.subset (by decide)
  have hw0 : w0 ∈ s' := hperm.subset (by decide)
  have hw1 : w1 ∈ s' := hperm.subset (by decide)
  rcases hser 0 1 (by decide) with h | h
  · exact pair_sublist_asymm hs' (h w0 hw0 w1 hw1 rfl rfl) h₂
  · exact pair_sublist_asymm hs' (h w1 hw1 r0 hr0 rfl rfl) h₁

-- View serializability is strictly weaker than conflict serializability.
example : ∃ s : List (Op 3 Unit), ViewSerializable s ∧ ¬ ConflictSerializable s :=
  ⟨blind, viewSerializable_blind, not_conflictSerializable_blind⟩

/-- The schedule `r₀(x) w₀(x) w₁(x)`. -/
def ordered : List (Op 3 Unit) := [r0, w0, w1]

-- `ordered` is conflict-serializable (every precedence edge goes from `0` to `1`), hence
-- view-serializable.
example : ViewSerializable ordered :=
  ConflictSerializable.viewSerializable
    (conflictSerializable_of_rank (s := ordered) (by decide) (fun i => i.val) (by decide))

end Cslib.Databases.ViewSerializabilityTests
