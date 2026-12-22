/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Basic

/-!
# Reachability by synchronous steps

A synchronous edge takes one step in each coordinate. Reachability in the product therefore
requires coordinate paths of the same length. If both endpoints have self-loops, either path
can wait at its endpoint, so individual reachability suffices. No reflexivity at earlier
vertices is needed.
-/

@[expose] public section

namespace Cslib.Modal.SynchronousReachability

variable {X Y : Type*}

/-- The relation on pairs that takes an edge in both coordinates at once. -/
def syncRel (r : X → X → Prop) (s : Y → Y → Prop) : X × Y → X × Y → Prop :=
  fun p q => r p.1 q.1 ∧ s p.2 q.2

/-- A walk with exactly the given number of edges. Vertices may repeat. -/
def ExactSteps (r : X → X → Prop) : ℕ → X → X → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, ExactSteps r n x z ∧ r z y

/-- Ordinary reflexive-transitive reachability forgets the number of steps. -/
theorem reflTransGen_iff_exists_exactSteps (r : X → X → Prop) (x y : X) :
    Relation.ReflTransGen r x y ↔ ∃ n, ExactSteps r n x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨n, hprefix⟩ := ih
      exact ⟨n + 1, _, hprefix, hstep⟩
  · rintro ⟨n, h⟩
    induction n generalizing y with
    | zero =>
      change x = y at h
      subst y
      exact .refl
    | succ n ih =>
      obtain ⟨z, hprefix, hstep⟩ := h
      exact (ih z hprefix).tail hstep

/-- A synchronous walk of length `n` is exactly a pair of walks of that length. -/
theorem exactSteps_syncRel_iff (r : X → X → Prop) (s : Y → Y → Prop)
    (n : ℕ) (p q : X × Y) :
    ExactSteps (syncRel r s) n p q ↔ ExactSteps r n p.1 q.1 ∧ ExactSteps s n p.2 q.2 := by
  induction n generalizing q with
  | zero =>
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂⟩
  | succ n ih =>
    constructor
    · rintro ⟨z, hprefix, hstep⟩
      obtain ⟨h₁, h₂⟩ := (ih z).mp hprefix
      exact ⟨⟨z.1, h₁, hstep.1⟩, ⟨z.2, h₂, hstep.2⟩⟩
    · rintro ⟨⟨x, h₁, hx⟩, ⟨y, h₂, hy⟩⟩
      exact ⟨(x, y), (ih (x, y)).mpr ⟨h₁, h₂⟩, hx, hy⟩

/-- The two coordinate walks must have a common length, not just exist separately. -/
theorem reflTransGen_syncRel_iff (r : X → X → Prop) (s : Y → Y → Prop) (p q : X × Y) :
    Relation.ReflTransGen (syncRel r s) p q ↔
      ∃ n, ExactSteps r n p.1 q.1 ∧ ExactSteps s n p.2 q.2 := by
  rw [reflTransGen_iff_exists_exactSteps]
  exact ⟨fun ⟨n, h⟩ => ⟨n, (exactSteps_syncRel_iff r s n p q).mp h⟩,
    fun ⟨n, h⟩ => ⟨n, (exactSteps_syncRel_iff r s n p q).mpr h⟩⟩

/-- An endpoint loop pads a walk to any greater length without moving its endpoint. -/
theorem ExactSteps.pad {r : X → X → Prop} {x y : X} {m n : ℕ}
    (h : ExactSteps r m x y) (loop : r y y) (le : m ≤ n) : ExactSteps r n x y := by
  have added (k : ℕ) : ExactSteps r (m + k) x y := by
    induction k with
    | zero => exact h
    | succ k ih => exact ⟨y, ih, loop⟩
  simpa only [Nat.add_sub_of_le le] using added (n - m)

/-- With a loop at each endpoint, separate reachability and synchronous reachability agree. -/
theorem reflTransGen_syncRel_iff_of_end_loops (r : X → X → Prop) (s : Y → Y → Prop)
    (p q : X × Y) (loop₁ : r q.1 q.1) (loop₂ : s q.2 q.2) :
    Relation.ReflTransGen (syncRel r s) p q ↔
      Relation.ReflTransGen r p.1 q.1 ∧ Relation.ReflTransGen s p.2 q.2 := by
  rw [reflTransGen_syncRel_iff, reflTransGen_iff_exists_exactSteps r,
    reflTransGen_iff_exists_exactSteps s]
  constructor
  · rintro ⟨n, h₁, h₂⟩
    exact ⟨⟨n, h₁⟩, ⟨n, h₂⟩⟩
  · rintro ⟨⟨m, h₁⟩, ⟨n, h₂⟩⟩
    exact ⟨max m n, h₁.pad loop₁ (Nat.le_max_left m n), h₂.pad loop₂ (Nat.le_max_right m n)⟩

end Cslib.Modal.SynchronousReachability
