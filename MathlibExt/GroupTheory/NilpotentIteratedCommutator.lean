/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent

/-!
# Nilpotency class and left-normed commutators

The upper central series of a group reaches the whole group at step `m` exactly when every
left-normed commutator on `m + 1` elements is trivial. The identity starts with the first
argument and folds the commutator over the remaining `m` arguments.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
  version 4.01 (2025), Proposition 6.15, p. 94.
-/

public section

namespace MathlibExt.GroupTheory

open Subgroup
open scoped commutatorElement

/-- **Nilpotency class at most `m` through iterated commutators.** For any group `G` and
`m : ℕ`, the `m`th term of the upper central series is all of `G` if and only if every
left-normed commutator on `m + 1` elements is `1`. The fold starts at the first element `x`
and commutes its accumulator with the successive entries of a list of length `m`, using
`⁅a, b⁆ = a * b * a⁻¹ * b⁻¹`. At `m = 0` the empty fold returns `x`, so the condition says
that `G` is trivial; at `m = 1` it says that `G` is abelian.

See J. S. Milne, *Group Theory*, version 4.01 (2025), Proposition 6.15, p. 94. -/
theorem upperCentralSeries_eq_top_iff_left_normed_commutator_eq_one {G : Type*} [Group G]
    (m : ℕ) : upperCentralSeries G m = ⊤ ↔
      ∀ (x : G) (l : List G), l.length = m → l.foldl (fun a b ↦ ⁅a, b⁆) x = 1 := by
  suffices h : ∀ (n : ℕ) (x : G), x ∈ upperCentralSeries G n ↔
      ∀ l : List G, l.length = n → l.foldl (fun a b ↦ ⁅a, b⁆) x = 1 by
    rw [eq_top_iff']
    exact forall_congr' (h m)
  intro n
  induction n with
  | zero =>
    intro x
    rw [upperCentralSeries_zero, mem_bot]
    refine ⟨?_, fun h ↦ h [] rfl⟩
    intro hx l hl
    rw [List.length_eq_zero_iff.mp hl]
    exact hx
  | succ n ih =>
    intro x
    rw [mem_upperCentralSeries_succ_iff]
    constructor
    · intro h l hl
      cases l with
      | nil => simp at hl
      | cons y l =>
        exact (ih ⁅x, y⁆).mp (h y) l (Nat.succ.inj hl)
    · intro h y
      exact (ih ⁅x, y⁆).mpr fun l hl ↦ h (y :: l) (congrArg Nat.succ hl)

end MathlibExt.GroupTheory
