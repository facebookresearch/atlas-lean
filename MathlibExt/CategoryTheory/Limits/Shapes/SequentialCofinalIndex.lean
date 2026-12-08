/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Data.Nat.Find
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual cofinal sequence indices and their ceiling adjunction

A monotone cofinal natural-number map has a literal least index whose
image reaches any given stage. Its actual order inequality earns the
ceiling monotonicity. On inverse-sequence categories, the original index
functor is left adjoint to the ceiling functor.

The original unit and counit are the actual order arrows. Native initiality
then gives ordinary inverse-limit invariance. Tails and even subsequences
are actual instances of the same index data, without a supplied initiality
or cofinal comparison isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

namespace CategoryTheory.Limits

structure SequentialCofinalIndex where
  index : ℕ → ℕ
  monotone : Monotone index
  cofinal : ∀ n : ℕ, ∃ i : ℕ, n ≤ index i

namespace SequentialCofinalIndex

variable (u : SequentialCofinalIndex)

def ceiling (n : ℕ) : ℕ := Nat.find (u.cofinal n)

theorem ceiling_spec (n : ℕ) : n ≤ u.index (ceiling u n) := Nat.find_spec (u.cofinal n)

theorem ceiling_le_iff (n i : ℕ) : ceiling u n ≤ i ↔ n ≤ u.index i := by
  constructor
  · intro h
    exact (ceiling_spec u n).trans (u.monotone h)
  · intro h
    exact Nat.find_min' (u.cofinal n) h

theorem ceiling_monotone : Monotone (ceiling u) := by
  intro n m h
  exact (ceiling_le_iff u n (ceiling u m)).mpr (h.trans (ceiling_spec u m))

def functor : ℕᵒᵖ ⥤ ℕᵒᵖ := u.monotone.functor.op
def ceilingFunctor : ℕᵒᵖ ⥤ ℕᵒᵖ := (ceiling_monotone u).functor.op

@[simp]
theorem functor_obj (n : ℕ) : u.functor.obj (op n) = op (u.index n) := rfl

@[simp]
theorem ceilingFunctor_obj (n : ℕ) : u.ceilingFunctor.obj (op n) = op (u.ceiling n) := rfl

/-- The unit and counit are the original inverse-order arrows from the
earned ceiling inequalities. Their triangle equations hold in the native thin category. -/
def adjunction : u.functor ⊣ u.ceilingFunctor where
  unit :=
    { app n := (homOfLE ((ceiling_le_iff u (u.index (unop n)) (unop n)).mpr (le_refl _))).op
      naturality _ _ _ := Subsingleton.elim _ _ }
  counit :=
    { app n := (homOfLE (ceiling_spec u (unop n))).op
      naturality _ _ _ := Subsingleton.elim _ _ }
  left_triangle_components _ := Subsingleton.elim _ _
  right_triangle_components _ := Subsingleton.elim _ _

instance functor_initial : u.functor.Initial := Functor.initial_of_adjunction (adjunction u)

def tail (k : ℕ) : SequentialCofinalIndex where
  index n := n + k
  monotone := fun _ _ h => Nat.add_le_add_right h k
  cofinal n := ⟨n, Nat.le_add_right n k⟩

def even : SequentialCofinalIndex where
  index n := 2 * n
  monotone := fun _ _ h => Nat.mul_le_mul_left 2 h
  cofinal n := ⟨n, by omega⟩

theorem tail_ceiling (k n : ℕ) : (tail k).ceiling n = n - k := by
  apply le_antisymm
  · apply (ceiling_le_iff (tail k) n (n - k)).mpr
    change n ≤ n - k + k
    omega
  · have h := ceiling_spec (tail k) n
    change n ≤ (tail k).ceiling n + k at h
    omega

end SequentialCofinalIndex

end CategoryTheory.Limits
