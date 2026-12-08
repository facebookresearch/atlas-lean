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
# Cofinal sequence indices and the least-ceiling adjunction

For a monotone cofinal map u : ℕ → ℕ, define c(n) as the least index i
such that n ≤ u(i). The equivalence c(n) ≤ i ↔ n ≤ u(i) shows that c
is monotone and is left adjoint to u on the natural-number order.

Passing to opposite categories gives u ⊣ c on ℕᵒᵖ, with unit and counit
given by the order inequalities. Thus the inverse-sequence index functor
associated with u is initial, so restricting an inverse sequence along u
preserves its limit.
The maps n ↦ n + k and n ↦ 2 * n give finite-tail and even-subsequence examples.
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

/-- On ℕᵒᵖ, the index functor is left adjoint to the least-ceiling functor.
The unit and counit are induced by the ceiling inequalities. -/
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
