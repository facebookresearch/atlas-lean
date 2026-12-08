/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Operations
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Logic.Function.Iterate

/-!
# Eventually fixed points of a self-map

Let `f` map a set `X` into itself. Every point of `X` that eventually lands on a fixed point of `f`
is itself fixed if and only if no fixed point of `f` in `X` has a preimage in `X` other than
itself.

## Main results

* `Function.forall_exists_iterate_mem_fixedPoints_iff`: the criterion.
-/

@[expose] public section

namespace Function

/-- For `f` mapping `X` into itself, every `y ∈ X` with some iterate `f^[k] y` fixed by `f` is
fixed by `f` if and only if every fixed point `x ∈ X` of `f` has no preimage in `X` besides `x`. -/
theorem forall_exists_iterate_mem_fixedPoints_iff {α : Type*} (f : α → α) {X : Set α}
    (hX_inv : Set.MapsTo f X X) :
    (∀ y ∈ X, (∃ k : ℕ, f^[k] y ∈ fixedPoints f) → y ∈ fixedPoints f) ↔
      (∀ x ∈ X ∩ fixedPoints f, ∀ y ∈ X, f y = x → y = x) := by
  constructor
  · intro h_robust x hx y hyX hy_eq
    have hxX := hx.1
    have hx_fix : x ∈ Function.fixedPoints f := hx.2
    have h1 : f^[1] y ∈ Function.fixedPoints f := by
      simp only [Function.iterate_one, Function.mem_fixedPoints]
      rw [hy_eq]
      exact hx_fix
    have h2 : y ∈ Function.fixedPoints f := h_robust y hyX ⟨1, h1⟩
    have h3 : f y = y := h2
    exact h3.symm.trans hy_eq
  · intro h_simple y hyX ⟨k, hk⟩
    suffices h : ∀ (n : ℕ) (z : α), z ∈ X → f^[n] z ∈ Function.fixedPoints f →
        z ∈ Function.fixedPoints f from h k y hyX hk
    intro n
    induction n with
    | zero => intro z _ h; exact h
    | succ m ih =>
      intro z hz hfz
      have hfz_X : f z ∈ X := hX_inv hz
      have hiter : f^[m] (f z) ∈ Function.fixedPoints f := by
        rwa [Function.iterate_succ_apply] at hfz
      have hfz_fix : f z ∈ Function.fixedPoints f := ih (f z) hfz_X hiter
      have hfz_mem : f z ∈ X ∩ Function.fixedPoints f := ⟨hfz_X, hfz_fix⟩
      have key : z = f z := h_simple (f z) hfz_mem z hz rfl
      change f z = z
      exact key.symm

end Function
