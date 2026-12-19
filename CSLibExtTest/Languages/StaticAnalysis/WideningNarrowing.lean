/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.WideningNarrowing
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.BoundedOrder.Basic

/-! # Tests for the widening and narrowing operator contracts -/

open Cslib.AbstractInterpretation

-- A widening can overshoot both inputs without being the least upper bound.
example {A : Type*} [PartialOrder A] [OrderTop A] : IsWidening (fun _ _ : A => ⊤) := by
  refine ⟨fun _ _ => le_top, fun _ _ => le_top, ?_⟩
  intro _ y _ _ hstep hstrict
  have h₁ : y 1 = ⊤ := hstep 0
  have h₂ : y 2 = ⊤ := hstep 1
  have hs : y 1 < y 2 := hstrict 1
  rw [h₁, h₂] at hs
  exact (lt_irrefl _) hs

-- A narrowing need not improve the current approximation, nor require a widening.
example {A : Type*} [PartialOrder A] : IsNarrowing (fun a _ : A => a) := by
  refine ⟨fun _ _ h => ⟨h, le_rfl⟩, ?_⟩
  intro _ y _ _ hstep hstrict
  have he : y 1 = y 0 := hstep 0
  have hs : y 1 < y 0 := hstrict 0
  rw [he] at hs
  exact (lt_irrefl _) hs

-- Taking the maximum meets the upper-bound laws but fails the chain condition on ℕ.
example : ¬ IsWidening (max : ℕ → ℕ → ℕ) := by
  intro h
  have hstep : ∀ n : ℕ, n + 1 = max n (n + 1) := fun n =>
    (max_eq_right (Nat.le_succ n)).symm
  exact h.not_stepwise_strict id id monotone_id rfl hstep Nat.lt_succ_self

-- Taking the minimum meets the interval law but fails the chain condition on ℤ.
example : ¬ IsNarrowing (min : ℤ → ℤ → ℤ) := by
  intro h
  let x : ℕ → ℤ := fun n => -(n : ℤ)
  have hx : Antitone x := by
    intro i j hij
    dsimp [x]
    omega
  have hs : ∀ n, x (n + 1) < x n := by
    intro n
    dsimp [x]
    omega
  exact h.not_stepwise_strict x x hx rfl
    (fun n => (min_eq_right (hs n).le).symm) hs
