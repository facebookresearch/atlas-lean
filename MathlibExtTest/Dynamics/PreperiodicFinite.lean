/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.Dynamics.PreperiodicFinite

open Function

-- The coefficient-four statement in the original source.
example {α : Type*} {f : α → α} {h : α → ℝ} {c₀ : ℝ}
    (H : ∀ x, 4 * h x - c₀ ≤ h (f x)) [Northcott h] :
    {x | IsPreperiodicPt f x}.Finite :=
  finite_set_isPreperiodicPt_of_descent (by norm_num) H

-- The real height n ↦ n on ℕ has finite sublevel sets and grows under squaring.
example : {n : ℕ | IsPreperiodicPt (fun x : ℕ ↦ x ^ 2) n}.Finite := by
  let : Northcott (fun n : ℕ ↦ (n : ℝ)) := ⟨fun B ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge B
    refine (Set.finite_le_nat N).subset fun n hn ↦ ?_
    exact_mod_cast (show (n : ℝ) ≤ B from hn).trans hN⟩
  have hsq (n : ℕ) : 4 * (n : ℝ) - 4 ≤ ((n ^ 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  exact finite_set_isPreperiodicPt_of_descent (by norm_num) hsq

example : {n : ℕ | IsPreperiodicPt (fun x : ℕ ↦ x ^ 2) n}.Nonempty := by
  refine ⟨1, isPreperiodicPt_iff_exists_eq_iterate.mpr ?_⟩
  exact ⟨0, 1, Nat.zero_lt_one, rfl⟩

-- The zero height satisfies the growth inequality for the identity but fails Northcott.
example : let h : ℕ → ℝ := fun _ ↦ 0
    (∀ x, 4 * h x - 0 ≤ h (id x)) ∧ ¬Northcott h ∧ {x : ℕ | IsPreperiodicPt id x}.Infinite := by
  dsimp only
  refine ⟨by simp, ?_, ?_⟩
  · intro h
    exact Set.infinite_univ (by simpa using h.finite_le 0)
  · suffices {x : ℕ | IsPreperiodicPt id x} = Set.univ by rw [this]; exact Set.infinite_univ
    exact Set.eq_univ_of_forall fun x ↦
      isPreperiodicPt_iff_exists_eq_iterate.mpr ⟨0, 1, Nat.zero_lt_one, rfl⟩
