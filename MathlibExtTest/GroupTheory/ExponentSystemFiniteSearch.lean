/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ExponentSystemFiniteSearch

open GroupKnapsack

-- Different powered bases share one name, so both equations must use the same residue.
example {G : Type*} [Group G] (g h : G) (hg : g ^ (2 : ℕ) = 1) (hh : h ^ (2 : ℕ) = 1) :
    ExponentSystemSolvable
      ([[.pow g false, .const g⁻¹], [.pow h false, .const h⁻¹]] :
        List (List (ExponentFactor G Bool))) := by
  apply (exponentSystemSolvable_iff_bounded _ 2 (by decide) ?_).mpr
  · refine ⟨fun _ => 1, ?_⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [ExponentFactor.eval]
  · intro e he a i ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp_all

-- Incompatible equations cannot be accepted by choosing a different exponent in each equation.
example {G : Type*} [Group G] [DecidableEq G] (g : G) (h : g ≠ 1)
    (hg : g ^ (2 : ℕ) = 1) :
    exponentSystemSearch 2
      ([[.pow g false], [.pow g false, .const g⁻¹]] : List (List (ExponentFactor G Bool))) =
      false := by
  let es : List (List (ExponentFactor G Bool)) := [[.pow g false], [.pow g false, .const g⁻¹]]
  change exponentSystemSearch 2 es = false
  have hp : IsExponentSystemPeriod es 2 := by
    intro e he a i ha
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp_all
  cases hsearch : exponentSystemSearch 2 es with
  | false => rfl
  | true =>
    obtain ⟨x, hx⟩ := (exponentSystemSearch_eq_true_iff es 2 (by decide) hp).mp hsearch
    have hfirst : g ^ x false = 1 := by
      simpa [ExponentFactor.eval] using hx [.pow g false] (by simp [es])
    have hsecond : g ^ x false * g⁻¹ = 1 := by
      simpa [ExponentFactor.eval] using hx [.pow g false, .const g⁻¹] (by simp [es])
    rw [hfirst, one_mul, inv_eq_one] at hsecond
    exact (h hsecond).elim

-- There is a unique empty assignment, and an empty system accepts it.
example {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    exponentSystemSearch (Fintype.card G) ([] : List (List (ExponentFactor G (Fin 0)))) = true := by
  apply (exponentSystemSearch_card_eq_true_iff _).mpr
  exact ⟨fun i => Fin.elim0 i, by simp⟩
