/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.OrthantRandomWalk

namespace Cslib.Decidability

open scoped BigOperators ENNReal

private def back : Fin 1 → Set.Icc (-1 : ℤ) 1 := fun _ ↦ ⟨-1, by decide⟩
private def stay : Fin 1 → Set.Icc (-1 : ℤ) 1 := fun _ ↦ ⟨0, by decide⟩
private def forward : Fin 1 → Set.Icc (-1 : ℤ) 1 := fun _ ↦ ⟨1, by decide⟩
private def state (n : ℕ) : Fin 1 → ℕ := fun _ ↦ n

private def walk : OrthantRandomWalk 1 where
  p Λ δ := if (0 : Fin 1) ∈ Λ then (if δ = back then 1 else 0) else
    (if δ = stay then 1 / 3 else 0) + (if δ = forward then 2 / 3 else 0)
  nonneg Λ δ := by split_ifs <;> norm_num
  sum_eq_one Λ := by
    by_cases h : (0 : Fin 1) ∈ Λ
    · simp [h]
    · simp [h, Finset.sum_add_distrib]; norm_num
  zero_of_boundary Λ δ := by
    rintro ⟨i, hi, hd⟩
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    have hs : δ ≠ stay := fun h ↦ by subst δ; contradiction
    have hf : δ ≠ forward := fun h ↦ by subst δ; contradiction
    simp [hi, hs, hf]

-- At the origin, the forbidden decrement has zero mass. The stay probability is not increased.
example : walk.p ∅ back = 0 :=
  walk.zero_of_boundary _ _ ⟨0, Finset.notMem_empty _, rfl⟩

example : (walk.toDTMC (state 0)).transition (state 0) (state 0) = ENNReal.ofReal (1 / 3) := by
  rw [walk.transition_apply_of_step _ _ _ stay (by intro i; rfl)]
  have h : stay ≠ forward := fun h ↦ by have := congrFun h 0; contradiction
  norm_num [walk, state, h]

example : (walk.toDTMC (state 0)).transition (state 0) (state 1) = ENNReal.ofReal (2 / 3) := by
  rw [walk.transition_apply_of_step _ _ _ forward (by intro i; rfl)]
  have h : forward ≠ stay := fun h ↦ by have := congrFun h 0; contradiction
  norm_num [walk, state, h]

-- From the origin even a non-forbidden increment cannot jump three lattice units.
example : (walk.toDTMC (state 0)).transition (state 0) (state 3) = 0 := by
  rw [walk.transition_apply]
  apply Finset.sum_eq_zero
  intro δ _
  have h : ¬ ∀ i, (state 3 i : ℤ) = (state 0 i : ℤ) + (δ i : ℤ) := by
    intro hδ
    have he := hδ 0
    have hle := (δ 0).property.2
    norm_num [state] at he
    omega
  simp [h]

-- The interior face instead has probability one of decrementing, even from a different start.
example : (walk.toDTMC (state 3)).transition (state 2) (state 1) = 1 := by
  rw [walk.transition_apply_of_step _ _ _ back (by decide)]
  norm_num [walk, state]

example : ¬ walk.Deterministic := by
  intro h
  obtain ⟨δ, hδ⟩ := (walk.deterministic_iff_point_mass.mp h) ∅
  have hp := hδ stay
  have h : stay ≠ forward := fun h ↦ by have := congrFun h 0; contradiction
  simp [walk, h] at hp
  split_ifs at hp <;> norm_num at hp

private def zeroDim : OrthantRandomWalk 0 where
  p _ _ := 1
  nonneg _ _ := zero_le_one
  sum_eq_one _ := by simp
  zero_of_boundary _ _ := fun ⟨i, _⟩ ↦ i.elim0

example : zeroDim.Deterministic := by
  rw [zeroDim.deterministic_iff_point_mass]
  intro Λ
  refine ⟨fun i ↦ i.elim0, fun δ ↦ ?_⟩
  rw [ite_eq_left (Subsingleton.elim _ _)]
  rfl

example (z y : Fin 0 → ℕ) : (zeroDim.toDTMC z).transition z y = 1 := by
  rw [zeroDim.transition_apply_of_step z z y (fun i ↦ i.elim0) (fun i ↦ i.elim0)]
  simp [zeroDim]

end Cslib.Decidability
