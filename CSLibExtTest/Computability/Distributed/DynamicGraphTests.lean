/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.DynamicGraph

/-! Ordinary clients of the temporal-path interface on finite graphs. -/

open Cslib.Distributed

/-- Round zero has only self-loops. Later rounds allow every edge. -/
private def roundEdge (t : ℕ) (i j : Bool) : Prop :=
  i = j ∨ 0 < t

example : TemporalPath roundEdge 0 0 false false := rfl

example : ¬ TemporalPath roundEdge 0 0 false true := by
  rw [TemporalPath.zero_iff]
  decide

example : ¬ TemporalPath roundEdge 0 1 false true := by
  rw [TemporalPath.one_iff]
  change ¬ (false = true ∨ 0 < 0)
  decide

example : TemporalPath roundEdge 0 2 false true := by
  apply TemporalPath.succ_iff.mpr
  exact ⟨false, TemporalPath.one_iff.mpr (Or.inl rfl), Or.inr (by decide)⟩

example : TemporalPath roundEdge 5 3 true true :=
  TemporalPath.self (G := roundEdge) (fun _ _ => Or.inl rfl) 5 3 true

example : TemporalPath roundEdge 0 (1 + 1) false true :=
  (TemporalPath.one_iff.mpr (Or.inl rfl) : TemporalPath roundEdge 0 1 false false).append
    (TemporalPath.one_iff.mpr (Or.inr (by decide)))

example : TemporalPath (fun t => roundEdge (1 + t)) 0 1 false true :=
  (TemporalPath.shift roundEdge 1 0 1 false true).mpr
    (TemporalPath.one_iff.mpr (Or.inr (by decide)))

example : TemporalPath roundEdge 1 (Fintype.card Bool * 2) false true := by
  apply TemporalPath.uniform_radius (G := roundEdge) (s := 1) (fun _ _ => Or.inl rfl) _ (by decide)
  intro t _ j
  exact .single (TemporalPath.succ_iff.mpr
    ⟨false, TemporalPath.one_iff.mpr (Or.inl rfl), Or.inr (Nat.zero_lt_succ t)⟩)

example : TemporalPath roundEdge 1 (Fintype.card Bool * 1) false true := by
  apply TemporalPath.uniform_radius_of_root_set (G := roundEdge) (s := 1) (Z := Finset.univ)
    (fun _ _ => Or.inl rfl) _ (by decide) (Finset.mem_univ _)
  intro t ht i
  exact ⟨fun _ _ => .single (TemporalPath.one_iff.mpr (Or.inr ht)),
    fun _ => Finset.mem_univ i⟩

example : TemporalPath (fun _ _ _ => True) 7 (Fintype.card (Fin 1) * 0)
    (0 : Fin 1) 0 := by
  apply TemporalPath.uniform_radius (s := 7) (fun _ _ => trivial) _ le_rfl
  intro t _ j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact .refl

/-- Each round flips the vertex, so waiting in place is impossible. -/
private def flipEdge (_ : ℕ) (i j : Bool) : Prop :=
  i ≠ j

example : ¬ TemporalPath flipEdge 0 1 false false :=
  fun h => TemporalPath.one_iff.mp h rfl

example : ∀ t j, Relation.ReflTransGen (TemporalPath flipEdge t 1) false j := by
  intro t j
  cases j
  · exact .refl
  · exact .single (TemporalPath.one_iff.mpr Bool.false_ne_true)

example : ¬ TemporalPath flipEdge 0 2 false true := by
  rintro h
  obtain ⟨k, hk, hkt⟩ := TemporalPath.succ_iff.mp h
  have hfk := TemporalPath.one_iff.mp hk
  cases k
  · exact hfk rfl
  · exact hkt rfl
