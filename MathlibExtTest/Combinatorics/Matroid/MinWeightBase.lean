/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.MinWeightBase
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for minimum-weight bases of a matroid, on the rank-one uniform matroid on `Fin 3`,
whose bases are the singletons. The reverse exchange turns the base `{0}` into `{1}`. With the
weights `(3, 1, 2)`, no single exchange lightens the base `{1}`, so it has minimum weight; the
weights `(30, 10, 20)` order the elements alike, so `{1}` has minimum weight for them too,
while for `(0, 1, 2)` it does not. -/

@[expose] public section

open Matroid

namespace MathlibExtTest.Combinatorics.Matroid.MinWeightBase

/- The rank-one uniform matroid on `Fin 3`: its bases are the singletons. -/
private noncomputable def singletons : _root_.Matroid (Fin 3) :=
  _root_.Matroid.ofIsBaseOfFinite Set.finite_univ (fun X => ∃ x, X = {x}) ⟨{0}, 0, rfl⟩
    (by
      rintro X Y ⟨x, rfl⟩ ⟨y, rfl⟩ a ⟨ha, hay⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      have hay' : a ≠ y := fun h => hay (h ▸ rfl)
      exact ⟨y, ⟨rfl, fun h => hay' (Set.mem_singleton_iff.1 h).symm⟩, y, by simp⟩)
    (fun _ _ => Set.subset_univ _)

private theorem singletons_isBase (B : Finset (Fin 3)) :
    singletons.IsBase (B : Set (Fin 3)) ↔ ∃ x, B = {x} := by
  change (∃ x, (B : Set (Fin 3)) = {x}) ↔ ∃ x, B = {x}
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, Finset.coe_eq_singleton.1 hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by simp⟩

private theorem isBase_singleton (x : Fin 3) : singletons.IsBase ({x} : Set (Fin 3)) := by
  have := (singletons_isBase {x}).2 ⟨x, rfl⟩
  simpa using this

-- The reverse exchange from the base `{0}` toward the base `{1}` removes `0`.
example :
    ∃ e ∈ ({0} : Set (Fin 3)) \ {1}, singletons.IsBase (insert 1 (({0} : Set (Fin 3)) \ {e})) :=
  (isBase_singleton 0).exists_insert_isBase_of_mem_sdiff (isBase_singleton 1) (by simp)

private def w : Fin 3 → ℝ := ![3, 1, 2]

private def w' : Fin 3 → ℝ := ![30, 10, 20]

-- No single exchange lightens `{1}` for `w`, so `{1}` has minimum `w`-weight.
private theorem min_w : ∀ B' : Finset (Fin 3), singletons.IsBase (B' : Set (Fin 3)) →
    ∑ x ∈ {1}, w x ≤ ∑ x ∈ B', w x := by
  intro B' hB'
  refine (by simpa using isBase_singleton 1 : singletons.IsBase ((({1} : Finset (Fin 3)) :
    Set (Fin 3)))).sum_le_of_forall_exchange (fun e he f hf _ => ?_) hB'
  rw [Finset.mem_singleton] at he hf
  subst he
  fin_cases f <;> simp_all [w]

-- `w'` orders the elements as `w` does, so `{1}` has minimum `w'`-weight.
example : ∀ B' : Finset (Fin 3), singletons.IsBase (B' : Set (Fin 3)) →
    ∑ x ∈ {1}, w' x ≤ ∑ x ∈ B', w' x := by
  refine ((by simpa using isBase_singleton 1 : singletons.IsBase ((({1} : Finset (Fin 3)) :
    Set (Fin 3)))).forall_sum_le_iff (w := w) (w' := w') fun x _ y _ => ?_).1 min_w
  fin_cases x <;> fin_cases y <;> norm_num [w, w']

-- For the weights `(0, 1, 2)`, the base `{0}` is lighter than `{1}`.
example : ¬ ∀ B' : Finset (Fin 3), singletons.IsBase (B' : Set (Fin 3)) →
    ∑ x ∈ {1}, (![0, 1, 2] : Fin 3 → ℝ) x ≤ ∑ x ∈ B', (![0, 1, 2] : Fin 3 → ℝ) x := by
  intro h
  have := h {0} (by simpa using isBase_singleton 0)
  norm_num at this

end MathlibExtTest.Combinatorics.Matroid.MinWeightBase
