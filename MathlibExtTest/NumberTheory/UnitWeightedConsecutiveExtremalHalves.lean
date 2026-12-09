/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.IntervalCases
import MathlibExt.NumberTheory.UnitWeightedConsecutiveExtremalHalves

open MetaMathlibExt

-- Check the whole length-three sequence independently over all endpoints and unit weights.
example : ∀ i j : Fin 3, i ≤ j → ∀ a : Fin 3 → ZMod 4,
    (∀ k : Fin 3, k ∈ Finset.Icc i j → IsUnit (a k)) →
      ∑ k ∈ Finset.Icc i j, a k * (![2, 1, 2] : Fin 3 → ZMod 4) k ≠ 0 := by
  decide

-- An even center or an additional odd entry can each yield a vanishing interval.
example : ∑ k ∈ Finset.Icc (0 : Fin 3) 1, (![2, 2, 2] : Fin 3 → ZMod 4) k = 0 := by
  decide

example : ∑ k ∈ Finset.Icc (0 : Fin 3) 1,
    (![1, 3, 1] : Fin 3 → ZMod 4) k * (![1, 1, 2] : Fin 3 → ZMod 4) k = 0 := by
  decide

-- Replacing either endpoint by zero gives a singleton zero sum there.
example : (∑ k ∈ Finset.Icc (0 : Fin 3) 0, (![0, 1, 2] : Fin 3 → ZMod 4) k) = 0 ∧
    (∑ k ∈ Finset.Icc (2 : Fin 3) 2, (![2, 1, 0] : Fin 3 → ZMod 4) k) = 0 := by
  decide

-- At exponent one, a nonzero singleton is free of unit-weighted zero sums.
example : ∀ a : ZMod 2, IsUnit a → a * 1 ≠ 0 := by decide

-- Apply the public equivalence to the same positive example using its two reduced singletons.
example :
    let x (i : ℕ) : ZMod (2 ^ (1 + 1)) := if i = 1 then 1 else 2
    ¬ ∃ i j : ℕ, i ≤ j ∧ j < 3 ∧ ∃ a : ℕ → ZMod (2 ^ (1 + 1)),
      (∀ k ∈ Finset.Icc i j, IsUnit (a k)) ∧ ∑ k ∈ Finset.Icc i j, a k * x k = 0 := by
  intro x
  apply (cExtremal_iff_halves 1 x).2
  have singleton_free (y : ℕ → ZMod 2) (hy : y 0 = 1) :
      ¬ ∃ i j : ℕ, i ≤ j ∧ j < 1 ∧ ∃ a : ℕ → ZMod 2,
        (∀ k ∈ Finset.Icc i j, IsUnit (a k)) ∧ ∑ k ∈ Finset.Icc i j, a k * y k = 0 := by
    rintro ⟨i, j, hij, hj, a, ha, hsum⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst i
    subst j
    exact (ha 0 (by simp)).ne_zero (by simpa [hy] using hsum)
  refine ⟨?_, by decide, singleton_free _ (by decide), singleton_free _ (by decide)⟩
  intro i hi hne
  change i < 3 at hi
  change i ≠ 1 at hne
  interval_cases i <;> first | decide | contradiction

-- The boundary case of the equivalence has two empty halves.
example : ¬ ∃ i j : ℕ, i ≤ j ∧ j < 1 ∧ ∃ a : ℕ → ZMod 2,
    (∀ k ∈ Finset.Icc i j, IsUnit (a k)) ∧ ∑ k ∈ Finset.Icc i j, a k * 1 = 0 := by
  apply (cExtremal_iff_halves 0 (fun _ => 1)).2
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro i hi hne
    change i < 1 at hi
    change i ≠ 0 at hne
    omega
  all_goals
    rintro ⟨_, j, _, hj, _⟩
    change j < 0 at hj
    omega
