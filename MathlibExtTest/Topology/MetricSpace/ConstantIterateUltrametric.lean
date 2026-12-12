/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.ConstantIterateUltrametric
import Mathlib.Tactic.NormNum

/-! # The discrete metric, a two-step chain, and a noncollapsing permutation -/

open Function Set
open scoped NNReal

namespace ConstantIterateUltrametricTest

-- Lebl I v6.3, §7.6, Exercise 7.6.10, p. 300. Nonemptiness is needed to exhibit a value c.
example {X : Type*} [MetricSpace X] [Nonempty X] {f : X → X} {k : ℝ≥0}
    (hd : ∀ x y : X, x ≠ y → dist x y = 1) (hf : ContractingWith k f) :
    ∃ c : X, ∀ x, f x = c := by
  obtain ⟨z⟩ := ‹Nonempty X›
  refine ⟨f z, fun x ↦ ?_⟩
  have hD (a b : X) : dist a b ≤ 1 := by
    rcases eq_or_ne a b with rfl | hab
    · simp
    · exact (hd a b hab).le
  apply hf.iterate_eq_of_pow_mul_lt_separation (n := 1) (s := 1)
    (fun a b hab ↦ (hd a b hab).ge) hD _ x z
  simpa using (show (k : ℝ) < 1 from hf.1)

private def step (i : Fin 3) : Fin 3 := if i = 2 then 1 else 0

-- The map 2 ↦ 1 ↦ 0 ↦ 0 is nonconstant, and the exact optimal diameter is 2 at factor 1/2.
example : IsLeast {D : ℝ | ∃ d : MetricSpace (Fin 3), letI := d
    IsUltrametricDist (Fin 3) ∧ ContractingWith (1 / 2) step ∧
      (∀ x y : Fin 3, x ≠ y → 1 ≤ dist x y) ∧ ∀ x y : Fin 3, dist x y ≤ D} 2 := by
  have h := isLeast_diameter_bound_of_first_constant_iterate step (k := 1 / 2) (by norm_num)
    (by norm_num) 1 (by decide) (show ∃ x y, step^[1] x ≠ step^[1] y from ⟨2, 0, by decide⟩)
  simpa using h

-- The strict inequality in the cutoff cannot become a weak inequality: after one step this
-- example has kD = 1, the separation itself, and two images are still distinct.
example : ∃ d : MetricSpace (Fin 3), letI := d
    ContractingWith (1 / 2) step ∧ (∀ x y : Fin 3, x ≠ y → 1 ≤ dist x y) ∧
      (∀ x y : Fin 3, dist x y ≤ 2) ∧ step 2 ≠ step 0 := by
  obtain ⟨d, _, hf, hs, hD⟩ := (constant_iterate_iff_bounded_ultrametric step
    (k := 1 / 2) (by norm_num) (by norm_num) 1).mp (by decide)
  exact ⟨d, hf, hs, by simpa using hD, by decide⟩

-- An identity on two distinct points cannot fit any finite horizon of the characterization.
example (n : ℕ) : ¬ ∃ d : MetricSpace Bool, letI := d
    IsUltrametricDist Bool ∧ ContractingWith (1 / 2) (id : Bool → Bool) ∧
      (∀ x y : Bool, x ≠ y → 1 ≤ dist x y) ∧ ∀ x y : Bool, dist x y ≤ (2 : ℝ) ^ n := by
  rintro ⟨d, hu, hf, hs, hD⟩
  have he := (constant_iterate_iff_bounded_ultrametric (id : Bool → Bool) (k := 1 / 2)
    (by norm_num) (by norm_num) n).mpr ⟨d, hu, hf, hs, by simpa using hD⟩ false true
  simp at he

-- For an empty space constancy on pairs still makes sense. It does not assert an inhabitant.
example (n : ℕ) : ∃ d : MetricSpace Empty, letI := d
    IsUltrametricDist Empty ∧ ContractingWith (1 / 2) (id : Empty → Empty) ∧
      (∀ x y : Empty, x ≠ y → 1 ≤ dist x y) ∧ ∀ x y : Empty, dist x y ≤ (2 : ℝ) ^ n := by
  obtain ⟨d, hu, hf, hs, _⟩ := (constant_iterate_iff_bounded_ultrametric (id : Empty → Empty)
    (k := 1 / 2) (by norm_num) (by norm_num) n).mp (fun x ↦ nomatch x)
  exact ⟨d, hu, hf, hs, fun x ↦ nomatch x⟩

end ConstantIterateUltrametricTest
