/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.FractionalMatchingDeficiency

open SimpleGraph SimpleGraph.FractionalMatching Finset

-- Triangle on 0,1,2, a claw centered at 3, and an original isolate at 7.
private abbrev mixed := SimpleGraph.fromRel (fun i j : Fin 8 =>
  (i.val < 3 ∧ j.val < 3) ∨ (i.val = 3 ∧ 4 ≤ j.val ∧ j.val < 7))

example : isolates mixed {3} = {4, 5, 6, 7} ∧ deficiency mixed {3} = 3 ∧
    deficiency mixed univ = -8 := by decide +kernel

example : number mixed = 5 / 2 := by
  rw [number_eq]
  have d : maxDeficiency mixed = 3 := by decide +kernel
  rw [d]; norm_num

-- The claw is an obstruction even after counting original isolates correctly.
example : ¬∃ f : Fin 8 → Fin 8 → ℝ, Feasible mixed f ∧ ∀ i, ∑ j, f i j = 1 := by
  rw [perfect_iff_deletions]
  exact fun h => (by decide +kernel : ¬(isolates mixed {3}).card ≤ ({3} : Finset (Fin 8)).card)
    (h {3})

-- Three half-weight edges saturate a triangle, although its vertex count is odd.
example : number (⊤ : SimpleGraph (Fin 3)) = 3 / 2 := by
  rw [number_eq]
  have d : maxDeficiency (⊤ : SimpleGraph (Fin 3)) = 0 := by decide +kernel
  rw [d]; norm_num

example : ∃ f : Fin 3 → Fin 3 → ℝ, Feasible (⊤ : SimpleGraph (Fin 3)) f ∧
    ∀ i, ∑ j, f i j = 1 := by
  rw [perfect_iff_deletions]; decide +kernel

-- No nonemptiness is implicit in the min-max formula.
example : number (⊥ : SimpleGraph (Fin 0)) = 0 := by
  rw [number_eq]
  have d : maxDeficiency (⊥ : SimpleGraph (Fin 0)) = 0 := by decide +kernel
  rw [d]; norm_num

-- The sharp degree-ratio bound on the claw is 1, not 3/2.
private abbrev claw := SimpleGraph.fromRel (fun i j : Fin 4 => i = 0 ∧ j ≠ 0)

example : 1 ≤ number claw ∧ number claw = 1 := by
  have h := degree_ratio claw 1 3 (by decide) (by decide +kernel) (by decide +kernel)
  constructor
  · norm_num at h; exact h
  · rw [number_eq]
    have d : maxDeficiency claw = 2 := by decide +kernel
    rw [d]; norm_num
