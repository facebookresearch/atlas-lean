/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SocialSelection.WorkerSterility
public import Mathlib.Algebra.BigOperators.Fin

/-! # Checks for the colony dynamics of a worker-sterility allele

For single mating, half the daughters of an `Aa,1` colony are `aa`. For double mating under
dominant sterility, three quarters of the workers of an `Aa,1` colony are sterile. For single
mating under recessive sterility, half the drones of an `Aa,1` colony carry `A`, whatever `p`,
and the number of `aa` gynes is `r_{1/2} X_{Aa,1} / 2 + r_1 X_{aa,1}`. With `c ≠ 0` colonies,
all of type `AA,0`, `c` gynes, all `AA`, and `c` drones, all `A`, the colony vector field
vanishes. -/

open Domains.Biology.PopulationGenetics.WorkerSterility

/-- For single mating, half the daughters of an `Aa,1` colony are `aa`. -/
example : daughterFraction 1 (.Aa, 1) .aa = 1 / 2 := by
  rw [(daughterFraction_heterozygousQueen (n := 1) 1).2.2]
  norm_num

/-- For double mating under dominant sterility, the sterile fraction of the workers of an `Aa,1`
colony is `3/4`. -/
example : sterileFraction .dominant 2 (.Aa, 1) = 3 / 4 := by
  rw [(sterileFraction_dominant (n := 2) 1).2.1]
  norm_num

/-- For single mating under recessive sterility, half the drones of an `Aa,1` colony carry `A`,
for every `p`. -/
example (p : ℝ → ℝ) : droneFraction .recessive p 1 (.Aa, 1) .A = 1 / 2 := by
  rw [(droneFraction_recessive (n := 1) p 1).2.1]
  norm_num

/-- For single mating under recessive sterility, the number of `aa` gynes is
`r_{1/2} X_{Aa,1} / 2 + r_1 X_{aa,1}`. -/
example (r : ℝ → ℝ) (X : Colony 1 → ℝ) :
    gyneNumber .recessive r 1 X .aa = 1 / 2 * r (1 / 2) * X (.Aa, 1) + r 1 * X (.aa, 1) := by
  rw [(gyneNumber_recessive r X).2.2, Fin.sum_univ_two]
  norm_num

/-- With `c ≠ 0` colonies, all of type `AA,0`, `c` gynes, all `AA`, and `c` drones, all `A`, the
colony vector field vanishes. -/
example (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    colonyField n c (fun g => if g = .AA then c else 0) (fun s => if s = .A then c else 0)
      (fun i => if i = (.AA, 0) then c else 0) = 0 := by
  funext ⟨G, m⟩
  have hd : deathRate n c (fun g => if g = .AA then c else 0)
      (fun s => if s = .A then c else 0) = c ^ n := by
    simp only [deathRate, reduceCtorEq, ↓reduceIte, add_zero]
    field_simp
  rw [colonyField, hd]
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨k, rfl⟩
  · cases G <;> simp [mul_comm]
  · cases G <;> simp
