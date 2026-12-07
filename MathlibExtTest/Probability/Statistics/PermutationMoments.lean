/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.PermutationMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Exact finite examples for permutation moments -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
open MathlibExt.Probability.Statistics.PermutationMoments

namespace MathlibExtTest.Probability.Statistics.PermutationMoments

private noncomputable def x : Fin 4 → ℝ := ![1, -1, 2, -2]
private noncomputable def z : Fin 4 → ℝ := ![2, 0, -1, -1]
private noncomputable def u : Fin 4 → ℝ := ![0, 3, -1, -2]
private noncomputable def v : Fin 4 → ℝ := ![1, 1, 0, -2]
private noncomputable def y : Fin 4 → ℝ := ![-2, -2, 1, 3]

private theorem hx : ∑ i, x i = 0 := by norm_num [x, Fin.sum_univ_succ]
private theorem hz : ∑ i, z i = 0 := by norm_num [z, Fin.sum_univ_succ]
private theorem hu : ∑ i, u i = 0 := by norm_num [u, Fin.sum_univ_succ]
private theorem hv : ∑ i, v i = 0 := by norm_num [v, Fin.sum_univ_succ]
private theorem hy : ∑ i, y i = 0 := by norm_num [y, Fin.sum_univ_succ]

/-- The statistic uses the permuted row, not just its marginal moments. Swapping two tied values
has no effect; swapping two different values does. -/
example : beta x y 1 = -1 ∧ beta x y (Equiv.swap 0 1) = -1 ∧
    beta x y (Equiv.swap 0 3) = 11 / 4 := by
  norm_num [beta, x, y, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ, Equiv.swap_apply_def]

/-- The smallest allowed sample for the second moment. -/
example : let a : Fin 2 → ℝ := ![-1, 1]; let b : Fin 2 → ℝ := ![2, -2]
    (𝔼 π, beta a b π * beta a b π) = 4 := by
  dsimp only
  rw [expect_beta_mul (by decide) _ _ _ (by norm_num [Fin.sum_univ_succ])
    (by norm_num [Fin.sum_univ_succ])]
  norm_num [cross, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]

/-- Distinct rows with a negative mixed second moment at `n=3`. -/
example : let a : Fin 3 → ℝ := ![2,-1,-1]; let b : Fin 3 → ℝ := ![-1,2,-1]
    let c : Fin 3 → ℝ := ![-1,0,1]; (𝔼 π, beta a c π * beta b c π) = -1 / 3 := by
  dsimp only
  rw [expect_beta_mul (by decide) _ _ _ (by norm_num [Fin.sum_univ_succ])
    (by norm_num [Fin.sum_univ_succ])]
  norm_num [cross, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]

/-- All four rows differ and the permuted row has ties. The exact mixed fourth moment is
negative, so this does not just test a fourth power. -/
example : (𝔼 π, beta x y π * beta z y π * beta u y π * beta v y π) = -23 / 256 := by
  rw [expect_beta_four (by decide) _ _ _ _ _ hx hz hu hv hy]
  norm_num [cross, crossFour, pairings, fourthPower, fourthContraction, patternValues,
    x, z, u, v, y, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]

local instance : MeasurableSpace (Equiv.Perm (Fin 4)) := ⊤

/-- Correlation is signed and nondegenerate for two opposite rows. -/
example : let P := uniformOn (Set.univ : Set (Equiv.Perm (Fin 4)))
    let b := fun i => -x i
    cov[beta x y, beta b y; P] /
      (√cov[beta x y, beta x y; P] * √cov[beta b y, beta b y; P]) = -1 := by
  dsimp only
  have hn : ∑ i, -x i = 0 := by simp [hx]
  have pos : 0 < cross x x := by
    norm_num [cross, x, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]
  have neg : cross (fun i => -x i) (fun i => -x i) = cross x x := by simp [cross]
  have py : 0 < cross y y := by
    norm_num [cross, y, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]
  rw [(correlation_beta (by decide) x (fun i => -x i) y hx hn hy pos (neg ▸ pos) py).2.2,
    neg, Real.mul_self_sqrt pos.le]
  norm_num [cross, x, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]

/-- Repeating the rows `(x,x,z,z)` gives a nonzero, negative covariance of squares. -/
example : cov[fun π => (beta x y π)^2, fun π => (beta z y π)^2; uniformOn Set.univ] =
    -441 / 128 := by
  rw [covariance_beta_sq (by decide) _ _ _ hx hz hy]
  norm_num [cross, crossFour, fourthPower, fourthContraction, patternValues, x, z, y,
    Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]

/-- The index patterns are distinguishable, including the distinct fourth moment. -/
example : (𝔼 π : Equiv.Perm (Fin 4), y (π 0)^2 * y (π 1) * y (π 2)) = -4 ∧
    (𝔼 π : Equiv.Perm (Fin 4), y (π 0) * y (π 1) * y (π 2) * y (π 3)) = 12 := by
  obtain ⟨_, _, _, h, h'⟩ := patternMoments (n := 4) (by decide) y hy
    (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  rw [h, h']
  norm_num [patternValues, cross, fourthPower, y, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]

/-- Equation (6) evaluates the actual sum over 24 distinct ordered tuples. -/
example : (∑ i, ∑ j, ∑ k, ∑ l, if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
    then x i * z j * u k * v l else 0) = -26 := by
  rw [sum_distinct_four _ _ _ _ hx hz hu hv]
  norm_num [cross, crossFour, pairings, x, z, u, v, Fintype.expect_eq_sum_div_card,
    Fin.sum_univ_succ]

/-- A centered constant row, or a zero permuted row, gives an identically zero statistic. -/
example (a : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    beta (fun _ => 0) a π = 0 ∧ beta a (fun _ => 0) π = 0 := by simp [beta]

/-- Without centering, even the asserted zero mean can fail. -/
example : (𝔼 π, beta (fun _ : Fin 2 => 1) (fun _ => 1) π) ≠ 0 := by
  simp [beta]

/-- A constant permuted row and a nonzero centered fixed row refute the second-moment
formula if the centering assumption on the permuted row is removed. -/
example : let a : Fin 2 → ℝ := ![-1,1]; let c : Fin 2 → ℝ := fun _ => 1
    (𝔼 π, beta a c π * beta a c π) ≠ cross c c * cross a a / (2 - 1 : ℝ) := by
  norm_num [beta, cross, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]

/-- A fourth distinct position does not exist below the fourth-moment boundary. -/
example : ¬ Nonempty (Fin 4 ↪ Fin 3) := by
  rintro ⟨e⟩
  have h := Fintype.card_le_of_injective _ e.injective
  simp at h

end MathlibExtTest.Probability.Statistics.PermutationMoments
