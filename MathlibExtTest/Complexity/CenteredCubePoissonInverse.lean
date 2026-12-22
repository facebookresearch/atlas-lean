/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CenteredCubePoissonInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (mean : (𝔼 x, f x) ≠ 0) :
    ¬ ∃ g : BoolCube n → ℝ, (fun x => ∑ i, (g x - g (flipCoord x i))/2) = f :=
  fun sol => mean ((centered_cube_poisson_inverse f).2.2.1.mp sol)

-- On the two-dimensional cube, the forcing `3 + χ_{0} + 2χ_{0,1}` has centred inverse
-- `χ_{0} + χ_{0,1}`: it solves the equation with `f - 3`, adding a constant keeps it a
-- solution, and the mean-zero condition picks it out.
section TwoCube

private noncomputable def f0 : BoolCube 2 → ℝ := fun x => cubeChi 2 {0} x + 2 * cubeChi 2 {0, 1} x

private noncomputable def u0 : BoolCube 2 → ℝ := fun x => cubeChi 2 {0} x + cubeChi 2 {0, 1} x

private noncomputable def lap (g : BoolCube 2 → ℝ) : BoolCube 2 → ℝ :=
  fun x => ∑ i, (g x - g (flipCoord x i)) / 2

private lemma lap_u0_add (b : ℝ) : lap (fun x => u0 x + b) = f0 := by
  funext x
  simp only [lap, u0, f0, cubeChi, Fin.sum_univ_two, flipCoord]
  rw [Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_singleton]
  simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  cases x 0 <;> cases x 1 <;> norm_num [cubeVal]

private lemma mean_u0 : (𝔼 x, u0 x) = 0 := by
  rw [expect_eq_sum_div_two_pow]
  simp only [u0, Finset.sum_add_distrib]
  rw [sum_cubeChi_eq_ite, sum_cubeChi_eq_ite]
  simp

example : let f := fun x => 3 + f0 x
    let c := boolFourierCoeff 2 f
    let h := fun S : Finset (Fin 2) => if S.Nonempty then c S / S.card else 0
    let u := fun x => ∑ S, h S * cubeChi 2 S x
    u = u0 ∧ lap u = fun x => f x - 3 := by
  intro f c h u
  obtain ⟨mean, eq, -, -⟩ := centered_cube_poisson_inverse f
  have mean' : (𝔼 x, u x) = 0 := mean
  have mf : (𝔼 x, f x) = 3 := by
    rw [expect_eq_sum_div_two_pow]
    simp only [f, f0, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_cubeChi_eq_ite, sum_cubeChi_eq_ite]
    simp
    norm_num
  have hu : lap u = fun x => f x - 3 := by
    funext x
    have e : lap u x = f x - 𝔼 x, f x := eq x
    rw [e, mf]
  have hu0 : lap u = f0 := by
    rw [hu]; funext x; simp [f]
  obtain ⟨-, -, -, uniq⟩ := centered_cube_poisson_inverse f0
  obtain ⟨b, hb⟩ := uniq u hu0
  obtain ⟨b', hb'⟩ := uniq u0 (by have e := lap_u0_add 0; simp only [add_zero] at e; exact e)
  have hub : u = fun x => u0 x + (b - b') := funext fun x => by rw [hb, hb']; ring
  have hzero : b - b' = 0 := by
    rw [hub] at mean'
    simpa [Finset.expect_add_distrib, mean_u0] using mean'
  exact ⟨by rw [hub, hzero]; simp, hu⟩

end TwoCube

-- In dimension zero the operator vanishes, so a forcing with nonzero mean has no solution.
example : ¬ ∃ g : BoolCube 0 → ℝ, (fun x => ∑ i, (g x - g (flipCoord x i)) / 2) = fun _ => 1 := by
  intro sol
  have := (centered_cube_poisson_inverse (fun _ : BoolCube 0 => (1 : ℝ))).2.2.1.mp sol
  simp at this
