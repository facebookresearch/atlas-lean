/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianConvexWidthAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real in
example : ∃ u>1,u/cosh u=log 2/cosh (log 2) := by
  obtain ⟨z,pz,turn,up,_,fits⟩ := (gaussian_convex_width_aliases 1 (by norm_num)).2
  have d : 0<cosh z-sinh z := by rw [cosh_eq,sinh_eq]; linarith only [exp_pos (-z)]
  have z1 : 1<z := by
    by_contra! le; nlinarith only [d,turn,mul_nonneg (sub_nonneg.mpr le) (sinh_pos_iff.mpr pz).le]
  have pl : 0<log 2 := log_pos (by norm_num)
  have sml : log 2<1 := by
    have e := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)
    linarith only [e]
  let w := log 2/cosh (log 2)
  have h := up ⟨pl.le,(sml.trans z1).le⟩ ⟨pz.le,le_rfl⟩ (sml.trans z1)
  obtain ⟨l,r,_,_,zr,f⟩ := fits w ⟨div_pos pl (cosh_pos _),h⟩
  exact ⟨r,z1.trans zr,(f r (pz.trans zr)).mpr (Or.inr rfl)⟩

-- Tilting the two component weights translates the symmetric curvature profile:
-- the remaining factor in the density has an affine logarithm.
open Real in
example (a b x : ℝ) (pa : 0<a) :
    let k := fun d t : ℝ => exp (-((t-d)^2)/2)
    exp b*k a x+exp (-b)*k (-a) x =
      exp ((b/a)*x+(b/a)^2/2)*(k a (x+b/a)+k (-a) (x+b/a)) := by
  intro k; dsimp only [k]; rw [mul_add]; simp only [←exp_add]; congr 1 <;> congr 1 <;>
    field_simp [pa.ne'] <;> ring
