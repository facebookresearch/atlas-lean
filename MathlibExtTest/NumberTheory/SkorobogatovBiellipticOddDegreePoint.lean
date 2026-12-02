/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SkorobogatovBiellipticOddDegreePoint
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

open Polynomial
open MathlibExt.NumberTheory.SkorobogatovBiellipticOddDegreePoint

noncomputable section

private def f : ℚ[X] := X ^ 3 + X + 1
private def x : ℚ[X] := X ^ 2 + 1
private def y : ℚ[X] := 3357 * X ^ 2 - 2133 * X + 4851
private def z : ℚ[X] := 2826 * X ^ 2 - 2025 * X + 4158
private def t : ℚ[X] := -42 * X ^ 2 + 24 * X - 54
private def g : ℚ[X] := 3 * (t ^ 4 - 54 * t ^ 2 - 117 * t - 243)

-- Long division gives the same quadratic remainder on all three sides of Creutz's equations.
private def remainder : ℚ[X] := 119199033 - 55496016 * X + 81345870 * X ^ 2

private theorem f_monic : f.Monic := by
  rw [f, add_assoc]
  exact monic_X_pow_add (by compute_degree!)

private theorem remainder_mod : remainder %ₘ f = remainder := by
  apply (modByMonic_eq_self_iff f_monic).2
  have hf : f.degree = 3 := by unfold f; compute_degree!
  rw [hf]
  unfold remainder
  compute_degree!

example : ((x ^ 2 + 1) * y ^ 2) %ₘ f = remainder := by
  rw [← remainder_mod]
  apply modByMonic_eq_of_dvd_sub f_monic
  refine ⟨-72134631 + 86241915 * X - 46284777 * X ^ 2 + 48388752 * X ^ 3 -
    14320962 * X ^ 4 + 11269449 * X ^ 5, ?_⟩
  unfold f x y remainder
  ring

example : ((x ^ 2 + 2) * z ^ 2) %ₘ f = remainder := by
  rw [← remainder_mod]
  apply modByMonic_eq_of_dvd_sub f_monic
  refine ⟨-67332141 + 72308457 * X - 36271476 * X ^ 2 + 35587917 * X ^ 3 -
    11445300 * X ^ 4 + 7986276 * X ^ 5, ?_⟩
  unfold f x z remainder
  ring

example : g %ₘ f = remainder := by
  rw [← remainder_mod]
  apply modByMonic_eq_of_dvd_sub f_monic
  refine ⟨-94144032 + 104701896 * X - 77266224 * X ^ 2 + 56963088 * X ^ 3 -
    21337344 * X ^ 4 + 9335088 * X ^ 5, ?_⟩
  unfold f g t remainder
  ring

example : skorobogatovSurfaceOddDegreePoint := skorobogatovSurfaceOddDegreePoint_holds
