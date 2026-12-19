/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomWalshInterpolationVolume
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n k : ℕ} (A : Fin k → Finset (Fin n)) (inj : Function.Injective A) :
    ∃ x : Fin k → BoolCube n,
      Matrix.det (fun i j => cubeChi n (A j) (x i)) ≠ 0 := by
  let W : (Fin k → BoolCube n) → Matrix (Fin k) (Fin k) ℝ := fun x i j => cubeChi n (A j) (x i)
  have eq := (random_walsh_interpolation_volume A inj).2.1
  change (𝔼 x, (W x).det^2) = (k.factorial:ℝ) at eq
  by_contra! h
  have z x : (W x).det = 0 := h x
  simp only [z,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Fintype.expect_const] at eq
  exact (show (k.factorial:ℝ) ≠ 0 by positivity) eq.symm
