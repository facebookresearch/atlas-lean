/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeConditionalOddsSpectrum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real

example {n : ℕ} (p : BoolCube n → ℝ) (hp : ∀ x, 0 < p x) (i j : Fin n)
    (ind : ∀ x, p x*p (flipCoord (flipCoord x i) j) = p (flipCoord x i)*p (flipCoord x j))
    (S : Finset (Fin n)) (hi : i ∈ S) (hj : j ∈ S) :
    boolFourierCoeff n (fun x => log (p x)) S = 0 := by
  let R := fun l k : Fin n => l=i ∧ k=j
  have h := cube_conditional_odds_spectrum p hp R
  apply h.2.1.mp _ S (fun ok => ok i hi j hj ⟨rfl,rfl⟩)
  rintro l k ⟨rfl,rfl⟩ x
  exact (div_eq_one_iff_eq (mul_pos (hp _) (hp _)).ne').mpr (ind x)
