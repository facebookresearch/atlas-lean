/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.PolynomialRootContinuity
import Mathlib.Tactic.NormNum

open Polynomial
open MathlibExt.Analysis.RootsContinuityWanted

open Classical in
-- A repeated root and a distinct simple root; radius one is exactly half the separation.
example :
    let f : ℂ[X] := (X - C 0) ^ 2 * (X - C 2)
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℂ[X], g.natDegree = 3 →
      (∀ i ≤ 3, ‖g.coeff i - f.coeff i‖ < δ) →
      (g.roots.filter fun w => ‖w‖ < 1).card = 2 ∧
      (g.roots.filter fun w => ‖w - 2‖ < 1).card = 1 := by
  let f : ℂ[X] := (X - C 0) ^ 2 * (X - C 2)
  have hf : f.natDegree = 3 := by
    dsimp only [f]
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
      natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C] <;> decide
  have hfroots : f.roots = ({0} : Multiset ℂ) + {0} + {2} := by
    dsimp only [f]
    rw [pow_two, roots_mul, roots_mul, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    · exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    · exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
  have hmember (z : ℂ) (hz : z ∈ f.roots) : z = 0 ∨ z = 2 := by
    simpa [hfroots] using hz
  have hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → (1 : ℝ) ≤ ‖z - w‖ / 2 := by
    intro z hz w hw hne
    rcases hmember z hz with rfl | rfl <;> rcases hmember w hw with rfl | rfl
    · exact (hne rfl).elim
    · norm_num [Complex.norm_ofNat]
    · norm_num [Complex.norm_ofNat]
    · exact (hne rfl).elim
  have hmult (z : ℂ) : f.rootMultiplicity z =
      (if z = 0 then 2 else 0) + (if z = 2 then 1 else 0) := by
    dsimp only [f]
    rw [pow_two, rootMultiplicity_mul, rootMultiplicity_mul, rootMultiplicity_X_sub_C,
      rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    · by_cases hz : z = 0 <;> simp [hz, eq_comm]
    · exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    · exact mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
  obtain ⟨δ, hδ, h⟩ := exists_pos_delta_roots_disc_card f 3 hf (by decide) 1 (by norm_num) hsep
  refine ⟨δ, hδ, fun g hg hc => ⟨?_, ?_⟩⟩
  · simpa [hmult, sub_zero] using h g hg hc 0 (by simp [hfroots])
  · simpa [hmult] using h g hg hc 2 (by simp [hfroots])
