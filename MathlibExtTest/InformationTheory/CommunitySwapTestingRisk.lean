/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CommunitySwapTestingRisk
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open Finset
open scoped BigOperators

namespace CommunitySwapTestingRiskTest

private lemma twoDraws {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    (∑ w, f w) = ∑ a, ∑ b, f ![a,b] := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply]

example :
    let b := fun (t : ℝ) (z : Bool) => if z then t else 1 - t
    let P := fun (p q : ℝ) (x : Fin 2 → Bool × Bool) =>
      ∏ i, b p (x i).1 * b q (x i).2
    let rule := fun x : Fin 2 → Bool × Bool =>
      if 0 ≤ ∑ i, ((if (x i).1 then (1 : ℝ) else 0) - (if (x i).2 then 1 else 0))
      then (1 : ℝ) else 0
    let risk := fun (T : (Fin 2 → Bool × Bool) → ℝ) =>
      (∑ x, (P (3/4) (1/4) x * (1 - T x) + P (1/4) (3/4) x * T x)) / 2
    risk rule = 5 / 32 ∧
      ∀ T, (∀ x, T x ∈ Set.Icc (0 : ℝ) 1) → 5 / 32 ≤ risk T := by
  classical
  intro b P rule risk
  have h := InformationTheory.community_swap_testing_risk 2
    (p := 3/4) (q := 1/4) (by norm_num) (by norm_num) (by norm_num)
  have overlap :
      (∑ x, min (P (3/4) (1/4) x) (P (1/4) (3/4) x)) / 2 = 5 / 32 := by
    rw [twoDraws]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, P, b, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, min_def]
  have exactRisk : risk rule = 5 / 32 := h.1.trans overlap
  exact ⟨exactRisk, fun T hT => exactRisk ▸ h.2.2.2 T hT⟩


end CommunitySwapTestingRiskTest
