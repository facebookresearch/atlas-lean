/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.NoMinimalNormPoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set

/-- The constraint set of the theorem. -/
private noncomputable abbrev A : Set C(Icc (0 : ℝ) 1, ℝ) :=
  {f | (∫ x in (0 : ℝ)..1 / 2, f (projIcc 0 1 zero_le_one x)) -
    ∫ x in (1 / 2 : ℝ)..1, f (projIcc 0 1 zero_le_one x) = 1}

-- The set is closed and convex.
example : IsClosed A ∧ Convex ℝ A :=
  ⟨NoMinimalNormPoint.isClosed_convex_not_exists_norm_eq_iInf.1,
    NoMinimalNormPoint.isClosed_convex_not_exists_norm_eq_iInf.2.1⟩

-- In particular no element of the set has norm at most that of every other element.
example : ¬ ∃ f ∈ A, ∀ g ∈ A, ‖f‖ ≤ ‖g‖ := by
  rintro ⟨f, hf, hmin⟩
  refine NoMinimalNormPoint.isClosed_convex_not_exists_norm_eq_iInf.2.2 ⟨f, hf, ?_⟩
  have : Nonempty A := ⟨⟨f, hf⟩⟩
  refine le_antisymm (le_ciInf fun g ↦ hmin g g.2) ?_
  have hbdd : BddBelow (Set.range fun g : A ↦ ‖(g : C(Icc (0 : ℝ) 1, ℝ))‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  exact ciInf_le hbdd ⟨f, hf⟩

-- The set is not empty: `f(x) = -4x` has half-interval integrals `-1/2` and `-3/2`.
open intervalIntegral in
example : A.Nonempty := by
  let f : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ -4 * (x : ℝ), by fun_prop⟩
  refine ⟨f, ?_⟩
  have H {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1) :
      (∫ x in a..b, f (projIcc 0 1 zero_le_one x)) = -4 * ((b ^ 2 - a ^ 2) / 2) := by
    calc _ = ∫ x in a..b, (-4 : ℝ) * x := by
           apply integral_congr
           intro x hx
           rw [uIcc_of_le hab] at hx
           simp [f, projIcc_of_mem zero_le_one
             (show x ∈ Icc (0 : ℝ) 1 from ⟨ha.trans hx.1, hx.2.trans hb⟩)]
         _ = _ := by rw [integral_const_mul, integral_id]
  change (∫ x in (0 : ℝ)..1 / 2, f (projIcc 0 1 zero_le_one x)) -
    (∫ x in (1 / 2 : ℝ)..1, f (projIcc 0 1 zero_le_one x)) = 1
  rw [H (by norm_num) (by norm_num) (by norm_num), H (by norm_num) (by norm_num) (by norm_num)]
  norm_num
