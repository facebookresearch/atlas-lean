/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.FiberBundle.DeletedAxis
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Heights at multiple exceptional fibers and at a closed endpoint -/

open AxisProjection Set Bundle
noncomputable section
namespace AxisProjectionTest

private def d : C(ℝ, ℝ) := ⟨fun x ↦ x ^ 2 - 1, by fun_prop⟩
private def f : C(ℝ, ℝ) := ⟨Real.exp, Real.continuous_exp⟩
private def chart := stretch d f Real.exp_strictMono

-- The same negative parameter gives positive heights over both exceptional
-- fibers but a negative height over the ordinary fiber between them.
example : (chart (-1, -2)).val.2 = Real.exp (-2) ∧
    (chart (1, -2)).val.2 = Real.exp (-2) ∧ (chart (0, -2)).val.2 < 0 := by
  have coord (x : ℝ) := congrArg Prod.snd (stretch_apply d f Real.exp_strictMono x (-2))
  change (chart (-1, -2)).val.2 = _ ∧ (chart (1, -2)).val.2 = _ ∧ (chart (0, -2)).val.2 < 0
  have get (x : ℝ) : (chart (x, -2)).val.2 = Real.exp (-2) + |x ^ 2 - 1| * (-2) := coord x
  rw [get, get, get]; norm_num
  linarith [Real.exp_lt_one_iff.mpr (show (-2 : ℝ) < 0 by norm_num)]

private def clip : C(ℝ, Icc (0 : ℝ) 1) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
private lemma fixes (y : Icc (0 : ℝ) 1) : clip y.val = y := projIcc_val zero_le_one _
private def start : Total (ContinuousMap.id ℝ) (Icc 0 1) := ⟨(2, 5), by norm_num⟩

-- The motion is neither immediate clipping nor transport at constant height.
example : (move (.id ℝ) clip fixes (start, 1)).val.2 = 3 ∧
    (move (.id ℝ) clip fixes (start, 0)).val.2 = 1 ∧
    (move (.id ℝ) clip fixes (start, -2)).val.2 = 5 := by
  rw [move_height (.id ℝ) clip fixes start 1, move_height (.id ℝ) clip fixes start 0,
    move_height (.id ℝ) clip fixes start (-2)]; norm_num [start, clip, projIcc]

-- Removing just the origin leaves an open exceptional fiber with two components.
-- Even a local chart at zero with an arbitrarily chosen fiber is impossible.
example (F : Type*) [TopologicalSpace F] (e : Trivialization F (proj id ({0}ᶜ : Set ℝ))) :
    0 ∉ e.baseSet := by
  intro h
  have hc := (chart_forces_interval e h rfl ((dense_compl_singleton (0 : ℝ)) 0)).2.2
  have bad := hc.isPreconnected.Icc_subset (a := (-1 : ℝ)) (b := 1) (by norm_num) (by norm_num)
    (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
  exact bad rfl

end AxisProjectionTest
