/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.RCC8Homeomorph
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.DenselyOrdered

open Cslib.Modal.RCC8

private def interval (a b : ℝ) (h : a < b) : Region ℝ :=
  ⟨Set.Icc a b, ⟨a, le_rfl, h.le⟩, by rw [interior_Icc, closure_Ioo h.ne]⟩

private def inner : Region ℝ := interval 0 1 (by norm_num)
private def outer : Region ℝ := interval 0 2 (by norm_num)
private def shift : ℝ ≃ₜ ℝ := Homeomorph.addRight 3

private theorem isTangential : Rel.tpp.Holds inner outer := by
  change Set.Icc (0 : ℝ) 1 ⊆ Set.Icc 0 2 ∧
    ¬ Set.Icc (0 : ℝ) 1 ⊆ interior (Set.Icc 0 2) ∧ Set.Icc (0 : ℝ) 1 ≠ Set.Icc 0 2
  refine ⟨fun _ hx => ⟨hx.1, hx.2.trans (by norm_num)⟩, ?_, ?_⟩
  · rw [interior_Icc]
    intro h
    exact (lt_irrefl (0 : ℝ)) (h (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)).1
  · intro h
    have hr : (2 : ℝ) ∈ Set.Icc 0 2 := by norm_num
    rw [← h] at hr
    exact (by norm_num : ¬ (2 : ℝ) ≤ 1) hr.2

-- Translation moves the shared endpoint and retains the tangential proper-part label.
example : shift 0 ∈ (inner.mapHomeomorph shift).carrier := by
  apply (inner.mem_mapHomeomorph_iff shift 0).mpr
  change (0 : ℝ) ∈ Set.Icc 0 1
  norm_num

example : Rel.tpp.Holds (inner.mapHomeomorph shift) (outer.mapHomeomorph shift) :=
  (Rel.tpp.holds_mapHomeomorph_iff shift inner outer).mpr isTangential

example : (Region.homeomorphEquiv shift).symm (inner.mapHomeomorph shift) = inner :=
  (Region.homeomorphEquiv shift).symm_apply_apply inner
