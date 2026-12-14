/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.RCC8Converse
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.DenselyOrdered

open Cslib Cslib.Modal.RCC8

private def interval (a b : ℝ) (h : a < b) : Region ℝ :=
  ⟨Set.Icc a b, ⟨a, le_rfl, h.le⟩, by rw [interior_Icc, closure_Ioo h.ne]⟩

private def nestedInside : Region ℝ := interval 0 1 (by norm_num)
private def nestedOutside : Region ℝ := interval (-1) 2 (by norm_num)

private theorem isProperInteriorPart : Rel.ntpp.Holds nestedInside nestedOutside := by
  change Set.Icc (0 : ℝ) 1 ⊆ interior (Set.Icc (-1) 2) ∧ Set.Icc (0 : ℝ) 1 ≠ Set.Icc (-1) 2
  constructor
  · rw [interior_Icc]
    intro x hx
    exact ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  · intro h
    have hlo : (-1 : ℝ) ∈ Set.Icc (-1) 2 := ⟨le_rfl, by norm_num⟩
    rw [← h] at hlo
    exact (by norm_num : ¬ (0 : ℝ) ≤ -1) hlo.1

-- Reversing two concretely nested intervals changes the directional label.
example : Rel.ntppi.Holds nestedOutside nestedInside :=
  (Rel.holds_converse_iff .ntpp nestedOutside nestedInside).mpr isProperInteriorPart

-- In a restricted family, the inverse proper-part box quantifies over original predecessors.
example {Atom : Type*} {W : Set (Region ℝ)} (v : W → Atom → Prop) (s : W) (φ : Formula Atom) :
    Logic.Modal.Satisfies (model W v) s (Logic.HasDynamicBox.dynBox Rel.ntppi φ) ↔
      ∀ t : W, Rel.ntpp.Holds t.val s.val → Logic.Modal.Satisfies (model W v) t φ :=
  satisfies_converse_box_iff v .ntpp s φ
