/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReciprocalPanelParityOrderFiber
import Mathlib.Tactic

open InformationTheory

-- These panels agree on every ordering but cannot share all three peak-scaled meter readings.
example :
    let f := fun a b x : ℝ => (a+b)*x/((x+a)*(x+b))
    (∀ x≥2,∀ y≥2,(f 2 8 x≤f 2 8 y ↔ f 4 4 x≤f 4 4 y)) ∧
      ¬∃ z g Z G : ℝ, 0<g ∧ 0<G ∧ ∀ x∈({4,8,12} : Set ℝ),z+g*f 2 8 x=Z+G*f 4 4 x := by
  have h := @reciprocal_panel_parity_order_fiber 2 8 4 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only; refine ⟨h.2.2.1.mpr (by norm_num),?_⟩
  intro e; have fact := (h.2.2.2.1 (by norm_num)).mp (by convert e using 1; norm_num)
  norm_num at fact
