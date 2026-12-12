/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedOutputBinaryFrontier
import Mathlib.Tactic

open Real InformationTheory

-- At p=1/3 and q=1/2, a mismatch budget of one third forces dependence.
-- Matching all input ones (so one joint cell is empty) is strictly suboptimal.
example : let p : ℝ := 1/3
    let q : ℝ := 1/2
    let K := fun x y : ℝ => x*(log x-log y)-x+y
    let D := fun x y => K x y+K (p-x) (p-y)+K (q-x) (q-y)+K (1-p-q+x) (1-p-q+y)
    D (1/4) (p*q) < D (1/3) (p*q) := by
  intro p q K D
  have h := fixed_output_binary_frontier p q (1/3) ⟨by norm_num [p],by norm_num [p]⟩
    ⟨by norm_num [q],by norm_num [q]⟩ (by norm_num [p,q])
  have v : max (p*q) ((p+q-1/3)/2)=1/4 := by norm_num [p,q]
  have ok : 0≤(1/3:ℝ) ∧ 1/3≤p ∧ 1/3≤q ∧ 0≤1-p-q+1/3 ∧ p+q-2*(1/3)≤1/3 := by norm_num [p,q]
  have less := h.2.1.2 ⟨1/3,ok,rfl⟩; have eq := (h.2.2 (1/3) ok).2
  rw [v] at less eq
  exact lt_of_le_of_ne less (fun same => (by norm_num : (1/3:ℝ)≠1/4) (eq.mp same.symm))
