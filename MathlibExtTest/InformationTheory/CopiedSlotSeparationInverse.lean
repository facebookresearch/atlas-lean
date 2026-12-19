/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CopiedSlotSeparationInverse
import Mathlib.Tactic

open InformationTheory

-- With no length-one intervals, any other copy rate changes a positive-distance frequency.
example (w W : Fin 5 → ℝ) (w0 : w 0=0) (W0 : W 0=0) (sw : ∑ i,w i=1) (sW : ∑ i,W i=1) :
    ∃ d>0, (∑ i : Fin 5,(2*((1-(1/4))*w i)/((i.val:ℝ)+1)^2)*((i.val+1-d:ℕ):ℝ)) ≠
      ∑ i : Fin 5,(2*((1-(1/3))*W i)/((i.val:ℝ)+1)^2)*((i.val+1-d:ℕ):ℝ) := by
  by_contra! e
  have h := (copied_slot_separation_inverse w W (1/4) (1/3) (by norm_num) (by norm_num)
    sw sW).2.1 (fun i hi => by have h : i=0 := Fin.ext hi; simpa [h] using And.intro w0 W0) e
  norm_num at h
