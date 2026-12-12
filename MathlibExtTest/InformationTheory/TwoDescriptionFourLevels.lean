/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoDescriptionFourLevels
import Mathlib.Tactic

open Finset InformationTheory

-- Unequal delivery weights and nonuniform level gaps: the optimum side MSE is 3/4.
-- This compares all bit-label bijections and decoder pairs, not just the natural order.
example : let X : Fin 4 → ℝ := ![0,1,3,4]
    let P := fun i j k l : Fin 4 => ({(min i j,max i j),(min k l,max k l)} : Finset (Fin 4 × Fin 4))
    let E := fun (S : Finset (Fin 4 × Fin 4)) (f : Fin 4 × Fin 4 → ℝ) =>
      (∑ e ∈ S,((X e.1-f e)^2+(X e.2-f e)^2))/4
    let R := fun (π : Equiv.Perm (Fin 4)) f g =>
      (3/4)*E (P (π 0) (π 1) (π 2) (π 3)) f+(1-3/4)*E (P (π 0) (π 2) (π 1) (π 3)) g
    IsLeast {z | ∃ π f g,R π f g=z} (3/4) := by
  intro X P E R
  have h := (two_description_four_levels 0 1 3 4 (3/4) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num,by norm_num⟩).2
  convert h using 1; norm_num
