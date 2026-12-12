/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeOrderLengthBiasedBackground
import Mathlib.Tactic

open InformationTheory

-- At lengths 1, 2 and 3 the middle bin is unchanged in the first tilt.
-- The second tilt still identifies its active mass and background.
example (w b W B : Fin 3 → ℝ) (p : ∀ i,0<w i) (S T : ℝ) :
    let l := fun i : Fin 3 => (i.val:ℝ)+1
    (∀ i,w i+b i=W i+B i ∧ w i*(1/2)*l i+b i=W i*S*l i+B i ∧
      w i*(1/5)*(l i)^2+b i=W i*T*(l i)^2+B i) → w 1=W 1 ∧ b 1=B 1 := by
  intro l data
  have z := (three_order_length_biased_background l w b W B (1/2) (1/5) S T
    (by intro i; dsimp [l]; positivity) p (by norm_num) 0 1 2 (by norm_num [l])
    (by norm_num [l]) (by norm_num [l])).mp data
  exact ⟨congrFun z.2.2.1 1,congrFun z.2.2.2 1⟩
