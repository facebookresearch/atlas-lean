/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OptionalStageLaplaceAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let L := fun x y p s : ℝ => (1/(1+s*x))*(p+(1-p)/(1+s*y))
    (∀ s≥0,L 2 3 (1/3) s=L 3 2 (1/2) s) ∧
      ∀ X Y P : ℝ,0<X → 0<Y → (L 2 3 (1/3) 1=L X Y P 1 ∧ L 2 3 (1/3) 2=L X Y P 2 ∧
        L 2 3 (1/3) 3=L X Y P 3) → (X=2 ∧ Y=3 ∧ P=1/3) ∨ (X=3 ∧ Y=2 ∧ P=1/2) := by
  intro L
  have h (X Y P : ℝ) (hx : 0<X) (hy : 0<Y) := optional_stage_laplace_aliases 2 3 (1/3) X Y P
    (by norm_num) (by norm_num) hx hy (by norm_num) (by norm_num)
  refine ⟨?_,fun X Y P hx hy z => ?_⟩
  · intro s ps; have z := (h 2 3 (1/3) (by norm_num) (by norm_num)).2 s ps
    change L 2 3 (1/3) s=L 3 2 ((1/3)*3/2) s at z
    norm_num only [show (1/3:ℝ)*3/2=1/2 by norm_num] at z; exact z
  · convert (h X Y P hx hy).1.mp z using 1; norm_num
