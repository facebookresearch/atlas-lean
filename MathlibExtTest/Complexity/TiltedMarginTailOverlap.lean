/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TiltedMarginTailOverlap
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count tilted ordered draws at their actual absolute margins, for
-- six positive levels. Doubling the lower three changes the law but
-- the retained margin distribution at either tilt is identical. The
-- next margin distinguishes these inputs.
example :
    let p : Fin 6 → ℕ := ![1,3,2,4,1,2]; let q : Fin 6 → ℕ := ![2,6,4,4,1,2]
    let bin := fun (v : Fin 6 → ℕ) (t d : ℕ) => ∑ i : Fin 6,∑ j : Fin 6,
      if (i.val-j.val)+(j.val-i.val)=d then v i*v j*t^j.val else 0
    let equal := fun t d => bin p t d*bin q t 5=bin q t d*bin p t 5
    (∀ s : Fin 3,equal 1 (3+s.val) ∧ equal 2 (3+s.val)) ∧ ¬equal 2 2 := by
  intro p q bin equal; refine ⟨?_,by decide⟩; intro s; fin_cases s <;> decide
