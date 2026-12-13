/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnanimityFreeMajorityBias
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- On five named bits enumerate the layer law itself. Each specified pair is
-- uniform, neither unanimous word occurs, and a positive majority has mass 2/3.
example :
    let cnt := fun (v : BitVec 5) => ((List.range 5).filter fun j => v.getLsbD j).length
    let weight := fun v : BitVec 5 => match cnt v with | 1 => 4 | 3 => 3 | 4 => 2 | _ => 0
    let mass := fun (f : BitVec 5 → Bool) => ((List.range 32).map fun n =>
      let v := BitVec.ofNat 5 n; if f v then weight v else 0).sum
    mass (fun _ => true)=60 ∧ weight 0=0 ∧ weight 31=0 ∧ mass (fun v => decide (3≤cnt v))=40 ∧
      ∀ i j : Fin 5,i≠j → ∀ a b : Bool,
        mass (fun v => (v.getLsbD i.val==a) && (v.getLsbD j.val==b))=15 := by
  intro cnt weight mass; refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro i j; fin_cases i <;> fin_cases j <;> decide
