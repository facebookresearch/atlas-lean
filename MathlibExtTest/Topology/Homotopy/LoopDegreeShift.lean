/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.LoopDegreeShift
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Tests of the loop-space degree shift
-/

open Topology HomotopyGroup
open scoped unitInterval Topology.Homotopy

namespace MathlibExtTest.LoopDegreeShift

-- In degree zero the loop parameter survives; flattening the constant zero-cube of a loop
-- of winding k gives the corresponding (generally nonconstant) one-cube.
example (k : ℤ) :
    ∃ a : π_ 0 (Path ((0 : ℝ) : AddCircle (1 : ℝ)) (0 : ℝ)) (Path.refl _),
      haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      AddCircle.windingNumber (pi1MulEquivFundamentalGroup (loopDegreeEquiv 0 _ a)) = k := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let p := AddCircle.zsmulLoop (1 : ℝ) 0 k
  let b : Ω^ (Fin 0) (Path ((0 : ℝ) : AddCircle (1 : ℝ)) (0 : ℝ)) (Path.refl _) :=
    ⟨.const _ p, fun _ ⟨i, _⟩ ↦ i.elim0⟩
  refine ⟨⟦b⟧, ?_⟩
  rw [loopDegreeEquiv_mk]
  exact AddCircle.windingNumber_zsmulLoop 0 k

-- No simple-connectivity or commutativity hypothesis is imposed on the target space.
example {X : Type*} [TopologicalSpace X] (x : X) (n : ℕ) (a b : π_ (n + 1) (Path x x)
    (Path.refl x)) : loopDegreeMulEquiv n x (a * b⁻¹) =
    loopDegreeMulEquiv n x a * (loopDegreeMulEquiv n x b)⁻¹ := by simp

end MathlibExtTest.LoopDegreeShift
