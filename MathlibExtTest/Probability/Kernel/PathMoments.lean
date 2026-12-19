/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Kernel.PathMoments

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel

-- A bounded observable survives two deterministic identity transitions exactly.
example (x : Bool) :
    (∫ y, (if y = true then (1 : ℝ) else 0)
      ∂pathKernel (fun _ : Unit ↦ (Kernel.id : Kernel Bool Bool)) [(), ()] x) =
      if x = true then 1 else 0 := by
  let f : Bool → ℝ := fun y ↦ if y = true then 1 else 0
  have h := integral_pathKernel_of_eigen (fun _ : Unit ↦ (Kernel.id : Kernel Bool Bool))
    (fun _ ↦ 1) f (Measurable.of_discrete) (C := 1)
    (fun y ↦ by cases y <;> simp [f]) (fun _ y ↦ by simp [Kernel.id_apply]) [(), ()] x
  simpa [f] using h

-- Each transition sets the state to its label. The last label, not the first, wins.
example (x : Bool) :
    let K := fun b : Bool ↦ Kernel.const Bool (Measure.dirac b)
    pathKernel K [false, true] x = Measure.dirac true ∧
      pathKernel K [true, false] x = Measure.dirac false := by
  simp [pathKernel, Kernel.const_apply]
