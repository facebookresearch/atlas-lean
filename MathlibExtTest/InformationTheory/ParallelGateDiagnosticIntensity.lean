/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ParallelGateDiagnosticIntensity
import Mathlib.Tactic

open InformationTheory Set

-- Calibrations at 1 and 19 have a positive rival. The strongest follow-up is 7, not 10.
example : let N:=fun t : ℝ => t^2*(t+1+4)/((t+1)*(t+4)*(t+6))
    let S:=fun x y t : ℝ => t^2/((t+x)*(t+y))
    ∃ x>0,∃ y>0,N 1=S x y 1 ∧ N 19=S x y 19 ∧
      let E:=fun t : ℝ=> |t^2/N t-t^2/S x y t|; E 7=1/6 ∧ E 10<E 7 := by
  intro N S; have law:=parallel_gate_diagnostic_intensity 1 19 (by norm_num) (by norm_num)
  obtain ⟨x,xp,y,yp,hit⟩:=law.2
  have l:=(hit 1 (by norm_num)).mpr (Or.inl rfl); have r:=(hit 19 (by norm_num)).mpr (Or.inr rfl)
  refine ⟨x,xp,y,yp,l,r,?_⟩
  have spec:=law.1 1 (by norm_num) 4 (by norm_num) 6 (by norm_num) x xp y yp (by norm_num) l r
  have root : Real.sqrt (((1:ℝ)+1+4)*(19+1+4))-1-4=7 := by norm_num
  obtain ⟨_,val,best⟩:=spec; rw [root] at val best
  have mid:=best 10 (by constructor <;> norm_num); refine ⟨?_,lt_of_le_of_ne mid.1 ?_⟩
  · convert val using 1; norm_num
  · exact fun e => (by norm_num : ¬(10:ℝ)=7) (mid.2.mp e)
