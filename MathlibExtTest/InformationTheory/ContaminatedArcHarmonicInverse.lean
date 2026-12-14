/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ContaminatedArcHarmonicInverse
import Mathlib.Tactic

open Real MeasureTheory InformationTheory

-- An observation law with all four readings equal to those of a half-circle
-- at center zero and mixing fraction 1/2 must have that width and fraction.
example (b c h : ℝ) (bp : 0<b) (hh : h∈Set.Ioo 0 π) :
    let E := fun (a d k : ℝ) (f : ℝ → ℝ) => a*(∫ u in -k..k,f (d+u))/(2*k)+
      (1-a)*(∫ u in (0:ℝ)..2*π,f u)/(2*π)
    let obs := fun a d k => (E a d k cos,E a d k sin,E a d k (fun x => cos (2*x)),
      E a d k (fun x => sin (2*x)))
    obs (1/2) 0 (π/2)=obs b c h → b=1/2 ∧ h=π/2 ∧ cos c=1 := by
  intro E obs e
  have z := ((contaminated_arc_harmonic_inverse (1/2) 0 (π/2) (by norm_num)
    (by constructor <;> linarith only [pi_pos])).2.2.2.2 b c h bp hh).mp e
  exact ⟨z.1.symm,z.2.1.symm,by simpa using z.2.2.1.symm⟩
