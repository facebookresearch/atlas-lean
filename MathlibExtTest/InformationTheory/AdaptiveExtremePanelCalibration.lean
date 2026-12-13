/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AdaptiveExtremePanelCalibration
import Mathlib.Tactic

open InformationTheory Set

-- An equally pooled late read admits both a quarter and a third, with genuine selectors.
example : let F := fun p a g b (n : ℕ) => b+g*(a*p^n+(1-a)*(1-(1-p)^n))
    let obs := fun (f : ℕ → ℝ) => (f 1,f 2,f 3,(f 4+f 5)/2)
    ∃ a∈Ioo (0:ℝ) 1,∃ A∈Ioo (0:ℝ) 1,∃ g>0,∃ G>0,∃ b B : ℝ,
      obs (F (1/4) a g b)=obs (F (1/3) A G B) := by
  intro F obs
  obtain ⟨a,ai,A,Ai,g,gp,G,Gp,b,B,eq⟩ := (adaptive_extreme_panel_calibration (1/4) (1/3)
    (by constructor <;> norm_num) (by constructor <;> norm_num)).2 (1/2)
    (by constructor <;> norm_num)
  refine ⟨a,ai,A,Ai,g,gp,G,Gp,b,B,?_⟩
  let f := F (1/4) a g b; let h := F (1/3) A G B
  change (f 1,f 2,f 3,(1-1/2)*f 4+(1/2)*f 5)=(h 1,h 2,h 3,(1-1/2)*h 4+(1/2)*h 5) at eq
  change (f 1,f 2,f 3,(f 4+f 5)/2)=(h 1,h 2,h 3,(h 4+h 5)/2)
  simp only [Prod.mk.injEq] at eq ⊢; exact ⟨eq.1,eq.2.1,eq.2.2.1,by linarith only [eq.2.2.2]⟩
