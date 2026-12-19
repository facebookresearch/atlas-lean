/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourBearingBlurredRectangle
import Mathlib.Tactic

open InformationTheory Real

-- The bearing with cosine 4/5 and sine 3/5 avoids the blind direction.
-- These four readings identify lengths three and one and a unit instrument offset.
example (A B G R S : ℝ) (h : B<A) (norm : R^2+S^2=1) :
    let f := fun a b g r s : ℝ => (g+a*r+b*s,g+a*s+b*r,
      g+(a*(r+s)+b*(r-s))/sqrt 2,g+(a*(r-s)+b*(r+s))/sqrt 2)
    f 3 1 1 (4/5) (3/5)=f A B G R S → A=3 ∧ B=1 ∧ G=1 := by
  intro f obs
  have z := (four_bearing_blurred_rectangle 3 1 1 (4/5) (3/5) A B G R S
    (by norm_num) h (by norm_num) norm).mp obs
  rcases z.2.2.2 with ⟨a,b,g⟩|⟨angle,_⟩
  · exact ⟨a.symm,b.symm,g.symm⟩
  · have sq := sq_sqrt (by norm_num : (0:ℝ)≤2)
    have e : sqrt 2=7/4 := by linarith only [angle]
    rw [e] at sq; norm_num at sq
