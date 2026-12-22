/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniformPairStressInverse
import Mathlib.Tactic

open Real MeasureTheory InformationTheory

-- Both mean readings, 5/6 and 13/6, fix the ordered component limits at 4 and 2.
example (a b : ℝ) (bp : 0<b) (ord : b≤a) :
    let f := fun x : ℝ => 1-x/a; let g := fun x : ℝ => 1-x/b
    (∫ x in (0:ℝ)..b,f x*g x)=5/6 →
      (∫ x in (0:ℝ)..b,f x+g x-f x*g x)+(∫ x in b..a,f x)=13/6 → a=4 ∧ b=2 := by
  intro f g small large
  have h := (uniform_pair_stress_inverse a b bp ord).2.2.2
  change (∫ x in (0:ℝ)..b,(1-x/a)*(1-x/b))=_ at small
  dsimp only [f,g] at large
  rw [small,large] at h; norm_num at h; exact ⟨h.1,h.2.1⟩
