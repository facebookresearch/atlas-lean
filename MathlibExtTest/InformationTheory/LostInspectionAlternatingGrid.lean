/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LostInspectionAlternatingGrid
import Mathlib.Tactic

open InformationTheory Set

-- Four equally spaced inspections have a strictly worse erasure location.
example : let r := (1+Real.sqrt 13)/3; let h := (3*r+2)/5
    2*r^3+1+(r+1)^3 < (2*h)^3+3*h^3 := by
  intro r h; have hp : 0≤h := by dsimp [h,r]; positivity
  have total : h+h+h+h+h=3*r+2 := by dsimp [h]; ring
  have law := (lost_inspection_alternating_grid.2 h h h h h hp hp hp hp hp total)
  by_contra! bound
  have all : ∀ j : Fin 4,(![(h+h)^3+h^3+h^3+h^3,h^3+(h+h)^3+h^3+h^3,
      h^3+h^3+(h+h)^3+h^3,h^3+h^3+h^3+(h+h)^3] : Fin 4 → ℝ) j≤2*r^3+1+(r+1)^3 := by
    intro j; fin_cases j <;> dsimp <;> linarith only [bound]
  obtain ⟨hr,h1,_⟩ := law.mp all
  have sq:=Real.sq_sqrt (show 0≤(13:ℝ) by norm_num); nlinarith only [hr,h1,sq]
