/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SymmetricCauchyFloorException
import Mathlib.Tactic

open InformationTheory Set

-- An off-center unit-width line cannot masquerade as a width-two line at these four settings.
example : let F := fun h s g c x : ℝ => c+g/((x-h)^2+s)
    ¬∃ H G C : ℝ,0<G ∧ ∀ x∈({-1,1,-3,3} : Set ℝ),F (1/2) 1 2 7 x=F H 4 G C x := by
  intro F; rintro ⟨H,G,C,Gp,reads⟩
  have bad := (symmetric_cauchy_floor_exception 1 3 (by norm_num)).1 (1/2) 1 2 7 H 4 G C
    (by norm_num) (by norm_num) (by norm_num) Gp (by norm_num) reads
  norm_num at bad
