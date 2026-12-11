/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeContaminationDemixing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (u v : BoolCube n → ℝ) (hu : ∀ x,0≤u x) (hv : ∀ x,0≤v x)
    (U : (∑ x,u x)=1) (V : (∑ x,v x)=1) (left : ∃ x,0<u x ∧ v x=0)
    (right : ∃ x,u x=0 ∧ 0<v x) (a b : ℝ) (ha : 0<a) (ab : a<b) (hb : b<1) :
    let mix := fun t x => (1-t)*u x+t*v x
    ∃ x,0<mix b x ∧ mix a x/mix b x<1 := by
  intro mix
  obtain ⟨x,pos,eq⟩ := (cube_contamination_demixing u v hu hv U V left right a b ha ab hb).2.2.1.1
  exact ⟨x,pos,eq ▸ (div_lt_one (ha.trans ab)).mpr ab⟩
