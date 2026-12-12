/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TranslatedCubeQuadratureDesign
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (hn : 0 < n) (A : Finset (BoolCube n)) (ne : A.Nonempty)
    (x y : BoolCube n) (nx : x ≠ fun _ => true) (ny : y ≠ fun _ => true)
    (unequal : (A.filter fun z => cubeMul x z∈A).card ≠ (A.filter fun z => cubeMul y z∈A).card) :
    ∃ T : Finset (Fin n), T≠∅ ∧ ((2:ℝ)^n-A.card)/(A.card*((2:ℝ)^n-1)) <
      ((∑ z∈A,cubeChi n T z)/(A.card:ℝ))^2 := by
  obtain ⟨T,nt,_,le,eq⟩ := translated_cube_quadrature_design hn A ne
  exact ⟨T,nt,lt_of_le_of_ne le (fun h => unequal (eq.mp h.symm x y nx ny))⟩
