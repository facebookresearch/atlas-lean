/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PrescribedCellMassEnergy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (cell : BoolCube n → ι)
    (onto : Function.Surjective cell) (m : ι → ℝ) (nn : ∀ j,0 ≤ m j) (unit : ∑ j,m j=1) :
    let C := fun j => univ.filter fun x => cell x=j
    let v := fun j => ((C j).card:ℝ)/(2:ℝ)^n
    ∀ x,m (cell x)=0 → m (cell x)/v (cell x)=0 ∧ (𝔼 x,m (cell x)/v (cell x))=1 := by
  intro C v x z; exact ⟨by rw [z,zero_div],(prescribed_cell_mass_energy cell onto m nn unit).2.1⟩
