/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SquaredGapSecantDesign
import Mathlib.Tactic

open Finset InformationTheory

-- A curved response on a symmetric three-point design has fitted slope zero,
-- but a sampled secant has second moment three.
example : let x : Fin 3 → ℝ := ![-1,0,1]; let y : Fin 3 → ℝ := ![1,-2,1]
    let slope := fun i j => (y i-y j)/(x i-x j)
    (∑ i,∑ j,(x i-x j)^2/12*(slope i j*slope i j))=3 := by
  intro x y slope
  have inj : Function.Injective x := by intro i j eq; fin_cases i <;> fin_cases j <;>
                                          norm_num [x] at *
  have h := (squared_gap_secant_design x inj (by norm_num [x,Fin.sum_univ_succ])
    (by norm_num [x,Fin.sum_univ_succ])).2.2.2 y y (by norm_num [y,Fin.sum_univ_succ])
    (by norm_num [y,Fin.sum_univ_succ])
  convert h using 1 <;> norm_num [x,y,slope,Fin.sum_univ_succ]
