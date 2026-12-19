/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Sequence.FixedComponent
import Mathlib.Tactic.NormNum

open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.Sequence.HiddenMarkovLaw

example : likelihood (fixedComponent (fun _ : Bool => (1 / 2 : ℝ))
    (fun f (_ : Fin 2) b => if b = f then 1 else 0))
    (extend 1 (fun j => decide (j.val = 0))) 1 = 0 := by
  rw [likelihood_fixedComponent]
  norm_num [Fin.prod_univ_two]
  exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2)) (by norm_num)
