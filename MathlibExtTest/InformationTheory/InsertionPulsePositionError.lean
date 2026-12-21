/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.InsertionPulsePositionError
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- With three positions and insertion probability one half, some ambiguity remains
-- even for an optimal decoder: exact mean success is 7/12, not 1/2 or 1.
example : let W := fun (a : Fin 3) (y : Fin 3 → Bool) => ∏ i,
      if i = a then (if y i then (1 : ℝ) else 0) else (1/2)
    let win := fun g : (Fin 3 → Bool) → Fin 3 =>
      (∑ a, ∑ y, if g y = a then W a y else 0) / 3
    IsGreatest (Set.range win) (7/12) := by
  intro W win
  have h := (insertion_pulse_position_error 3 (by decide) (1/2) ⟨by norm_num,by norm_num⟩).2.1
  simpa only [win,W,show (1:ℝ)-1/2=1/2 by norm_num,ite_self,Nat.cast_ofNat,
    show ((1:ℝ)-(1/2)^3)/(3*(1/2))=7/12 by norm_num] using h
