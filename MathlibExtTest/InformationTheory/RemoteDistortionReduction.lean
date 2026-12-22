/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RemoteDistortionReduction
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

open InformationTheory

-- Decode each bit as the other observation, under the weights 1/4, 1/4, 0, 1/2 on the
-- observation words 00, 01, 10, 11: the swap costs 3/4 in total, whereas the identity decoder
-- costs 1/2 (next example). The word 10 has zero weight.
example :
    let K := fun (y x : Bool) => if x = y then (3 : ℝ) / 4 else 1 / 4
    let v := fun (y : Fin 2 → Bool) =>
      if y 0 = false then (1 : ℝ) / 4 else if y 1 = false then 0 else 1 / 2
    let d := fun (x z : Bool) => if x = z then (0 : ℝ) else 1
    (∑ y : Fin 2 → Bool, ∑ x : Fin 2 → Bool,
      v y * (∏ i, K (y i) (x i)) * ∑ i, d (x i) (y (1 - i))) = 3 / 4 := by
  intro K v d
  refine (remote_distortion_reduction (I := Fin 2) K v (by intro y; cases y <;> norm_num [K]) d
    id (fun y i => y (1 - i))).trans ?_
  rw [← (Fintype.sum_equiv (piFinTwoEquiv fun _ => Bool).symm _ _ (fun _ => rfl))]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, K, v, d]
  norm_num

-- The identity decoder under the same weights costs 1/2.
example :
    let K := fun (y x : Bool) => if x = y then (3 : ℝ) / 4 else 1 / 4
    let v := fun (y : Fin 2 → Bool) =>
      if y 0 = false then (1 : ℝ) / 4 else if y 1 = false then 0 else 1 / 2
    let d := fun (x z : Bool) => if x = z then (0 : ℝ) else 1
    (∑ y : Fin 2 → Bool, ∑ x : Fin 2 → Bool,
      v y * (∏ i, K (y i) (x i)) * ∑ i, d (x i) (y i)) = 1 / 2 := by
  intro K v d
  refine (remote_distortion_reduction (I := Fin 2) K v (by intro y; cases y <;> norm_num [K]) d
    id id).trans ?_
  rw [← (Fintype.sum_equiv (piFinTwoEquiv fun _ => Bool).symm _ _ (fun _ => rfl))]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, K, v, d]
  norm_num
