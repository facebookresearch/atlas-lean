/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CommonPaddingQuantiles
import Mathlib.Tactic

open Finset InformationTheory

-- At deadline four, no common padded schedule for these sorted triples can
-- finish more than one pair in time, regardless of the matching.
example (e : Equiv.Perm (Fin 3)) (z : Fin 3 → ℕ)
    (h : ∀ i, (![0,5,6] : Fin 3 → ℕ) i ≤ z i ∧ (![2,3,10] : Fin 3 → ℕ) (e i) ≤ z i) :
    2 ≤ (univ.filter (fun i => 4 < z i)).card := by
  let x : Fin 3 → ℕ := ![0,5,6]
  let y : Fin 3 → ℕ := ![2,3,10]
  have hx : Monotone x := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have hy : Monotone y := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have bound := (common_padding_quantiles x y hx hy 4).2.1 e z h
  exact le_trans (by decide : 2 ≤ max (univ.filter (fun i => 4 < x i)).card
    (univ.filter (fun i => 4 < y i)).card) bound
