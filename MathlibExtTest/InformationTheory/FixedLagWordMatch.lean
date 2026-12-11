/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedLagWordMatch
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators

namespace InformationTheory

private def bitWeight (b : Bool) : ℚ := if b then 1 / 3 else 2 / 3

private def lagTwo (w : Fin 5 → Bool) : Prop :=
  ∀ j : Fin 3,
    w ⟨2 + j.val, by have := j.isLt; omega⟩ = w ⟨j.val, by have := j.isLt; omega⟩

private def parityClass (i : Fin 5) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

private def classSize (j : Fin 2) : ℕ :=
  (univ.filter (fun i : Fin 5 => parityClass i = j)).card

open scoped Classical in
example :
    (∑ w ∈ univ.filter lagTwo, ∏ i, bitWeight (w i)) = 5 / 27 ∧
      (5 / 27 : ℚ) ≠ (5 / 9)^3 := by
  constructor
  · have h₀ : classSize 0 = 3 := by decide
    have h₁ : classSize 1 = 2 := by decide
    calc
      _ = ∏ j : Fin 2, ∑ b : Bool, bitWeight b ^ classSize j := by
        convert (fixed_lag_word_match 2 3 (by decide) bitWeight).2 using 1 <;> congr 1
        ext w
        simp only [mem_filter, mem_univ, true_and]
        rfl
      _ = _ := by
        rw [Fin.prod_univ_two, h₀, h₁]
        norm_num [Fintype.sum_bool, bitWeight]
  · norm_num

end InformationTheory
