/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import MathlibExt.Complexity.PseudoJuntaResamplingCharge
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (dom : Fin 2 → Finset (Fin 3)) (t : Fin 2 → (Fin 3 → Bool) → Bool)
    (locality : ∀ j x y, (∀ i ∈ dom j, x i = y i) → t j x=t j y)
    (g : (Fin 3 → Option Bool) → Bool) :
    let v := fun x => (univ.filter fun j => t j x).biUnion dom
    let f := fun x => g (fun i => if i ∈ v x then some (x i) else none)
    (∑ i, ∑ x, ∑ a, (1/16:ℝ)*(if f x≠f (Function.update x i a) then 1 else 0)) ≤
      2 * ∑ x, (1/8:ℝ)*(v x).card := by
  have h := (pseudo_junta_resampling_charge dom t locality g (fun _ _ => (1/2:ℝ))
    (by norm_num) (by intro i; rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool]
                      norm_num)).1
  have eq : (∏ _ : Fin 3, (1/2:ℝ))=1/8 := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]; norm_num
  simpa only [eq,show (1/8:ℝ)*(1/2)=1/16 by norm_num] using h
