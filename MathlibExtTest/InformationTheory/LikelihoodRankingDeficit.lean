/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LikelihoodRankingDeficit
import Mathlib.Tactic

open Finset InformationTheory

-- With opposite 3:1 class odds on two symbols, an uninformative constant score
-- strictly underperforms likelihood-ratio ranking, even with fair tie breaking.
example : let p := fun i : Bool => if i then (3 / 4 : ℝ) else 1 / 4
    let q := fun i : Bool => if i then (1 / 4 : ℝ) else 3 / 4
    let s := fun i => p i / q i
    let win := fun (x y : ℝ) => if y < x then (1 : ℝ) else if x = y then 1 / 2 else 0
    let A := fun (r : Bool → ℝ) => ∑ i, ∑ j, p i * q j * win (r i) (r j)
    A (fun _ => 0) < A s := by
  intro p q s win A
  have h := likelihood_ranking_deficit p q (by intro i; cases i <;> norm_num [q])
    (by norm_num [p]) (by norm_num [q])
  have cmp := h.2 (fun _ => 0)
  apply lt_of_le_of_ne cmp.2.1
  intro tie
  have bad := cmp.2.2.mp tie true false (by norm_num [p,q])
  exact (lt_irrefl _ bad)
