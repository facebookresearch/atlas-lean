/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CostlyBinaryBoxSearch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun _ : Bool => (1:ℝ)/2
    let b := fun i : Bool => if i then (10:ℝ) else 5
    let c := fun i : Bool => if i then (4:ℝ) else 1/2
    let r := fun i => b i-c i/p i
    let V := fun (U : Finset Bool) (x : ℝ) => ∑ S∈U.powerset,
      (∏ i∈U,if i∈S then p i else 1-p i)*(insert x (S.image r)).max' (insert_nonempty ..)
    V univ 0=(1-p false)*V (univ.erase false) 0+p false*V (univ.erase false) 5-c false := by
  intro p b c r V
  have h := (costly_binary_box_search p b c (fun _ => ⟨by norm_num [p],by norm_num [p]⟩)
    (fun i => by cases i <;> norm_num [c]) (fun i => by cases i <;> norm_num [p,b,c])).2.2.2
    univ 0 le_rfl |>.2 false (mem_univ _) (fun j _ => by cases j <;> norm_num [b,c,p])
    (by norm_num [b,c,p])
  change (1-p false)*V (univ.erase false) 0+p false*V (univ.erase false) (max 0 (b false))-
    c false=V univ 0 at h
  rw [show max 0 (b false)=5 by norm_num [b]] at h; exact h.symm
