/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairedPartialLabelPropriety
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example :
    let s := fun i : Bool => if i then (3/4:ℝ) else 1/2
    let a := fun i j : Bool => if i=j then (0:ℝ) else 1-s i
    let score := fun (p q : Bool → ℝ) => (∑ i,p i*(s i*log (q i)+∑ j,a i j*log (q i+q j)))-
      (∑ i,p i)*log (∑ j,q j)
    ¬∀ p q,(∀ i,0<p i) → (∀ i,0<q i) → score p q≤score p p := by
  intro s a score universal
  have z := (paired_partial_label_propriety s a (fun i => by cases i <;> norm_num [s])
    (fun i j => by cases i <;> cases j <;> norm_num [a,s])
    (fun i => by cases i <;> norm_num [a,s])).1.mp universal false true
  norm_num [a,s] at z
