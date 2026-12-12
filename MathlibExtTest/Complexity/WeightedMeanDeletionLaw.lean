/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WeightedMeanDeletionLaw
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (u v : ℝ) (pu : 0<u) (pv : 0<v) (ne : u≠v) :
    let w := fun b : Bool => if b then u else v
    ¬∀ f : Bool → ℝ, (∑ i,(1/2:ℝ)*(((∑ j,w j*f j)-w i*f i)/((∑ j,w j)-w i)))=
      (∑ i,w i*f i)/(∑ j,w j) := by
  intro w ok
  have c := (weighted_mean_deletion_law w (fun b => by cases b <;> assumption)
    (by decide)).2.2.2.mp (by simpa only [Fintype.card_bool,Nat.cast_ofNat] using ok)
  exact ne (c true false)
