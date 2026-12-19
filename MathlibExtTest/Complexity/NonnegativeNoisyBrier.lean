/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NonnegativeNoisyBrier
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun b : Bool => if b then (1/3:ℝ) else 2/3
    let q := fun b : Bool => if b then (2/3:ℝ) else 1/3
    let fits := fun n (u v : ℝ) => ∃ f : (Fin n → Bool) → ℝ,(∀ x,0≤f x) ∧
      (∑ x,(∏ j,p (x j))*f x)=u ∧ (∑ x,(∏ j,q (x j))*f x)=v
    (∀ z∈Set.Icc (1/3:ℝ) (1-1/3),fits 2 (z^2) ((1-z)^2)) ∧ ¬fits 1 ((1/3)^2) ((1-1/3)^2) := by
  intro p q fits
  have cert n (pn : 0<n) := nonnegative_noisy_brier p q (by intro i; cases i <;> norm_num [p])
    (by intro i; cases i <;> norm_num [q]) false true n pn (by intro i; cases i <;> norm_num [p,q])
    (by intro i; cases i <;> norm_num [p,q]) (by norm_num [p,q]) (1/3) (by norm_num) (by norm_num)
  refine ⟨(cert 2 (by decide)).2.mpr (by norm_num [p,q]),?_⟩
  intro e; have b := (cert 1 (by decide)).1 _ (by norm_num) _ (by norm_num) |>.mp e
  norm_num [p,q] at b
