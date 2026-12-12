/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoResolutionRaceOdds
import Mathlib.Tactic

open InformationTheory

-- Strict-win odds of 2 at the first resolution and 8/3 at the second
-- force the two rate increments to be 2 and 1, not just to have ratio 2.
example (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    let win := fun u v : ℝ => let a := 1/(1+u); let b := 1/(1+v)
      ∑' j : ℕ,(1-a)*b*(a*b)^j
    let O := fun u v => win u v/win v u
    O x y=2 → O (x*(2+x)) (y*(2+y))=8/3 → x=2 ∧ y=1 := by
  intro win O h k
  have cert := two_resolution_race_odds x y hx hy
  have ne : x≠y := by intro eq; have one : O x y=1 := cert.2.2.1.mpr eq; linarith
  have inv := cert.2.2.2.2 ne
  let U := O x y; let K := O (x*(2+x)) (y*(2+y))/U
  have a : 2*(K-1)/(U-K)=y := inv.1
  have b : U*(2*(K-1)/(U-K))=x := inv.2.1
  norm_num [K,U,h,k] at a b; exact ⟨b.symm,a.symm⟩
