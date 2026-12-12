/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomBinQuadraticRisk
import Mathlib.Tactic

open InformationTheory

-- With three equally likely symbols both the risk and the signed third moment are
-- positive. Keeping the signed third moment distinguishes the two error tails.
example : let p : List ℝ := [1/3,1/3,1/3]
    let E := fun (F : ℝ → ℝ) => p.foldr (fun a f x => (f (x+a)+f (x-a))/2) F 0
    let Y := fun d : ℝ => 2*(((p.sum+d)/2)^2+((p.sum-d)/2)^2)-1
    E (fun d => (Y d-1/3)^2)=4/27 ∧ E (fun d => (Y d-1/3)^3)=16/243 := by
  intro p E Y
  have h := random_bin_quadratic_risk p (by norm_num [p])
  have s : (p.map fun x => x^2).sum = 1/3 := by norm_num [p]
  have s₄ : (p.map fun x => x^4).sum = 1/27 := by norm_num [p]
  have s₆ : (p.map fun x => x^6).sum = 1/243 := by norm_num [p]
  have risk := h.2.1; have skew := h.2.2.2
  rw [s,s₄] at risk; rw [s,s₄,s₆] at skew
  exact ⟨by convert risk using 1; norm_num,by convert skew using 1; norm_num⟩
