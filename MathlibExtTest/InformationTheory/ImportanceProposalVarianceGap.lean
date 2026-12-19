/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ImportanceProposalVarianceGap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset InformationTheory

-- Opposite signs matter: the optimized variance is positive, not zero.
-- At a fair target with integrand -1 or 3, optimal variance is three.
example : let f := fun b : Bool => if b then (3:ℝ) else -1
    let V := fun q : Bool → ℝ => ∑ b, q b * ((1/2)*f b/q b-1)^2
    (∀ q : Bool → ℝ, (∀ b, 0 < q b) → (∑ b, q b) = 1 →
      3 ≤ V q ∧ (V q = 3 ↔ q true = 3/4 ∧ q false = 1/4)) := by
  intro f V q hq qn
  let p := fun _ : Bool => (1/2 : ℝ)
  have z : (∑ i, |p i*f i|) = 2 := by norm_num [p,f,Fintype.sum_bool]
  have m : (∑ i, p i*f i) = 1 := by norm_num [p,f,Fintype.sum_bool]
  have h := importance_proposal_variance_gap p f (by rw [z];norm_num)
  have ok : (∀ b, 0 ≤ q b) ∧ (∑ b,q b)=1 ∧ ∀ b, q b=0 → p b*f b=0 :=
    ⟨fun b => (hq b).le,qn,fun b e => False.elim ((hq b).ne' e)⟩
  have low := h.2.1.2 ⟨q,ok,rfl⟩
  have eq := (h.2.2 q ok).2.2
  rw [z,m] at low eq
  norm_num only [show (2:ℝ)^2-1^2=3 by norm_num] at low eq
  refine ⟨low,⟨?_,?_⟩⟩
  · intro v; have hfun := eq.mp v
    constructor <;> rw [hfun] <;> norm_num [p,f]
  · rintro ⟨ht,hf⟩; apply eq.mpr; funext b; cases b <;> norm_num [ht,hf,p,f]
