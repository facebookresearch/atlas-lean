/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CyclicJitterRemovalFrontier
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Directly undo the forward and backward recurrences on a four-cell circle.
-- A change in the backward rate switches the binding length cell, so a
-- single local bound cannot describe the whole frontier even in this example.
example :
    let w : Fin 4 → ℚ := ![1/5,1/5,1/5,2/5]
    let residual := fun a b (i : Fin 4) => (1+a*b)*w i-a*w (i-1)-b*w (i+1)
    (∀ i,0≤residual (9/19) (1/10) i ∧ (residual (9/19) (1/10) i=0 ↔ i=0)) ∧
      (∀ i,0≤residual (1/3) (2/5) i ∧ (residual (1/3) (2/5) i=0 ↔ i=2)) ∧
      (∀ a>9/19,residual a (1/10) 0<0) ∧ (∀ a>1/3,residual a (2/5) 2<0) := by
  intro w residual; refine ⟨?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [residual,w]
  · intro i; fin_cases i <;> norm_num [residual,w]
  · intro a h; norm_num [residual,w]; linarith only [h]
  · intro a h; norm_num [residual,w]; linarith only [h]

-- Check the recovered latent profile against the two forward smoothing laws.
example {I : Type*} (e : Equiv.Perm I) (a b : ℝ) (p f w : I → ℝ)
    (one : ∀ i,f i=(1-a)*p i+a*f (e.symm i))
    (two : ∀ i,w i=(1-b)*f i+b*w (e i)) (i : I) :
    (1+a*b)*w i-a*w (e.symm i)-b*w (e i)=(1-a)*(1-b)*p i := by
  have back := two (e.symm i); rw [e.apply_symm_apply] at back
  linear_combination two i-a*back+(1-b)*one i
