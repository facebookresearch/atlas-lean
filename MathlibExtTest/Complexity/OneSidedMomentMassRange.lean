/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneSidedMomentMassRange
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let fit := fun {n m : ℕ} (w x : Fin n → ℝ) (v y : Fin m → ℝ) =>
      (∀ i,0≤w i ∧ 0<x i) ∧ (∀ j,0≤v j ∧ 0<y j) ∧
      (∑ i,w i)=p ∧ (∑ j,v j)=1-p ∧ (∑ i,w i*x i)=2 ∧ (∑ j,v j*y j)=1 ∧
        (∑ i,w i*(x i)^2)+(∑ j,v j*(y j)^2)=10
    (∃ (w x : Fin 2 → ℝ) (v y : Fin 1 → ℝ),fit w x v y) ↔ p∈Set.Icc (1/2:ℝ) (4/5) := by
  intro fit; have h := one_sided_moment_mass_range 2 1 10 p (by norm_num) (by norm_num) hp
  constructor
  · rintro ⟨w,x,v,y,z⟩; have s := h.1.mp ⟨2,1,w,x,v,y,z⟩
    have f : (p-1/2)*(p-4/5)≤0 := by nlinarith only [s]
    rcases (mul_nonpos_iff.mp f) with e|e <;> constructor <;> linarith [e.1,e.2]
  · intro r; apply h.2; nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr r.1) (sub_nonpos.mpr r.2)]
