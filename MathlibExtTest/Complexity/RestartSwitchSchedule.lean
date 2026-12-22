/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RestartSwitchSchedule
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let s := fun i : ℕ => if i=0 then (1/2:ℝ) else if i=1 then 3/8 else 69/224
    let R := fun i (z : ℝ) => (1+(∑ j∈range i,s j)+z*s i)/(1-s i)
    (∀ j≤2,R 1 (3/2)≤R j (3/2)) ∧ R 0 1=R 1 1 ∧ R 1 2=R 2 2 := by
  intro s R
  let b := fun i : ℕ => (i:ℝ)+1
  have inc : StrictMono b := by
    intro i j h; have v : (i:ℝ)<(j:ℝ) := by exact_mod_cast h
    dsimp only [b]; linarith only [v]
  have h := restart_switch_schedule 2 (1/2) (by constructor <;> norm_num) b (by norm_num [b]) inc
  let F : ℕ → ℝ × ℝ := Nat.rec (motive := fun _ => ℝ × ℝ) ((1:ℝ),1/2) (fun i v =>
    (v.1+v.2,v.2-v.2*(1-v.2)/(v.1+b i)))
  have step i : F (i+1)=((F i).1+(F i).2,(F i).2-(F i).2*(1-(F i).2)/((F i).1+b i)) := rfl
  have v0 : F 0=(1,1/2) := rfl
  have v1 : F 1=(3/2,3/8) := by
    have z := step 0; rw [v0] at z; norm_num [b] at z; exact z
  have v2 : F 2=(15/8,69/224) := by
    have z := step 1; rw [v1] at z; norm_num [b] at z; exact z
  have fit := (h.2.2.1 s).mpr (by
    intro i hi; change s i=(F i).2; interval_cases i <;> simp [s,v0,v1,v2])
  refine ⟨?_,?_,?_⟩
  · intro i hi; interval_cases i <;> norm_num [R,s,sum_range_succ]
  · have z := fit.2.2 0 (by decide); change R 0 (b 0)=R 1 (b 0) at z
    have e : b 0=1 := by norm_num [b]
    simpa only [e] using z
  · have z := fit.2.2 1 (by decide); change R 1 (b 1)=R 2 (b 1) at z
    have e : b 1=2 := by norm_num [b]
    simpa only [e] using z
