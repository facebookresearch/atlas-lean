/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MergedRepeatFilterDominantTwin
import Mathlib.Tactic

open InformationTheory Set

-- With two equally frequent untouched labels, the whole scaled source is identified.
example (A B g h : ℝ) (y : Fin 2 → ℝ) (pos : 0<A ∧ 0<B ∧ ∀ i,0<y i)
    (cap : A+B+∑ i,y i<1) :
    let f := fun z : ℝ => z*(1-z)
    (f A=g*f (1/10) ∧ f B=g*f (1/5) ∧ (∀ i,f (y i)=g*f (1/5)) ∧
      f (A+B)=h*f (1/10+1/5) ∧ (∀ i,f (y i)=h*f (1/5))) → A=1/10 ∧ B=1/5 ∧ ∀ i,y i=1/5 := by
  intro f reads
  have z := (merged_repeat_filter_dominant_twin (1/10) (1/5) A B (fun _ : Fin 2 => 1/5) y g h
    ⟨by norm_num,by norm_num,pos.1,pos.2.1⟩ (fun _ => by norm_num) pos.2.2
    ⟨by norm_num [Fin.sum_univ_succ],cap⟩).mp reads
  obtain ⟨za,zb,_,_,same|⟨i,large,_⟩⟩ := z
  · exact ⟨za,zb,fun j => congrFun same j⟩
  · norm_num [Fin.sum_univ_succ] at large
