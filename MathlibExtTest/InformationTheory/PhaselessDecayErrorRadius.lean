/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PhaselessDecayErrorRadius
import Mathlib.Tactic

open InformationTheory

-- These two distinct physical scales match on three probes; they must disagree at four.
example : let f := fun t : ℝ => -(29/20)+6/(t+1)
    let h := fun t : ℝ => -(49/20)+12/(t+2)
    (∀ t∈({1,2,3}:Finset ℝ),|f t|=|h t|) ∧ |f 4|≠|h 4| := by
  intro f h; have triple : ∀ t∈({1,2,3}:Finset ℝ),|f t|=|h t| := by
    intro t ht; simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> norm_num [f,h]
  refine ⟨triple,?_⟩; intro four
  have bad := phaseless_decay_error_radius.1 (-(29/20)) 6 1 (-(49/20)) 12 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 2 3 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      intro t ht; change |f t|=|h t|; by_cases e : t=4
      · simpa only [e] using four
      · apply triple; simpa only [Finset.mem_insert,Finset.mem_singleton,e,or_false] using ht)
  norm_num at bad
