/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OrderedPosteriorLogQuantizer
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (w p : I → ℝ) (pw : ∀ i,0<w i)
    (hp : ∀ i,p i∈Set.Ioo (0:ℝ) 1) :
    let loss := fun x y : ℝ => -x*Real.log y-(1-x)*Real.log (1-y)
    ∃ y∈Set.Ioo (0:ℝ) 1,∀ z∈Set.Ioo (0:ℝ) 1,(∑ i,w i*loss (p i) y)≤∑ i,w i*loss (p i) z := by
  intro loss
  obtain ⟨f,b,opt,_⟩ := (ordered_posterior_log_quantizer 0 w p pw hp).1
  refine ⟨b 0,opt.1 0,?_⟩; intro z hz
  have h := opt.2 (fun _ => 0) (fun _ => z) (fun _ => hz)
  have same (i : I) : f i=0 := Fin.ext (by have v := (f i).isLt; omega)
  change (∑ i,w i*loss (p i) (b (f i)))≤_ at h; simpa only [same] using h
