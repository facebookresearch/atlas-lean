/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedWeightFlipIdentification
import Mathlib.Tactic

open Finset InformationTheory

-- At mask weight two in four coordinates, a singleton and a triple have the same
-- mean and variance. A two-one input, by contrast, has a different variance.
example {Ω : Type*} [Fintype Ω] (mask : Ω → Finset (Fin 4)) (p : Ω → ℝ)
    (mass : ∑ w,p w=1) (sz : ∀ w,(mask w).card=2)
    (h : ∀ i : Fin 4,(∑ w,p w*(if i∈mask w then 1 else 0))=1/2)
    (pair : ∀ i j : Fin 4,i≠j → (∑ w,p w*(if i∈mask w ∧ j∈mask w then 1 else 0))=1/6) :
    let B := fun (A : Finset (Fin 4)) (w : Ω) => ((A \ mask w).card:ℝ)+((mask w \ A).card:ℝ)
    (∑ w,p w*(B {0} w-2)^2)=1 ∧ (∑ w,p w*(B {0,1} w-2)^2)=4/3 ∧
      (∑ w,p w*(B {0,1,2} w-2)^2)=1 := by
  intro B
  have cert (A : Finset (Fin 4)) := (fixed_weight_flip_identification A mask 2 p mass sz
    (by decide) (by intro i; convert h i using 1; norm_num)
    (by intro i j ne; convert pair i j ne using 1; norm_num)).2.1
  refine ⟨?_,?_,?_⟩
  · convert cert {0} using 1 <;> norm_num [B]
  · convert cert {0,1} using 1 <;> norm_num [B]
  · convert cert {0,1,2} using 1 <;> norm_num [B]
