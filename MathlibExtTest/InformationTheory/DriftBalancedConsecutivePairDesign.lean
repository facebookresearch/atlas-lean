/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DriftBalancedConsecutivePairDesign
import Mathlib.Tactic

open InformationTheory Finset

-- For four observations the optimum with unit charges returns at steps 2 and 4
-- and uses opposite odd-prefix orientations. Its total charge is two.
example (P : ℕ → ℤ) (start : P 0=0) (stop : P 4=0)
    (step : ∀ i<4,P (i+1)-P i=1 ∨ P (i+1)-P i= -1) :
    (∑ j∈range 2,((P (2*j+1):ℝ)^2+(P (2*j+2):ℝ)^2))+
      (∑ j∈range 2,((P (2*j+1):ℝ)+(P (2*j+2):ℝ)))^2=2 ↔
      (∀ j∈range 2,P (2*j+2)=0) ∧ (∑ j∈range 2,P (2*j+1))=0 := by
  have z := ((drift_balanced_consecutive_pair_design 1 (fun _ => 1) (fun _ => 1) 1
    (by simp) (by simp) (by norm_num)).1 P ⟨start,stop,step⟩).2
  simpa only [Nat.reduceMul,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,
    Nat.cast_ofNat] using z
