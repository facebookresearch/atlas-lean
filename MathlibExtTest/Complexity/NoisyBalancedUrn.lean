/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoisyBalancedUrn
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (m t : ℝ) (hm : 3<m) (p : -(1/12:ℝ)= -(t^2)/(m-1))
    (q : (1/16:ℝ)=3*t^4/((m-1)*(m-3))) : m=4 ∧ (t=1/2 ∨ t= -(1/2)) := by
  let x : Fin 4 → ℝ := ![-1,1,-1,1]
  have h := noisy_balanced_urn x (by intro i; fin_cases i <;> norm_num [x])
    (by norm_num [x,Fin.sum_univ_succ]) (by decide) (1/2) (by norm_num)
  have ref := (h.2.2.2 4 (1/2) (by norm_num)).mpr ⟨by norm_num,Or.inl rfl⟩
  have fit := (h.2.2.2 m t hm).mp ⟨ref.1.trans (by norm_num; exact p),
    ref.2.trans (by norm_num; exact q)⟩
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using fit
