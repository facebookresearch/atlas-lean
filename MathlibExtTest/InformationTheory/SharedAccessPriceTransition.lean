/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedAccessPriceTransition
import Mathlib.Tactic

open InformationTheory Set

-- At price 1/8 the lottery guarantee is 1/12, strictly better than every fixed rate.
example (t : ℝ) (box : t∈Icc (0:ℝ) 1) : min (t/8) (t*(1-t)^2)<1/12 := by
  have law:=shared_access_price_transition (1/8) (by norm_num)
  let p:Fin 1 → ℝ:=fun _=>t; let w:Fin 1 → ℝ:=fun _=>1
  have ok : (∀ i,p i∈Icc (0:ℝ) 1 ∧ 0≤w i) ∧ ∑ i,w i=1 := ⟨fun _=>⟨box,by norm_num [w]⟩,by simp [w]⟩
  have le:=law.1.2 ⟨1,p,w,ok,rfl⟩; norm_num [p,w] at le
  have eq : (1/8:ℝ)*t=t/8 := by ring
  apply lt_of_le_of_ne (by rw [min_le_iff]; simpa only [eq] using le); intro tie
  have cert:=law.2 (by norm_num) 1 p w ok (by norm_num [p,w,eq,tie])
  have a:=cert.1; have b:=cert.2 0 (by norm_num [w]); norm_num [p,w] at a b
  rcases b with b|b <;> linarith
