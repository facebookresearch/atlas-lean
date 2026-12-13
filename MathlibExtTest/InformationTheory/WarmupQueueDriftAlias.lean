/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WarmupQueueDriftAlias
import Mathlib.Tactic

open InformationTheory Set

-- The overloaded ratio two at holding 1/8 has a ratio-half twin; tick two reveals it.
example : let Q:=fun x : ℝ => fun n : ℕ => (fun z : ℝ=>x*z/(1+x*z))^[n] 1
    ∃ G>0,∃ B : ℝ,(∀ n : ℕ,Q 2 n=B+G*Q (1/2) n) ∧
      Q 2 1*(1-(1/8:ℝ)^2)≠B+G*(Q (1/2) 1*(1-(1/2:ℝ)^2)) := by
  intro Q; have h:=warmup_queue_drift_alias 2 (1/8) 1 0 (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by norm_num)
  obtain ⟨x,y,G,B,fit⟩:=h.1.mpr (by norm_num)
  obtain ⟨xx,yy,st,tm⟩:=h.2 _ _ _ _ fit; norm_num at xx yy; subst x; subst y
  refine ⟨G,fit.2.2.2.1,B,?_,?_⟩
  · intro n; simpa using st n
  · intro eq; apply (by decide : (2:ℕ)≠1); apply (tm 2).mp; simpa [Q] using eq
