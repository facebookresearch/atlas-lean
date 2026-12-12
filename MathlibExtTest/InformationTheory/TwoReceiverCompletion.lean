/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoReceiverCompletion
import Mathlib.Tactic

open InformationTheory

-- Independent erasures with margins 1/2 and 1/3: 23/10 mean slots. Keeping
-- the margins but nesting the erasures reduces this to two slots.
example :
    let S := fun c : ℝ => Nat.rec (motive := fun _ => ℝ × ℝ × ℝ) (1,0,0)
      (fun _ z => (c*z.1,(1/2-c)*z.1+(1/2)*z.2.1,(1/3-c)*z.1+(1/3)*z.2.2))
    let T := fun c => ∑' n : ℕ,((S c n).1+(S c n).2.1+(S c n).2.2)
    T (1/6)=23/10 ∧ T (1/3)=2 := by
  intro S T
  have h := (two_receiver_completion (1/2) (1/3) ⟨by norm_num,by norm_num⟩
    ⟨by norm_num,by norm_num⟩).2.1
  have a := (h (1/6) (by norm_num)).2; have b := (h (1/3) (by norm_num)).2
  change T _=_ at a b; exact ⟨by rw [a]; norm_num,by rw [b]; norm_num⟩
