/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HiddenStreakQuotaCalibration
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- For a fair source on m labels the winner histogram is uniform for
-- every quota. Its mean-time separation is not a consequence of differences
-- in those terminal probabilities: solve the residual waiting-time equations.
example (p : ℝ) (pp : 0<p) (k : ℕ) :
    let H := fun j => Nat.rec (motive := fun _ => ℝ) (1/p) (fun _ z => (1+z)/p) j
    let T := 1+p*H (k+1)
    let E := fun j => T-(1+p*H j)
    (∀ j,E (j+1)=E j-(1/p)^(j+1)) ∧ E (k+1)=0 ∧
      (∀ j,E j=1+p*E (j+1)+(1-p)*E 0) := by
  intro H T E; have step j : H (j+1)-H j=(1/p)^(j+2) := by
    induction j with
    | zero => dsimp [H]; field_simp; ring
    | succ j ih =>
      change (1+H (j+1))/p-(1+H j)/p=_; rw [←sub_div,show 1+H (j+1)-(1+H j)=H (j+1)-H j by ring,ih,pow_succ _ (j+2)]; ring
  refine ⟨?_,by simp [E,T],?_⟩
  · intro j; dsimp only [E]; rw [show H (j+1)=H j+(1/p)^(j+2) by linarith only [step j]]
    rw [pow_succ _ (j+1)]; field_simp; ring
  · intro j; dsimp only [E]; change T-(1+p*H j)=1+p*(T-(1+p*((1+H j)/p)))+(1-p)*(T-(1+p*(1/p)))
    field_simp; ring
