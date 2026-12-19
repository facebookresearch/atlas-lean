/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HiddenExcursionHazardSwitch
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Actual survival probabilities from each of the two microscopic states,
-- before any normalization as consecutive retention ratios. Two entry laws
-- order their first three hazards in opposite zigzags for the same kernel.
example :
    let step := fun (x : ℚ × ℚ) => (x.1/10+7*x.2/10,2*x.1/5+x.2/10)
    let v : Fin 4 → ℚ × ℚ := ![(1,1),step (1,1),step (step (1,1)),step (step (step (1,1)))]
    let S := fun (p : ℚ) n => p*(v n).1+(1-p)*(v n).2
    let h := fun p n => 1-S p (n+1)/S p n
    h (1/5) 1<h (1/5) 0 ∧ h (1/5) 1<h (1/5) 2 ∧
      h (1/2) 0<h (1/2) 1 ∧ h (1/2) 2<h (1/2) 1 := by
  norm_num

-- A fixed half-half entry law can hide *any* negative subdominant mode
-- −u, 0<u<1/2. The visit mass halves at each step, while pure-state entry
-- produces a nonzero, sign-alternating survival curvature at every lag.
example (u : ℝ) (hu : u∈Set.Ioo (0:ℝ) (1/2)) :
    let d := (1/2-u)/3
    let K := fun z : ℝ × ℝ => (2*d*z.1+(1/2-d)*z.2,(1/2-2*d)*z.1+d*z.2)
    let v := fun n : ℕ => Nat.rec (motive := fun _ => ℝ × ℝ) (1,1) (fun _ => K) n
    (∀ n : ℕ,((v n).1+(v n).2)/2=(1/2:ℝ)^n) ∧
      (2*d*d-(1/2-d)*(1/2-2*d)= -u/2 ∧ 2*d+(1/2-d)>1/2-2*d+d) := by
  intro d K v; refine ⟨?_,by dsimp [d]; constructor <;> linarith only [hu.2]⟩
  intro n; induction n with
  | zero => norm_num [v]
  | succ n ih =>
    change ((K (v n)).1+(K (v n)).2)/2=_
    dsimp only [K]; rw [pow_succ]; linear_combination ih/2
