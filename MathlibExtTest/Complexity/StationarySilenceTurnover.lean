/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StationarySilenceTurnover
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Compute the physical stationary flux and the actual mixture of exponentials,
-- without assuming the imbalance parametrization from the inverse statement.
open Real in
example (a b t : ℝ) (pa : 0 < a) (ab : a ≤ b) :
    let p := b/(a+b); let h := p*a+(1-p)*b; let v := 2*p-1
    h=2*a*b/(a+b) ∧ h/(1+v)=a ∧ h/(1-v)=b ∧
      ((1+v)*exp (-(h*t)/(1+v))+(1-v)*exp (-(h*t)/(1-v)))/2=
        p*exp (-a*t)+(1-p)*exp (-b*t) := by
  intro p h v; have pb := pa.trans_le ab; have den := add_pos pa pb
  have r : 1+v=2*b/(a+b) := by dsimp only [v,p]; ring
  have s : 1-v=2*a/(a+b) := by dsimp only [v,p]; field_simp; ring
  have flow : h=2*a*b/(a+b) := by dsimp only [h,p]; field_simp; ring
  have l : h/(1+v)=a := by rw [flow,r]; field_simp
  have m : h/(1-v)=b := by rw [flow,s]; field_simp
  refine ⟨flow,l,m,?_⟩; rw [show -(h*t)/(1+v)= -(h/(1+v))*t by ring,l,
    show -(h*t)/(1-v)= -(h/(1-v))*t by ring,m]; dsimp only [v]; ring
