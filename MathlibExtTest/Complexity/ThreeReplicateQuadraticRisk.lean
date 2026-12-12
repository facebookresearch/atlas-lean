/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeReplicateQuadraticRisk
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let v : Fin 3 → ℝ := ![1,2,3]
    let Q := fun x : Fin 3 → ℝ => ∑ i,((∏ j,v j)/v i)*(x i)^2
    let L := fun x : Fin 3 → ℝ => ∑ i,v i*(1-x i)^2
    ¬∃ x : Fin 3 → ℝ,(∑ i,x i)=1 ∧ ∀ (m : ℝ) y,(∑ i,y i)=1 → Q x+m^2*L x≤Q y+m^2*L y := by
  intro v Q L
  have z := (three_replicate_quadratic_risk v (fun i => by fin_cases i <;> norm_num [v])).2.2.2.1
  exact fun e => (by norm_num [v] : ¬(v 0=v 1 ∧ v 1=v 2)) (z.mp e)

-- Direct variance check for three independent symmetric noises, before optimizing weights.
example (m a b c x y z : ℝ) (total : x+y+z=1) :
    let noise := fun (s : Bool) (h : ℝ) => if s then h else -h
    let est := fun (s t u : Bool) =>
      x*(m+noise t b)*(m+noise u c)+y*(m+noise s a)*(m+noise u c)+z*(m+noise s a)*(m+noise t b)
    (∑ s : Bool,∑ t : Bool,∑ u : Bool,(est s t u-m^2)^2)/8=
      b^2*c^2*x^2+a^2*c^2*y^2+a^2*b^2*z^2+
        m^2*(a^2*(1-x)^2+b^2*(1-y)^2+c^2*(1-z)^2) := by
  intro noise est; have e : z=1-x-y := by linarith only [total]
  subst z
  simp only [est,noise,Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true]; ring
