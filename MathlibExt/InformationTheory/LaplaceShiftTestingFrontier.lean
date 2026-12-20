/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Real

/-- **The two linear pieces and reciprocal middle of the Laplace-shift testing curve.**
Let $f(x)=e^{-|x|}/2$ be the unit-scale Laplace density and $d>0$. The log ratio
$\log(f(x-d)/f(x))$ is the line $2x-d$ clipped to $[-d,d]$. Put $S(x)=e^{-x}/2$ for $x\ge0$
and $S(x)=1-e^{x}/2$ for $x<0$. For every $u$ in $(0,1)$, the threshold $t=-\log(2u)$ if
$u\le1/2$, and $t=\log(2(1-u))$ otherwise, gives $S(t)=u$. Then $S(t-d)$ is $e^d u$ up to
$u=e^{-d}/2$, then $1-e^{-d}/(4u)$ up to $u=1/2$, and thereafter $1-(1-u)e^{-d}$. In
contrast to strictly increasing likelihood ratios, both tails here are regions of tied
evidence. The logarithms and exponents use natural units.

Read probabilistically, $S$ is the upper tail of the Laplace law centered at zero, so $S(t)$ is
the false alarm probability of the test that rejects above $t$, and $S(t-d)$ its power against
the law centered at $d$; the theorem proves the formulas for $S$, not this link to the law.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.2, pp. 280–282, analyzes likelihood-ratio tests. The closed-form
threshold, clipped score and power curve for a Laplace location pair are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem laplace_shift_testing_frontier (d : ℝ) (hd : 0 < d) :
    let f := fun x : ℝ => exp (-|x|)/2
    let S := fun x : ℝ => if 0 ≤ x then exp (-x)/2 else 1-exp x/2
    (∀ x, log (f (x-d)/f x) = max (-d) (min d (2*x-d))) ∧ ∀ u ∈ Set.Ioo (0:ℝ) 1,
      let t := if u ≤ 1/2 then -log (2*u) else log (2*(1-u))
      S t = u ∧ S (t-d) = if u ≤ exp (-d)/2 then exp d*u else
        if u ≤ 1/2 then 1-exp (-d)/(4*u) else 1-(1-u)*exp (-d) := by
  intro f S
  constructor
  · intro x; have ratio : f (x-d)/f x = exp (|x|-|x-d|) := by
                 dsimp only [f]; rw [exp_sub,exp_neg,exp_neg]; field_simp
    rw [ratio,log_exp]; rcases le_total x 0 with hx|hx
    · rw [abs_of_nonpos hx,abs_of_nonpos (by linarith : x-d ≤ 0),min_eq_right (by linarith),
        max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg hx]; rcases le_total x d with h|h
      · rw [abs_of_nonpos (by linarith : x-d ≤ 0),min_eq_right (by linarith),
          max_eq_right (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith : 0 ≤ x-d),min_eq_left (by linarith),
          max_eq_right (by linarith)]; ring
  · intro u hu t
    have pe : 0 < 2*u := by linarith [hu.1]
    have qe : 0 < 2*(1-u) := by linarith [hu.2]
    have ed : exp (-d) ≤ 1 := by rw [exp_le_one_iff]; linarith
    by_cases half : u ≤ 1/2
    · have tdef : t = -log (2*u) := ite_eq_left half
      have non : 0 ≤ t := by rw [tdef]; exact neg_nonneg.mpr (log_nonpos pe.le (by linarith))
      have surv : S t = u := by dsimp only [S]; rw [ite_eq_left non,tdef,neg_neg,exp_log pe]; ring
      refine ⟨surv,?_⟩; by_cases lo : u ≤ exp (-d)/2
      · have td : 0 ≤ t-d := by
          have h := (log_le_iff_le_exp pe).mpr (show 2*u ≤ exp (-d) by linarith)
          rw [tdef]; linarith
        simp only [S,ite_eq_left td,ite_eq_left lo]
        rw [show -(t-d)=d+(-t) by ring,exp_add,tdef,neg_neg,exp_log pe]; ring
      · have td : t-d < 0 := by
          have h := (lt_log_iff_exp_lt pe).mpr (show exp (-d)<2*u by linarith)
          rw [tdef]; linarith
        simp only [S,ite_eq_right (not_le.mpr td),ite_eq_right lo,ite_eq_left half]
        rw [exp_sub,tdef,exp_neg,exp_log pe,exp_neg]; ring
    · have tdef : t = log (2*(1-u)) := ite_eq_right half
      have neg : t < 0 := by rw [tdef]; exact log_neg qe (by linarith)
      have td : t-d < 0 := by linarith
      have lo : ¬ u ≤ exp (-d)/2 := by linarith
      constructor
      · dsimp only [S]; rw [ite_eq_right (not_le.mpr neg),tdef,exp_log qe]; ring
      · dsimp only [S]; rw [ite_eq_right (not_le.mpr td),ite_eq_right lo,ite_eq_right half,
          tdef,exp_sub,exp_log qe,exp_neg]; ring

end InformationTheory
