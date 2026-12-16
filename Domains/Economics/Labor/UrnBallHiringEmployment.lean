/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Hiring and employment probabilities in a large urn-ball market

In Delacroix and Shi's large labor market with directed search, a firm that attracts an expected
number $a \ge 0$ of applicants hires with probability $h(a) = 1 - e^{-a}$, and each applicant is
hired with probability $q(a) = (1 - e^{-a})/a$ for $a > 0$. `urnBallHiringEmployment C S hC hS`
gives these two functions, with $q(0) = 1$, the offer function $f(a) = q(a)(e^a - 1 - a)$, and
the maximal queue length $\bar a > 0$ with $e^{\bar a} - 1 - \bar a = C/S$ for a vacancy cost
$C > 0$ and an application cost $S > 0$.

## Implementation notes

* The maximal queue length is a root of $e^a - 1 - a = C/S$ chosen by the intermediate value
  theorem: the left side is continuous, is $0$ at $a = 0$, and is at least
  $(C/S + 1)^2/2 > C/S$ at $a = C/S + 1$.
* The three functions are given by their formulas at every real argument, with $q(0) = 1$; the
  specification constrains them only on $a \ge 0$.

## References

* [A. Delacroix and S. Shi, *Directed search on the job and the wage ladder*][delacroix2006directed]
  (not read; unverified).
* [A. Delacroix and S. Shi, *Directed search on the job and the wage ladder* (working paper,
  equations (2.3), (3.3), (4.6) and (4.7))][delacroix2003directed].
-/

@[expose] public section

namespace WantedExt.Economics.UrnBallHiringEmploymentWanted

@[nolint docBlame]
structure UrnBallHiringEmploymentData where
  hireProb : ℝ → ℝ
  applicantHireProb : ℝ → ℝ
  offerValue : ℝ → ℝ
  maxQueueLength : ℝ

attribute [nolint docBlame] UrnBallHiringEmploymentData.hireProb
  UrnBallHiringEmploymentData.applicantHireProb UrnBallHiringEmploymentData.offerValue
  UrnBallHiringEmploymentData.maxQueueLength

/-- **Hiring and employment probabilities in a large urn-ball market.**
In a large directed-search labor market, let $a$ be the expected number of applicants per firm.
For $a \ge 0$, the firm's hiring probability is $h(a) = 1 - e^{-a}$. For $a > 0$, an applicant's
hiring probability is $q(a) = (1 - e^{-a})/a$; set $q(0) = 1$ by convention. The auxiliary
function for offers satisfies $f(a) = q(a)(e^a - 1 - a)$ for $a \ge 0$. Values of the three
functions at negative queue lengths are unrestricted. Given a vacancy cost $C > 0$ and an
application cost $S > 0$, the maximal queue length $\bar a$ is positive and satisfies
$e^{\bar a} - 1 - \bar a = C/S$.

Source: A. Delacroix and S. Shi, “Directed Search on the Job and the Wage Ladder,”
_International Economic Review_ 47(2), 651–699 (2006),
https://doi.org/10.1111/j.1468-2354.2006.00392.x. Section 2.2, equations (3)–(5), and
Section 3.3, equation (13), give the large-market hiring and employment probabilities;
Section 4.1, equations (20) and (21), give the offer function and maximal queue length. -/
noncomputable def urnBallHiringEmployment (C S : ℝ) (hC : 0 < C) (hS : 0 < S) :
    { data : UrnBallHiringEmploymentData //
      (∀ a : ℝ, 0 ≤ a → data.hireProb a = 1 - Real.exp (-a)) ∧
      (∀ a : ℝ, 0 < a → data.applicantHireProb a = (1 - Real.exp (-a)) / a) ∧
      (data.applicantHireProb 0 = 1) ∧
      (∀ a : ℝ, 0 ≤ a → data.offerValue a =
        data.applicantHireProb a * (Real.exp a - 1 - a)) ∧
      (0 < data.maxQueueLength ∧
        Real.exp data.maxQueueLength - 1 - data.maxQueueLength = C / S) } :=
  -- The maximal queue length: a root of `e^a - 1 - a = C / S` in `(0, C / S + 1]`, by the
  -- intermediate value theorem.
  have root : ∃ r : ℝ, 0 < r ∧ Real.exp r - 1 - r = C / S := by
    have hc : 0 < C / S := div_pos hC hS
    have hcont : ContinuousOn (fun a : ℝ => Real.exp a - 1 - a) (Set.Icc 0 (C / S + 1)) :=
      ((Real.continuous_exp.sub continuous_const).sub continuous_id).continuousOn
    have hend : C / S ≤ Real.exp (C / S + 1) - 1 - (C / S + 1) := by
      have := Real.quadratic_le_exp_of_nonneg (x := C / S + 1) (by linarith)
      nlinarith [sq_nonneg (C / S)]
    obtain ⟨r, ⟨hr0, -⟩, hr⟩ :=
      intermediate_value_Icc (by linarith) hcont ⟨by simpa using hc.le, hend⟩
    refine ⟨r, lt_of_le_of_ne hr0 ?_, hr⟩
    rintro rfl
    simp at hr
    linarith
  let q : ℝ → ℝ := fun a => if a = 0 then 1 else (1 - Real.exp (-a)) / a
  ⟨{ hireProb := fun a => 1 - Real.exp (-a)
     applicantHireProb := q
     offerValue := fun a => q a * (Real.exp a - 1 - a)
     maxQueueLength := root.choose },
    fun _ _ => rfl, fun _ ha => ite_eq_right ha.ne', ite_eq_left rfl, fun _ _ => rfl,
    root.choose_spec⟩

end WantedExt.Economics.UrnBallHiringEmploymentWanted
