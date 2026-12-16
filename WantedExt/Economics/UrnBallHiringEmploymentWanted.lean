/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace WantedExt.Economics.UrnBallHiringEmploymentWanted

structure UrnBallHiringEmploymentData where
  hireProb : ℝ → ℝ
  applicantHireProb : ℝ → ℝ
  offerValue : ℝ → ℝ
  maxQueueLength : ℝ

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
def_wanted urnBallHiringEmployment (C S : ℝ) (hC : 0 < C) (hS : 0 < S) :
    { data : UrnBallHiringEmploymentData //
      (∀ a : ℝ, 0 ≤ a → data.hireProb a = 1 - Real.exp (-a)) ∧
      (∀ a : ℝ, 0 < a → data.applicantHireProb a = (1 - Real.exp (-a)) / a) ∧
      (data.applicantHireProb 0 = 1) ∧
      (∀ a : ℝ, 0 ≤ a → data.offerValue a =
        data.applicantHireProb a * (Real.exp a - 1 - a)) ∧
      (0 < data.maxQueueLength ∧
        Real.exp data.maxQueueLength - 1 - data.maxQueueLength = C / S) }

end WantedExt.Economics.UrnBallHiringEmploymentWanted
