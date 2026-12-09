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

/-- **Hiring and employment probabilities in a large urn-ball market.** In a large
directed-search labor market, a firm with queue length `a ≥ 0` (expected applicants) hires
with probability `h(a) = 1 - exp(-a)`, the probability that at least one Poisson-`a`
applicant arrives; each applicant is hired with probability `q(a) = (1 - exp(-a)) / a`
for `a > 0` and `q(0) = 1` (the limit of `q` at `0`, this page's convention), the expected
hires `h(a)` per expected applicant; write `f(a) = q(a) * (exp(a) - 1 - a)` for `a ≥ 0`
for a firm's offer analysis. Given vacancy cost `C > 0` and application cost `S > 0`, the
maximal queue length `ā > 0` solves `exp(ā) - 1 - ā = C / S`. The functions are constrained
only on `a ≥ 0` (`a > 0` for the ratio formula); values at negative queue lengths are
unrestricted.

Source: A. Delacroix and S. Shi, "Directed search on the job and the wage ladder",
_International Economic Review_ 47(2):651–699, 2006,
`https://doi.org/10.1111/j.1468-2354.2006.00392.x` (version read: the typeset journal article):
Section 2.2, equations (3)–(5), and Section 3.3, equation (13), for `h` and `q`; Section 4.1,
equations (20) and (21), for `f` and `ā`. The source derives `h` as the limit of a finite
market with `L → ∞` workers; this page states the limiting functions. -/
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
