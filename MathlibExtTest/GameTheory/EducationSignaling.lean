/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EducationSignaling

/-!
**Thresholds and an unused signal.** With productivities $2$ and $5$, both endpoints of
$[6,15]$ support separation. At the lower endpoint, a prior giving the high type probability
$1/4$ supports pooling at a constant wage. Assigning certainty to the high type after the
unused signal instead gives that type a profitable deviation at the resulting competitive wage.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §8.2, p. 241, for the education inequalities; the numerical and off-path
checks under the conditional-mean wage rule are proved here. -/

namespace MathlibExtTest.GameTheory.EducationSignaling

open MathlibExt.GameTheory.EducationSignaling Convexity Finset

private noncomputable def prior : StdSimplex ℝ Bool :=
  StdSimplex.duple true false (s := 1/4) (t := 3/4) (by norm_num) (by norm_num) (by norm_num)

private theorem full (t : Bool) : 0 < prior.weights t := by cases t <;> norm_num [prior]

private theorem mean : meanWage 2 5 prior = 11/4 := by norm_num [meanWage, prior, productivity]

private theorem interval (e : ℝ) :
    IsCompetitiveAssessment prior 2 5 e id StdSimplex.single (productivity 2 5) ↔ 6 ≤ e ∧ e ≤ 15 := by
  rw [separating_iff prior full (by norm_num) (by norm_num)]
  norm_num

example : IsCompetitiveAssessment prior 2 5 6 id StdSimplex.single (productivity 2 5) ∧
    IsCompetitiveAssessment prior 2 5 15 id StdSimplex.single (productivity 2 5) :=
  ⟨(interval 6).mpr (by norm_num), (interval 15).mpr (by norm_num)⟩

example : ¬ IsCompetitiveAssessment prior 2 5 5 id StdSimplex.single (productivity 2 5) ∧
    ¬ IsCompetitiveAssessment prior 2 5 16 id StdSimplex.single (productivity 2 5) := by
  rw [interval, interval]; norm_num

example : IsCompetitiveAssessment prior 2 5 6 (fun _ => false) (fun _ => prior) (fun _ => 11/4) := by
  rw [pooling_iff prior (by norm_num) (by norm_num) (by norm_num)]
  norm_num [mean]

-- Bayes permits this off-path belief, and the schedule pays its posterior mean. What fails
-- is the high type's incentive to stay at zero education.
private noncomputable def optimistic (m : Bool) : StdSimplex ℝ Bool :=
  if m then StdSimplex.single true else prior

example : ¬ IsCompetitiveAssessment prior 2 5 6 (fun _ => false) optimistic
    (fun m => meanWage 2 5 (optimistic m)) := by
  rw [pooling_iff prior (by norm_num) (by norm_num) (by norm_num)]
  norm_num [optimistic, mean, meanWage, prior, productivity]

-- At the pooled signal the competitive wage leaves zero expected profit. If instead the
-- employer could unilaterally cut the wage with the worker fixed, it would gain.
example : (game prior 2 5 6).receiverValue prior.weights false (11/4) = 0 ∧
    (game prior 2 5 6).receiverValue prior.weights false 0 = 11/4 := by
  norm_num [MathlibExt.GameTheory.SignalingGame.receiverValue, game, prior, productivity]

end MathlibExtTest.GameTheory.EducationSignaling
