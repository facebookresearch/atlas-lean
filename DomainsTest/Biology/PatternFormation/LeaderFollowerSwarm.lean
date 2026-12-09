/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.LeaderFollowerSwarm
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the leader–follower swarm model

The examples in `DomainsTest.Biology.PatternFormation.LeaderFollowerSwarm` use
`WantedExt.Biology.LeaderFollowerSwarmWanted.leaderFollower_model_conservation`
to propagate positive, distinct masses from an interior time to both endpoints and
another interior time, prove strict growth of a turning response with positive
`lambda2`, and normalize equal-weight alignment in both directions with positive `ql`.

Source: S. Bernardi, R. Eftimie, K. J. Painter, "Leadership through influence: what mechanisms
allow leaders to steer a swarm?", Bulletin of Mathematical Biology (2021), Sect. 2
(turning response), Sect. 2.1 (equal conspicuousness weights), Sect. 2.4 (conservation),
Eqs. (1)–(6), (9)–(10) and Table 1. https://doi.org/10.1007/s11538-021-00901-8
-/

namespace DomainsTest.Biology.PatternFormation.LeaderFollowerSwarm

open WantedExt.Biology.LeaderFollowerSwarmWanted

example (p : Parameters) (d : Densities) (hp : Admissible p)
    (hsolution : IsSolution p d 2 3)
    (hu : followerMass d 2 1 = 5) (hv : leaderMass d 2 1 = 7) :
    followerMass d 2 0 = 5 ∧ followerMass d 2 2 = 5 ∧ followerMass d 2 3 = 5 ∧
      leaderMass d 2 0 = 7 ∧ leaderMass d 2 2 = 7 ∧ leaderMass d 2 3 = 7 := by
  have h := (leaderFollower_model_conservation p d 2 3 (by norm_num) (by norm_num)
    hp hsolution).1
  have h₀ := h 1 (by norm_num) 0 (by norm_num)
  have h₂ := h 1 (by norm_num) 2 (by norm_num)
  have h₃ := h 1 (by norm_num) 3 (by norm_num)
  exact ⟨h₀.1.trans hu, h₂.1.trans hu, h₃.1.trans hu,
    h₀.2.trans hv, h₂.2.trans hv, h₃.2.trans hv⟩

example (p : Parameters) (d : Densities) (hp : Admissible p)
    (hsolution : IsSolution p d 2 3) (hresponse : 0 < p.lambda2) :
    turningRate p (p.y0 - 1) < turningRate p (p.y0 + 1) := by
  have hmono := (leaderFollower_model_conservation p d 2 3 (by norm_num) (by norm_num)
    hp hsolution).2.1
  have hle := hmono (show p.y0 - 1 ≤ p.y0 + 1 by linarith)
  apply lt_of_le_of_ne hle
  intro heq
  have heqt : Real.tanh (p.y0 - 1 - p.y0) = Real.tanh (p.y0 + 1 - p.y0) := by
    unfold turningRate at heq
    nlinarith
  have := congrArg Real.artanh heqt
  simp only [Real.artanh_tanh] at this
  linarith

example (p : Parameters) (d : Densities) (hp : Admissible p)
    (hsolution : IsSolution p d 2 3) (hplus : p.alpha .plus = 1)
    (hminus : p.alpha .minus = 1) (hstrength : 0 < p.ql) (x : ℝ) :
    followerAlignment p d .plus x 1 / p.ql =
        ∫ s in Set.Ioi (0 : ℝ), p.Kl s *
          ((d.u .minus (x + s) 1 + d.v .minus (x + s) 1) -
            (d.u .plus (x - s) 1 + d.v .plus (x - s) 1)) ∧
      followerAlignment p d .minus x 2 / p.ql =
        ∫ s in Set.Ioi (0 : ℝ), p.Kl s *
          ((d.u .plus (x - s) 2 + d.v .plus (x - s) 2) -
            (d.u .minus (x + s) 2 + d.v .minus (x + s) 2)) := by
  have h := (leaderFollower_model_conservation p d 2 3 (by norm_num) (by norm_num)
    hp hsolution).2.2 hplus hminus
  constructor
  · rw [h .plus x 1 (by norm_num)]
    simp only [Direction.opposite, Direction.sign, one_mul, mul_div_cancel_left₀ _ hstrength.ne']
  · rw [h .minus x 2 (by norm_num)]
    simp only [Direction.opposite, Direction.sign, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add,
      mul_div_cancel_left₀ _ hstrength.ne']

end DomainsTest.Biology.PatternFormation.LeaderFollowerSwarm
