/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.TwoStageAdvantage
import Mathlib.Tactic.NormNum

/-!
# Tests for two-stage game advantages

With a fair first-stage bit, returning the bit or its negation gives the same law, but the two
continuations disagree at every input. With unequal first-stage point masses and a shared
continuation returning its input, the only contribution to the bound is total variation.
-/

namespace Cslib.Crypto.FrameworkTests.TwoStageAdvantage

open Cslib.Crypto.Framework MathlibExt.Probability.TotalVariationDistance
open scoped Cslib.Probability.PMF

private noncomputable def coin : PMF Bool := Cslib.Probability.PMF.uniformOfFintype Bool

private theorem advantage_pure_of_ne {a b : Bool} (hab : a ≠ b) :
    advantage (PMF.pure a) (PMF.pure b) = 1 := by
  rw [advantage_eq_dist]
  apply Cslib.Probability.PMF.dist_eq_one_of_disjoint_support
  simpa [PMF.support_pure] using hab

-- The unconditional advantage is zero, even though its conditional average is one.
example :
    advantage (coin.bind PMF.pure) (coin.bind fun b => PMF.pure (!b)) = 0 ∧
    (∑' b, (coin b).toReal * advantage (PMF.pure b) (PMF.pure (!b))) = 1 := by
  constructor
  · have h : (coin.bind fun b => PMF.pure (!b)) = coin := by
      ext b
      cases b <;> simp [PMF.bind_apply, tsum_fintype, PMF.pure_apply, coin,
        Cslib.Probability.PMF.uniformOfFintype_apply]
    rw [h, PMF.bind_pure, advantage_self]
  · norm_num [tsum_fintype, Fintype.sum_bool, coin, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_bool, ENNReal.toReal_inv, advantage_pure_of_ne]

-- The advantage is one, and the bound is attained entirely by the first-stage distance.
example :
    advantage ((PMF.pure true).bind PMF.pure) ((PMF.pure false).bind PMF.pure) = 1 ∧
    totalVariationDist (PMF.pure true).toMeasure (PMF.pure false).toMeasure +
      (∑' b, (PMF.pure false b).toReal * advantage (PMF.pure b) (PMF.pure b)) = 1 := by
  constructor
  · simpa only [PMF.pure_bind] using advantage_pure_of_ne (by decide : true ≠ false)
  · simp [PMF.toMeasure_pure, totalVariationDist_dirac]

-- A point mass on an infinite type ignores disagreement outside its support.
example :
    advantage ((PMF.pure (0 : ℕ)).bind fun _ => PMF.pure true)
      ((PMF.pure (0 : ℕ)).bind fun n => PMF.pure (n == 0)) = 0 ∧
    (∑' n, (PMF.pure (0 : ℕ) n).toReal *
      advantage (PMF.pure true) (PMF.pure (n == 0))) = 0 := by
  constructor
  · simp [PMF.pure_bind]
  · refine (tsum_congr fun n => ?_).trans tsum_zero
    by_cases hn : n = 0
    · subst n
      simp
    · simp [PMF.pure_apply, hn]


-- Clients of the two conclusions.
example : advantage (coin.bind PMF.pure) (coin.bind fun b => PMF.pure (!b)) ≤
    ∑' b, (coin b).toReal * advantage (PMF.pure b) (PMF.pure (!b)) :=
  (advantage_bind_le coin PMF.pure fun b => PMF.pure (!b)).1

example : advantage ((PMF.pure true).bind PMF.pure) ((PMF.pure false).bind PMF.pure) ≤
    totalVariationDist (PMF.pure true).toMeasure (PMF.pure false).toMeasure +
      ∑' b, (PMF.pure false b).toReal * advantage (PMF.pure b) (PMF.pure b) :=
  (advantage_bind_le (PMF.pure false) PMF.pure PMF.pure).2 (PMF.pure true)

end Cslib.Crypto.FrameworkTests.TwoStageAdvantage
