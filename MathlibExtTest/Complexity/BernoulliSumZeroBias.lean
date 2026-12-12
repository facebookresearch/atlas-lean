/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BernoulliSumZeroBias
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (ok : ∀ i,p i∈Set.Icc (0:ℝ) 1)
    (pv : 0<∑ i,p i*(1-p i)) :
    (∑ T : Finset I,(∏ i,if i∈T then p i else 1-p i)*((T.card:ℝ)-∑ i,p i)^2)=
      ∑ i,p i*(1-p i) := by
  obtain ⟨one,_,mass,_,id⟩ := bernoulli_sum_zero_bias p ok pv
  have h := id (fun x => x) (fun _ => 1) (fun x => hasDerivAt_id x) continuous_const
  simpa [sq,mul_assoc,intervalIntegral.integral_const,mass,one] using h
