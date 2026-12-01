/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ProtectiveBehaviorReproductionNumber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for each clause of the control reproduction number theorem, including endpoints. -/

open Set
open Domains.Biology.Epidemiology.ProtectiveBehaviorReproductionNumber

namespace DomainsTest.Biology.Epidemiology.ProtectiveBehaviorReproductionNumber

-- Take all rates and the mosquito ratio equal to one.
private theorem thresholdWitness : alternativeHostThreshold (1 / 2) 0 < 1 := by
  norm_num [alternativeHostThreshold]
  linarith [Real.sqrt_two_lt_three_halves]

example : Rc 1 1 1 1 1 1 (1 / 2) 0 < R0 1 1 1 1 1 1 :=
  (Rc_lt_R0_iff one_pos one_pos one_pos one_pos one_pos
    (by norm_num [Ioo]) (by norm_num [Ico]) (by norm_num)).2 thresholdWitness

-- The sufficient bound holds at equality, not only strictly above it.
example : Rc 1 1 1 1 1 1 (1 / 2) 0 < R0 1 1 1 1 1 1 :=
  Rc_lt_R0_of_uniform_bound one_pos one_pos one_pos one_pos one_pos
    (by norm_num [Ioo]) (by norm_num [Ico]) (by norm_num)

example : R0 1 1 1 1 1 0 ≤ Rc 1 1 1 1 1 0 (1 / 2) (1 / 2) :=
  R0_le_Rc_no_alternative_hosts one_pos one_pos one_pos one_pos one_pos
    (by norm_num [Ico]) (by norm_num [Ioc])

example : R0 1 1 1 1 1 0 < Rc 1 1 1 1 1 0 (1 / 2) 0 :=
  R0_lt_Rc_no_alternative_hosts one_pos one_pos one_pos one_pos one_pos
    (by norm_num [Ioo]) (by norm_num [Ico])

example : deriv (fun q => Rc 1 1 1 1 1 0 (1 / 2) q / R0 1 1 1 1 1 0) 0 < 0 :=
  deriv_Rc_div_R0_neg_no_alternative_hosts one_pos one_pos one_pos one_pos one_pos
    (by norm_num [Ioo]) (by norm_num [Ico])

example : Rc 1 1 1 1 1 0 1 (1 / 2) = R0 1 1 1 1 1 0 :=
  Rc_eq_R0_full_adoption_no_alternative_hosts one_pos one_pos one_pos one_pos one_pos
    (by norm_num [Ioc])

-- At the exact threshold the reproduction numbers are equal, so item 1 needs strictness.
example : alternativeHostThreshold (3 / 4) 0 = 1 / 2 ∧
    Rc 1 1 1 1 1 (1 / 2) (3 / 4) 0 = R0 1 1 1 1 1 (1 / 2) := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [alternativeHostThreshold, Rc, R0, biteWeight, h]

example : Rc 1 1 1 1 1 0 (1 / 2) 1 / R0 1 1 1 1 1 0 <
    Rc 1 1 1 1 1 0 (1 / 2) 0 / R0 1 1 1 1 1 0 :=
  strictAntiOn_Rc_div_R0_no_alternative_hosts one_pos one_pos one_pos one_pos one_pos
    (by norm_num [Ioo]) (by norm_num [Icc]) (by norm_num [Icc]) (by norm_num)

example : (1 / 3 : ℝ) ∈ Icc 0 1 ∧ IsMinOn (Rc 1 1 1 1 1 1 (1 / 2)) (Icc 0 1) (1 / 3) ∧
    Rc 1 1 1 1 1 1 (1 / 2) (1 / 3) < R0 1 1 1 1 1 1 := by
  have h := Rc_minimum one_pos one_pos one_pos one_pos one_pos
    (p := 1 / 2) (l := 1) (by norm_num [Ioc]) one_pos
  convert h using 1 <;> norm_num

-- Published Proposition 5 includes full adoption: the minimizer is the endpoint q = 0.
example : Rc 1 1 1 1 1 1 1 0 < R0 1 1 1 1 1 1 := by
  have h := Rc_minimum one_pos one_pos one_pos one_pos one_pos
    (p := 1) (l := 1) (by norm_num [Ioc]) one_pos
  simpa using h.2.2

-- The preprint's strict minimum statement fails at zero adoption.
example (q : ℝ) : Rc 1 1 1 1 1 1 0 q = R0 1 1 1 1 1 1 := by
  norm_num [Rc, biteWeight]

-- At q = 1, even partial adoption does not change the reproduction number.
example (p : ℝ) : Rc 1 1 1 1 1 0 p 1 = R0 1 1 1 1 1 0 := by
  norm_num [Rc, biteWeight]

end DomainsTest.Biology.Epidemiology.ProtectiveBehaviorReproductionNumber
