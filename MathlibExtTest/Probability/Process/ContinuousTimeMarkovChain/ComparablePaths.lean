/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ComparablePaths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! # A one-way jump to an absorbing state -/

@[expose] public section

open Matrix ProbabilityTheory Relation

private def oneWay : Matrix Bool Bool ℝ :=
  fun a b => if a then 0 else if b then 1 else -1

private theorem rates : IsRateMatrix oneWay := by
  constructor
  · intro i j hij
    cases i <;> cases j <;> norm_num [oneWay] at *
  · intro i
    cases i <;> norm_num [oneWay, Fintype.sum_bool]

example : oneWay.rank = 1 := by
  have h : ∀ i j : Bool, ReflTransGen (fun a b => 0 < oneWay a b) i j ∨
      ReflTransGen (fun a b => 0 < oneWay a b) j i := by
    intro i j
    have step : ReflTransGen (fun a b => 0 < oneWay a b) false true := .single (by norm_num [oneWay])
    cases i <;> cases j <;> first | exact .inl .refl | exact .inl step | exact .inr step
  simpa using rates.rank_of_comparable_paths h
