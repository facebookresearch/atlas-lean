/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeBinLaplaceInformationBalance
import Mathlib.Tactic

open Real Set InformationTheory

-- A full unit cutoff is strictly inferior to the balanced cutoff in
-- at least one of its two coordinate directions.
example : ∃ c∈Ioo (1/2:ℝ) 1,
    min (exp (-1:ℝ)) (1/(exp 1-1))<exp (-c) := by
  obtain ⟨form,c,hc,_,_,_,best⟩ := three_bin_laplace_information_balance
  have z := best 1 zero_lt_one (Ne.symm hc.2.ne)
  rw [form 1 zero_lt_one,form 1 zero_lt_one] at z
  refine ⟨c,hc,?_⟩; simpa only [one_pow,zero_pow (by decide : 2≠0),mul_zero,mul_one,
    zero_add,add_zero] using z
