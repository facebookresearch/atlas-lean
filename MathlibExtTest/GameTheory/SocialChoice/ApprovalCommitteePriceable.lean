/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ApprovalCommitteePriceable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

private def ballot (_ : Fin 1) : Finset (Fin 3) := {0, 1}

-- Elect candidate 0 at price 1/2. Candidate 1's supporter has exactly 1/2 left.
example : (priceableCommittee ballot).1 {0} := by
  refine ⟨1 / 2, fun _ c => if c = 0 then 1 / 2 else 0, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c
    by_cases hc : c = 0 <;> norm_num [hc]
  · intro i
    norm_num [Fin.sum_univ_succ]
  · intro i c
    fin_cases c <;> norm_num [ballot]
  · intro c hc
    obtain rfl := Finset.mem_singleton.mp hc
    norm_num [Fin.sum_univ_succ]
  · intro c hc
    fin_cases c <;> norm_num [Fin.sum_univ_succ] at *
  · intro c hc
    fin_cases c <;> norm_num [Finset.sum_filter, Fin.sum_univ_succ, ballot] at *

-- On the same ballot, candidate 2 cannot receive a positive price.
example : ¬ (priceableCommittee ballot).1 {2} := by
  rintro ⟨p, q, hp, _, _, hballot, helected, _, _⟩
  have hz := hballot 0 2 (by decide)
  exact hp.ne (by simpa [Fin.sum_univ_succ, hz] using helected 2 (Finset.mem_singleton_self 2))
