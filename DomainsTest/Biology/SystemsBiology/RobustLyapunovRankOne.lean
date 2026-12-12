/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RobustLyapunovRankOne

/-! # A covered reversible pair and the missing-coverage regression -/

@[expose] public section

open MathlibExt.Biology.Dynamics.ComplexBalanced Domains.Biology.SystemsBiology

private def reversible : ReactionNetwork Bool Bool where
  src j i := if j = i then 1 else 0
  prod j i := if j = i then 0 else 1

example (V : (Bool → ℝ) → ℝ) :
    IsCommonRateLyapunov reversible V ↔ IsRobustRateLyapunov reversible V := by
  exact (isRobustRateLyapunov_iff_isCommonRateLyapunov_of_coverage reversible
    (fun i => ⟨i, by simp [reversible]⟩) V).symm

example (r : Bool → ℝ) : (∀ j i, 0 < reversible.src j i → rankOneVelocity reversible j i r = 0) ↔
    r false = r true := by
  rw [forall_rankOneVelocity_eq_zero_iff_of_coverage reversible
    (fun i => ⟨i, by simp [reversible]⟩)]
  constructor
  · intro h
    have hrow : speciesCurrent reversible r false = r true - r false := by
      simp [speciesCurrent, Matrix.mulVec_apply_eq_sum, reversible, sub_eq_add_neg]
    have he : speciesCurrent reversible r false = 0 := congrFun h false
    exact (sub_eq_zero.mp (hrow.symm.trans he)).symm
  · intro h
    funext i
    cases i <;> simp [speciesCurrent, Matrix.mulVec_apply_eq_sum, reversible, h]

example : ∃ (N : ReactionNetwork (Fin 2) (Fin 2)) (r : Fin 2 → ℝ),
    (∀ j, 0 < r j) ∧ (∀ j i, 0 < N.src j i → rankOneVelocity N j i r = 0) ∧
    speciesCurrent N r ≠ 0 := by
  obtain ⟨N, V, hcommon, _, _, r, hr, hV, hne⟩ := exists_common_not_robust
  exact ⟨N, r, hr, (hcommon.2.2.1 r).mp hV, hne⟩
