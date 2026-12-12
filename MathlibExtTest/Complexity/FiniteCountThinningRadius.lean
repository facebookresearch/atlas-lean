/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteCountThinningRadius
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial Set

example (P : ℝ[X]) (non : 0 < P.natDegree) (nn : ∀ k, 0 ≤ P.coeff k) (mass : P.eval 1 = 1)
    (z : P.coeff 0 = 0) (s : ℝ) (ps : s ∈ Ioo (0 : ℝ) 1) :
    ¬∃! H : ℝ[X], ((∀ k, 0 ≤ H.coeff k) ∧ H.eval 1 = 1) ∧ H.comp (C s * X + C (1-s)) = P := by
  obtain ⟨B, pb, _, _, strict, fits⟩ := finite_count_thinning_radius P non nn mass
  have zero : B = 0 := by
    apply le_antisymm _ pb; by_contra! pos
    have h := strict 0 le_rfl pos 0 (Nat.zero_le _); simp [z] at h
  intro h; have le := (fits s ⟨ps.1, ps.2.le⟩).mp h
  rw [zero] at le; norm_num at le; exact ps.2.not_ge le
