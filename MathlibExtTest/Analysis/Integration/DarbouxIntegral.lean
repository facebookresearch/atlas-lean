/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.DarbouxIntegral
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open MathlibExt.Analysis.Integration Set

private def unitCell : Partition 0 1 where
  n := 1
  points := ![0, 1]
  ordered := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exact zero_lt_one
  first := rfl
  last := rfl

-- The one-cell partition sees the two different extrema of the identity, including both endpoints.
example : lowerDarbouxSum id unitCell = 0 ∧ upperDarbouxSum id unitCell = 1 := by
  unfold lowerDarbouxSum upperDarbouxSum
  dsimp only [unitCell]
  constructor <;> erw [Fin.sum_univ_one] <;> norm_num [csInf_Icc, csSup_Icc]

-- The two extremal integrals pin down the signed height of any constant on an increasing interval.
example (c a b : ℝ) (hab : a < b) :
    lowerDarbouxIntegral (fun _ => c) a b = c * (b - a) ∧
    upperDarbouxIntegral (fun _ => c) a b = c * (b - a) ∧
    RiemannIntegrable (fun _ => c) a b ∧ riemannIntegral (fun _ => c) a b = c * (b - a) := by
  obtain ⟨hl, hlu, hu⟩ := lowerDarbouxIntegral_le_upperDarbouxIntegral_of_bounds
    (f := fun _ => c) (m := c) (M := c) hab (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have hL := le_antisymm (hlu.trans hu) hl
  have hU := le_antisymm hu (hl.trans hlu)
  refine ⟨hL, hU, ⟨⟨c, ?_⟩, ⟨c, ?_⟩, hL.trans hU.symm⟩, hU⟩ <;>
    rintro _ ⟨_, _, rfl⟩ <;> exact le_rfl

-- Reversed endpoints give no partitions, not the negative of the increasing integral.
example (f : ℝ → ℝ) (a b : ℝ) (hba : b < a) :
    lowerDarbouxIntegral f a b = 0 ∧ upperDarbouxIntegral f a b = 0 ∧
    riemannIntegral f a b = 0 := by
  let : IsEmpty (Partition a b) := ⟨fun P => (not_le.mpr hba P.a_le_b).elim⟩
  simp [lowerDarbouxIntegral, upperDarbouxIntegral, riemannIntegral, iSup, iInf, Set.range_eq_empty]
