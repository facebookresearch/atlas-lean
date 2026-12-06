/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CommunityTreeBalance
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-! Exact numerical checks for the orientation, group means, and cardinality factor of a balance. -/

namespace DomainsTest.Biology.Omics.CommunityTreeBalance

open Domains.Biology.Omics.CommunityTreeBalance MathlibExt.Biology.Omics.Normalization

private def split : OrientedSplit (Fin 4) :=
  ⟨{0, 1}, {2}, by decide, by decide, by decide⟩

private def sample (u : ℝ) (hu : 0 < u) : PosComposition (Fin 4) :=
  ⟨![1, 16, 2, u], fun i => by fin_cases i <;> norm_num [hu]⟩

-- The geometric mean of 1 and 16 is 4 (not 8.5). The fourth leaf is outside this node.
example (u : ℝ) (hu : 0 < u) :
    split.balance (sample u hu) = Real.sqrt (2 / 3) * Real.log 2 := by
  norm_num [OrientedSplit.balance, split, sample, ← Real.sqrt_eq_rpow]

-- The reversed split has the reciprocal ratio 2/4 rather than 4/2.
example (u : ℝ) (hu : 0 < u) :
    split.swap.balance (sample u hu) = -(Real.sqrt (2 / 3) * Real.log 2) := by
  rw [← mul_neg, ← Real.log_inv]
  norm_num [OrientedSplit.balance, OrientedSplit.swap, split, sample, ← Real.sqrt_eq_rpow]

-- The scaling lemma takes the split, scale, positivity proof, then the composition.
example (u : ℝ) (hu : 0 < u) :
    split.balance ((sample u hu).smul 7 (by norm_num)) = split.balance (sample u hu) :=
  split.balance_smul 7 (by norm_num) (sample u hu)

/-- Smallest possible split: distinct singleton children with equal abundance have balance zero. -/
public theorem equal_singletons :
    (⟨{false}, {true}, by decide, by decide, by decide⟩ : OrientedSplit Bool).balance
      (⟨fun _ => 3, fun _ => by norm_num⟩ : PosComposition Bool) = 0 := by
  simp [OrientedSplit.balance]

end DomainsTest.Biology.Omics.CommunityTreeBalance
