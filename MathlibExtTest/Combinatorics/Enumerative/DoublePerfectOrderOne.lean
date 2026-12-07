/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions

open MetaMathlibExt

-- Both insertions in Proposition 2 occur, already for total 7.
example : IsDoublePerfectOfOrder 1 7 {1, 1, 1, 2, 2} := by
  apply (isDoublePerfect_one_iff 7 (by decide) _).mpr
  refine ⟨{1, 2, 2}, ?_, Or.inl ⟨by decide, by decide⟩⟩
  unfold IsPerfectPartition subpartitionCount
  decide +kernel

example : IsDoublePerfectOfOrder 1 7 {1, 1, 2, 3} := by
  apply (isDoublePerfect_one_iff 7 (by decide) _).mpr
  refine ⟨{1, 1, 3}, ?_, Or.inr ⟨by decide, by decide⟩⟩
  unfold IsPerfectPartition subpartitionCount
  decide +kernel

-- Inserting two ones into that second perfect partition violates the multiplicity hypothesis.
-- The only subpartition of weight two is the pair of ones, whereas two are required.
example : ¬ IsDoublePerfectOfOrder 1 7 {1, 1, 1, 1, 3} := by
  intro h
  have hc := h.2.2 2 (by decide)
  change subpartitionCount {1, 1, 1, 1, 3} 2 = 2 at hc
  exact (by decide +kernel : subpartitionCount {1, 1, 1, 1, 3} 2 ≠ 2) hc
