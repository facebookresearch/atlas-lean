/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.BinaryWindowReportLossShores
public meta import MathlibExt.Combinatorics.Words.BinaryWindowReportLossShores

import Mathlib.Tactic
open BitShore
private def p (i : Nat) : ℤ := if i=0 then 0 else 1
-- One paid length-two reading. The rival 11 changes the second bit and the target by one.
example : binary 2 p ∧ binary 2 (fun i => (i:ℤ)) ∧ (2:ℤ)-p 2=1 := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,rfl⟩
  · intro i hi; interval_cases i <;> decide
  · intro i _; right; push_cast; ring

-- The price-one full-word report is the only one lost by turning the second reference bit on.
example : ∃ q,binary 2 q ∧ 0 < (q 2-q 1)-(p 2-p 1) ∧
    (if q 2-q 0≠p 2-p 0 then (1:ℤ) else 0)≤1 := by
  refine ⟨fun i => i,⟨rfl,?_⟩,by decide,by decide⟩
  intro i _; right; push_cast; ring
