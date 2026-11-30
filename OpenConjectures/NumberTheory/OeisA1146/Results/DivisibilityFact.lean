/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Material declarations and proofs are traced to the immutable upstream files in
provenance/open-conjectures.json. ATLAS adds notices and omits non-license source
prose; source declarations and proofs are unchanged. Historical source labels
below are retained from the source snapshot, not independently reverified.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/- Historical source status: mixed; source adequacy: source_faithful. -/

module

public import OpenConjectures.NumberTheory.OeisA1146.Statement
public import Mathlib.Tactic

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA1146


private lemma n_add_two_le_two_pow (n : ℕ) (hn : 2 ≤ n) : n + 2 ≤ 2 ^ n := by
  induction' n, hn using Nat.le_induction with k hk ih
  · decide
  · calc
      k + 1 + 2 = k + 2 + 1 := by omega
      _ ≤ 2 ^ k + 1 := by exact Nat.add_le_add_right ih 1
      _ ≤ 2 ^ k + 2 ^ k := by
        apply Nat.add_le_add_left
        apply Nat.one_le_pow'
      _ = 2 ^ (k + 1) := by ring


theorem divisibility_fact_true : divisibility_fact := by
  intro n hn
  let m := 2 ^ (2 ^ n - (n + 2))
  have h_exp : 2 ^ 2 ^ n = (2 ^ n * 4) * m := by
    dsimp [m]
    have h_four : 2 ^ n * 4 = 2 ^ (n + 2) := by
      calc
        2 ^ n * 4 = 2 ^ n * 2 ^ 2 := by rfl
        _ = 2 ^ (n + 2) := by rw [← pow_add]
    rw [h_four]
    rw [← pow_add]
    congr 1
    exact (Nat.add_sub_cancel' (n_add_two_le_two_pow n hn)).symm
  have H2 : 2 ^ a n = (a n ^ 4) ^ m := by
    dsimp [a, m]
    rw [← pow_mul, ← pow_mul]
    rw [← mul_assoc]
    congr 1
  rw [H2]
  exact Nat.sub_one_dvd_pow_sub_one (a n ^ 4) m

end OpenConjectures.NumberTheory.OeisA1146
