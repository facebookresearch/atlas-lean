/-
Copyright 2025 The Formal Conjectures Authors.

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

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Meta's notice applies only to the integration and adaptation changes: closed
proposition targets, source-supported domain repairs, names, imports and tests.
The original notices and license terms above retain their original scope.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import MathlibExt.NumberTheory.KFull

@[expose] public section

/-!
# Gaps between powerful numbers

Erdős's stronger gap conjecture, https://www.erdosproblems.com/364.
[Er76d] Erdős, P., Problems and results on number theoretic properties of
consecutive integers and related questions. Proceedings of the Fifth Manitoba
Conference on Numerical Mathematics (Univ. Manitoba, Winnipeg, Man., 1975)
(1976), 25–44. Source bibliography and credits: SOURCE-CONTEXT.md.

The positive powerful numbers, including 1, are enumerated increasingly from
index zero. A single positive real exponent works for all indices. The source
states the inequality without an eventual qualifier; the universal form is
retained. Natural subtraction is exact for this increasing enumeration.
-/

namespace OpenConjectures.NumberTheory.ErdosProblem364Strong

/-- The second-successor gap exceeds a fixed positive power of the earlier powerful number. -/
def powerful_second_successor_gap_lower_bound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
    (Nat.nth (Nat.IsKFull 2) (k + 2) - Nat.nth (Nat.IsKFull 2) k : ℝ) >
      (Nat.nth (Nat.IsKFull 2) k : ℝ) ^ c

end OpenConjectures.NumberTheory.ErdosProblem364Strong
