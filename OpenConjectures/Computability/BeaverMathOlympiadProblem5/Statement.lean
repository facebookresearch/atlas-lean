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
Material declarations are traced to the immutable upstream files in
provenance/open-conjectures.json. ATLAS adds notices, omits non-license source
prose, and rewrites recorded adapter imports. Mathematical declarations are
unchanged. Historical source labels are retained, not independently reverified.
-/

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

/- Historical source status: unknown; source adequacy: source_faithful. -/




module

public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace OpenConjectures.Computability.BeaverMathOlympiadProblem5


def beaverProblem5 : Prop :=
  ∀ (a b f : ℕ → ℕ),
  (hf : f = fun x ↦ 10 * 2 ^ x - 1) →
  (a_ini : a 0 = 0) → (b_ini : b 0 = 5) →
  (a_rec : ∀ n, a (n + 1) = if f (a n) ≤ b n then a n + 1 else a n) →
  (b_rec : ∀ n, b (n + 1) = if f (a n) ≤ b n then b n - f (a n) else 3 * b n + a n + 5) →
  ∃ i, b i = f (a i) - 1

end OpenConjectures.Computability.BeaverMathOlympiadProblem5
