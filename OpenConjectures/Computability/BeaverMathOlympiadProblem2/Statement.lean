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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace OpenConjectures.Computability.BeaverMathOlympiadProblem2


def beaverProblem2Antihydra : Prop :=
  ∀ (a : ℕ → ℕ) (b : ℕ → ℤ),
    a 0 = 8 →
    (∀ n, a (n + 1) = (3 * a n) / 2) →
    b 0 = 0 →
    (∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) →
    ∀ n, b n ≥ 0


def beaverProblem2Set : Prop :=
  ∀ (a : ℕ → ℕ), a 0 = 8 →
    (∀ n, a (n + 1) = (3 * a n) / 2) → ∀ n,
      ((Finset.Ico 0 n).filter fun x ↦ Odd (a x)).card ≤
        2 * ((Finset.Ico 0 n).filter fun x ↦ Even (a x)).card

end OpenConjectures.Computability.BeaverMathOlympiadProblem2
