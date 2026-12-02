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

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# Minimal prime powers occurring as finite automorphism orders

OEIS A365179, its first conjecture. The n>=2 domain excludes the special first
entry. The separate claimed group-order/uniqueness refutation is not verified
here and is not transferred to this target. Finite nontrivial groups and
positive powers are explicit; no group existence or minimality proof is asserted.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA365179

/-- The source power formula, with its prime base supplied separately. -/
def automorphismOrderPowerFormula (p : ℕ) : ℕ :=
  if p % 3 = 2 then p ^ 6 else p ^ 7

/-- Source candidate sequence, indexed from one with explicit initial extensions. -/
noncomputable def finiteAutomorphismOrderCandidate : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => automorphismOrderPowerFormula (Nat.nth Nat.Prime (n + 1))

/-- A positive power of the supplied base attained by a finite nontrivial group. -/
def HasFiniteAutomorphismPowerOrder (p m : ℕ) : Prop :=
  (∃ k : ℕ, 0 < k ∧ m = p ^ k) ∧
  ∃ G : Type, ∃ _ : Group G, ∃ _ : Fintype G, ∃ _ : Fintype (MulAut G),
    1 < Fintype.card G ∧ Fintype.card (MulAut G) = m

/-- The source conjecture about the least attainable positive prime-power automorphism order. -/
def least_finite_automorphism_prime_power_order : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let p := Nat.nth Nat.Prime (n - 1)
    HasFiniteAutomorphismPowerOrder p (finiteAutomorphismOrderCandidate n) ∧
      ∀ m : ℕ, HasFiniteAutomorphismPowerOrder p m → finiteAutomorphismOrderCandidate n ≤ m

end OpenConjectures.NumberTheory.OeisA365179
