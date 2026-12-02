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

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Apéry binomial sums

These two finite sums are the source constructions for A005258 and A005259.
The archived OEIS sources and original code citations are recorded with their consumers.
They are definitions of arithmetic sequences; no conjecture or proof is asserted here.

Sequence references: https://oeis.org/A005258 and https://oeis.org/A005259.
Full original code citations and credits accompany their consumers in `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.AperySums

/-- The Apéry sequence for the zeta-two construction. -/
def aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * (n + k).choose k

/-- The Apéry sequence for the zeta-three construction. -/
def aperyZetaThree (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * ((n + k).choose k) ^ 2

end OpenConjectures.NumberTheory.AperySums
