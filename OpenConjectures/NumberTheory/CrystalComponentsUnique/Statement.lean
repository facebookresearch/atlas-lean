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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Insert

@[expose] public section

/-!
# Uniqueness of biharmonic crystal components

Marco Abrate, Stefano Barbero, Umberto Cerruti, Nadir Murru,
The Biharmonic Mean, https://arxiv.org/abs/1601.03081v1,
formula23, Definition5, and concluding conjecture in section4.
The denominator 2(a+1)(b+1) is positive for the source's a,b>1, so divisibility
encodes precisely the integrality of B(a,b). Components are unordered: swapping
a and b represents the same pair. The parameterized claim is closed universally
with both crystal hypotheses; neither is discarded.
Full original bibliography and credits: SOURCE-CONTEXT.md.
-/

namespace OpenConjectures.NumberTheory.CrystalComponentsUnique

/-- `n` is odd, `n = a * b` with `1 < a` and `1 < b`, and `2 (a + 1) (b + 1)` divides
`(a + b) ^ 2 + (a * b + 1) ^ 2`, that is, B(a, b) = ((a + b)² + (ab + 1)²) / (2(a + 1)(b + 1)) of
the source's formula (23) is a natural number. -/
def IsCrystalWithComponents (n a b : ℕ) : Prop :=
  Odd n ∧ 1 < a ∧ 1 < b ∧ n = a * b ∧
    2 * (a + 1) * (b + 1) ∣ (a + b) ^ 2 + (a * b + 1) ^ 2

/-- The proposed uniqueness of the unordered components of any crystal. -/
def crystal_components_unique : Prop :=
  ∀ n a b c d : ℕ, IsCrystalWithComponents n a b → IsCrystalWithComponents n c d →
    ({a, b} : Finset ℕ) = {c, d}

end OpenConjectures.NumberTheory.CrystalComponentsUnique
