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

public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
# Integer sums of three cubes

Sources: https://en.wikipedia.org/wiki/Sums_of_three_cubes;
https://mathoverflow.net/a/100324, question by David Feldman,
https://mathoverflow.net/users/10909/david-feldman.
The necessary residue obstruction is elementary; sufficiency is the open
content of the stated equivalence. Integer cubes may be positive, zero or
negative. No proof of the equivalence is supplied here.
All original bibliography, mathematical URLs and credits: SOURCE-CONTEXT.md.
-/

namespace OpenConjectures.NumberTheory.SumOfThreeCubesIff

/-- An integer represented as a sum of three integer cubes, allowing zeros and negative values. -/
def IsSumOfThreeCubes (n : ℤ) : Prop :=
  ∃ x y z : ℤ, n = x ^ 3 + y ^ 3 + z ^ 3

/-- The proposed characterization of sums of three integer cubes by the residue obstruction. -/
def three_integer_cubes_iff_allowed_residue : Prop :=
  ∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬ (Int.ModEq 9 n 4 ∨ Int.ModEq 9 n 5)

end OpenConjectures.NumberTheory.SumOfThreeCubesIff
