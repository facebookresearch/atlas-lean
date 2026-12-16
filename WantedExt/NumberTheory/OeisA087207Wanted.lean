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
The Meta notice covers integration and adaptation changes.
Upstream portions retain the notices and license terms above.
-/

module
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.NumberTheory.PrimeCounting
public import Batteries.Util.ProofWanted

/-!
# OEIS A087207

Source: https://oeis.org/A087207
Attribution: Antti Karttunen (2017); sequence: Mitch Cervinka.

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA087207Wanted
/-- Encode distinct prime divisors by bits ordered according to prime index. -/
def a (n : ℕ) : ℕ :=
  ∑ p ∈ (Nat.factorization n).support, 2 ^ (Nat.primeCounting p - 1)
/-- Every natural starting value reaches zero under the prime-divisor encoding map. -/
def primeFactorIterationTerminates : Prop :=
  ∀ (n : ℕ), ∃ k : ℕ, (a^[k]) n = 0

/-- Every natural starting value reaches zero under the prime-divisor encoding map.

Moved from `OpenConjectures/NumberTheory/OeisA087207`. -/
public theorem_wanted primeFactorIterationTerminates_holds : primeFactorIterationTerminates
end MathlibExt.NumberTheory.OeisA087207Wanted
