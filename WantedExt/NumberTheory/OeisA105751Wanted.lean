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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Instances.Rat
public import Batteries.Util.ProofWanted

/-!
# OEIS A105751

Source: https://oeis.org/A105751
Attribution: Peter Bala (2023), extending Moll (2012), Conjecture 5.5; sequence: Paul Barry.

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA105751Wanted
/-- `a n` is the imaginary part of ∏_{k=0}^{n} (1 + k·i), an integer, read through `Int.floor`. -/
noncomputable def a (n : ℕ) : ℤ :=
  let productTerm (k : ℕ) : ℂ := 1 + (k : ℂ) * Complex.I
  Int.floor (((Finset.range (n + 1)).prod productTerm).im)

/-- Bala's conjecture in OEIS A105751 for the primes p ≡ 1 (mod 4): for every such prime p,
(p − 1)·v_p(a(n))/n → 1 in ℚ as n → ∞, where v_p is `padicValInt`. -/
def splitPrimeValuationLimit : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime) (_h_mod : p % 4 = 1),
    Filter.Tendsto (fun n ↦ ((p - 1 : ℚ) * (padicValInt p (a n) : ℚ)) / (n : ℚ))
      Filter.atTop (nhds 1)

/-- Bala's conjecture in OEIS A105751 for the primes p ≡ 1 (mod 4): for every such prime p,
(p − 1)·v_p(a(n))/n → 1 in ℚ as n → ∞, where v_p is `padicValInt`.

Moved from `OpenConjectures/NumberTheory/OeisA105751`. -/
public theorem_wanted splitPrimeValuationLimit_holds : splitPrimeValuationLimit
end MathlibExt.NumberTheory.OeisA105751Wanted
