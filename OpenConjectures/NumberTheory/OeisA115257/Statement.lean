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
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
# OEIS A115257

Source: https://oeis.org/A115257
Attribution: Zhi-Wei Sun (2013); sequence: Paul Barry.

-/

@[expose] public section
namespace OpenConjectures.NumberTheory.OeisA115257
/-- Sum squared central binomial coefficients from degree zero through the given index. -/
def a (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sum (fun k => (Nat.centralBinom k) ^ 2)
/-- Polynomial with squared central binomial coefficients. -/
noncomputable def polyP (n : ℕ) : Polynomial ℚ :=
  (Finset.range (n + 1)).sum
    (fun k => Polynomial.C ((Nat.centralBinom k : ℚ) ^ 2) * Polynomial.X ^ k)
/-- Polynomial with squared central binomial coefficients divided by k+1 in the rationals. -/
noncomputable def polyQ (n : ℕ) : Polynomial ℚ :=
  (Finset.range (n + 1)).sum
    (fun k => Polynomial.C (((Nat.centralBinom k : ℚ) ^ 2) / (k + 1 : ℚ)) *
      Polynomial.X ^ k)
/-- Irreducibility of every positive truncation of the squared central-binomial family. -/
def centralBinomialPIrreducible : Prop :=
  ∀ n : ℕ, 1 ≤ n → Irreducible (polyP n)

/-- Irreducibility of the rational family whose coefficients are divided by degree plus one. -/
def centralBinomialQIrreducible : Prop :=
  ∀ n : ℕ, 1 ≤ n → Irreducible (polyQ n)
end OpenConjectures.NumberTheory.OeisA115257
