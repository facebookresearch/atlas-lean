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
Adapted from google-deepmind/formal-conjectures.
Immutable upstream URLs and hashes are recorded in provenance/open-conjectures.json.
The formal-math port converts theorem targets to propositions and adapts APIs.
ATLAS restores original notices and maps adapter imports; original licenses are in
OpenConjectures/LICENSES/.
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

/-
Historical source status: open; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# Bateman–Horn counting helpers
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.Algebra.Polynomial.PrimeValueConditions

@[expose] public section

namespace OpenConjectures.NumberTheory.BatemanHornConjecture

open scoped Polynomial

/-- `OmegaP S p` counts the residue classes modulo `p` where at least one
polynomial in `S` vanishes. -/
noncomputable def OmegaP (polys : Finset ℤ[X]) (p : ℕ) : ℕ :=
  {n : ZMod p | ∃ f ∈ polys,
    (f.map (Int.castRingHom (ZMod p))).eval n = 0}.ncard

/-- The product of degrees of polynomials in a finite set. -/
def DegreesProduct (polys : Finset ℤ[X]) : ℕ :=
  polys.prod (fun f => f.natDegree)

/-- The partial Euler product of the Bateman–Horn constant over primes
`p < N`. -/
noncomputable def BatemanHornPartialProduct (polys : Finset ℤ[X])
    (N : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesBelow N,
    (1 - (1 : ℝ) / p) ^ (-polys.card : ℤ) * (1 - (OmegaP polys p : ℝ) / p)

/-- `CountSimultaneousPrimes S x` counts the `n ≤ x` at which all
polynomials in `S` attain a positive prime value. The clamped natural floor
means that `n = 0` is still examined when `x < 0`. -/
noncomputable def CountSimultaneousPrimes (polys : Finset ℤ[X])
    (x : ℝ) : ℕ :=
  Finset.card (Finset.filter
    (fun n : ℕ => ∀ f ∈ polys, 0 < f.eval ↑n ∧ (f.eval ↑n).natAbs.Prime)
    (Finset.range (⌊x⌋₊ + 1)))

end OpenConjectures.NumberTheory.BatemanHornConjecture
