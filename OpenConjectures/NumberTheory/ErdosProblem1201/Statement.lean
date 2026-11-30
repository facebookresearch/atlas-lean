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
# Erdős Problem 1201
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.LiminfLimsup

@[expose] public section

open Nat Filter Finset

namespace OpenConjectures.NumberTheory.ErdosProblem1201

/-! Source record `FC-ErdosProblem1201`, ported from FormalConjectures
`ErdosProblems/1201.lean` (`theorem erdos_1201` and the `ε = 1/2`
variant) and checked against erdosproblems.com/1201. The general
question is the open target `typicalLargePrimeDivisor`; the `ε = 1/2`
case proved by Erdős is the unregistered companion `erdosHalf`. Status:
open (main). -/

/-- `n` with a large prime divisor in its length-`k` product window. -/
noncomputable def Erdos1201Set (ε : ℝ) (k : ℕ) : Set ℕ :=
  { n : ℕ |
    ((sSup {p : ℕ | p.Prime ∧ p ∣ ∏ i ∈ range (k + 1), (n + i)} : ℕ) : ℝ) >
      (n : ℝ) ^ (1 - ε) }

open scoped Classical in
/-- Large prime divisors are typical in product windows (open). -/
def typicalLargePrimeDivisor : Prop :=
  ∀ ε > 0, ∀ (η : ℝ), η > 0 → ∃ k : ℕ,
    atTop.liminf (fun x : ℕ ↦
      (((count (· ∈ Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥
        ((1 : ℝ) - η : EReal)

open scoped Classical in
/-- The `ε = 1/2` case (proved by Erdős; companion). -/
def erdosHalf : Prop :=
  ∀ (η : ℝ), η > 0 → ∃ k : ℕ,
    atTop.liminf (fun x : ℕ ↦
      (((count (· ∈ Erdos1201Set (1 / 2 : ℝ) k) x : ℝ) / (x : ℝ)) : EReal)) ≥
        ((1 : ℝ) - η : EReal)

end OpenConjectures.NumberTheory.ErdosProblem1201
