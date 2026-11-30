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
# Erdős Problem 1209
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Monotone.Basic

@[expose] public section

open Nat Set

namespace OpenConjectures.NumberTheory.ErdosProblem1209

/-! Source record `FC-ErdosProblem1209`, ported from FormalConjectures
`ErdosProblems/1209.lean` (all six parts) and checked against
erdosproblems.com/1209. The three refuted fast-shift/always-prime
clauses are restored as positive targets (disproved) with negated
companions; the three Fermat-type existence questions are separate open
targets. Status: partially solved (three questions refuted, three open;
the site lists it OPEN). -/

/-- Fast prime shifts with one good translate have infinitely many
(disproved). -/
def primeShiftInfinite : Prop :=
  ∃ f : ℕ → ℕ, ∀ a : ℕ → ℕ, StrictMono a → (∀ k, f k ≤ a k) →
    (∃ n, ∀ k, (n + a k).Prime) →
    {n | ∀ k, (n + a k).Prime}.Infinite

/-- Its refutation (companion). -/
def refutedPrimeShift : Prop := ¬ primeShiftInfinite

/-- Fast squarefree shifts with one good translate have infinitely many
(disproved). -/
def squarefreeShiftInfinite : Prop :=
  ∃ f : ℕ → ℕ, ∀ a : ℕ → ℕ, StrictMono a → (∀ k, f k ≤ a k) →
    (∃ n, ∀ k, Squarefree (n + a k)) →
    {n | ∀ k, Squarefree (n + a k)}.Infinite

/-- Its refutation (companion). -/
def refutedSquarefreeShift : Prop := ¬ squarefreeShiftInfinite

/-- Some translate makes `n + 2^(2^k)` always prime (disproved). -/
def alwaysPrimeFermat : Prop :=
  ∃ n : ℕ, ∀ k : ℕ, (n + 2 ^ (2 ^ k)).Prime

/-- Its refutation (companion). -/
def refutedAlwaysPrime : Prop := ¬ alwaysPrimeFermat

/-- Some translate makes `n + 2^(2^k)` always squarefree (open). -/
def alwaysSquarefreeFermat : Prop :=
  ∃ n : ℕ, ∀ k : ℕ, Squarefree (n + 2 ^ (2 ^ k))

/-- Some translate makes `n + 2^(2^k)` infinitely often prime (open). -/
def infOftenPrimeFermat : Prop :=
  ∃ n : ℕ, {k | (n + 2 ^ (2 ^ k)).Prime}.Infinite

/-- Some translate makes `n + 2^(2^k)` infinitely often squarefree
(open). -/
def infOftenSquarefreeFermat : Prop :=
  ∃ n : ℕ, {k | Squarefree (n + 2 ^ (2 ^ k))}.Infinite

end OpenConjectures.NumberTheory.ErdosProblem1209
