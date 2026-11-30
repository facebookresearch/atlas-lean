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
OeisA237271: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: mixed; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import MathlibExt.NumberTheory.CarmichaelNumber
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA237271









def a (n : ℕ) : ℕ :=
  let divs_list : List ℕ := (n.divisors.sort (· ≤ ·))
  let consecutive_pairs : List (ℕ × ℕ) := List.zip divs_list divs_list.tail
  let count : ℕ := consecutive_pairs.countP fun pair =>
    let d_k := pair.fst
    let d_k_succ := pair.snd
    Odd d_k_succ ∧ d_k_succ ≥ 2 * d_k
  1 + count


def sortedDivisorsList (n : ℕ) : List ℕ := (n.divisors.sort (· ≤ ·))


def num2DenseSublists (n : ℕ) : ℕ :=
  let divs_list := sortedDivisorsList n
  let consecutive_pairs : List (ℕ × ℕ) := List.zip divs_list divs_list.tail
  let num_jumps : ℕ := consecutive_pairs.countP fun pair =>
    let d_k := pair.fst
    let d_k_succ := pair.snd
    d_k_succ > 2 * d_k
  1 + num_jumps


def A001227 (n : ℕ) : ℕ := (n.divisors.filter Odd).card


def A239657 (n : ℕ) : ℕ :=
  (n.divisors.filter fun m => Odd m ∧ ∃ d ∈ n.divisors, d < m ∧ m < 2 * d).card


def conjecture_2 : Prop :=
  ∀ (n : ℕ), a n = num2DenseSublists n


def conjecture_1 : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n), a n = A001227 n - A239657 n


def a_odd_prime_pow : Prop :=
  ∀ (p k : ℕ) (_hp : p.Prime) (_ho : Odd p), a (p ^ k) = k + 1


def conjecture_3 : Prop :=
  ∀ (n : ℕ),
    a n = 1 + ((sortedDivisorsList n).zip (sortedDivisorsList n).tail).countP
      fun pair => pair.snd > 2 * pair.fst


def conjecture_4 : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n), Odd (a (n ^ 2))


def conjecture_5 : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n), Odd (a (n * (2 * n - 1)))


def observation_carmichael : Prop :=
  ∀ (k : ℕ) (_hk : Nat.IsCarmichaelNumber k), 3 ≤ a k

end OpenConjectures.NumberTheory.OeisA237271
