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
Adapted from epoch-research/LeanOpenProblems, google-deepmind/formal-conjectures.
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
Copyright (c) 2026 Epoch AI
MIT License; original terms are retained in OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
OeisA309132: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Coprime.Basic

@[expose] public section

open Rat Nat

namespace OpenConjectures.NumberTheory.OeisA309132








noncomputable def a (n : ℕ) : ℕ :=
  if _h : n = 0 then 0
  else
    let n_q : ℚ := n
    let B_nm1 : ℚ := bernoulli (n - 1)
    let F_n : ℚ := (B_nm1.num : ℚ) / n_q + (B_nm1.den : ℚ) / (n_q * n_q)
    F_n.den



def is_carmichael_number (n : ℕ) : Prop :=
  (¬ Nat.Prime n ∧ n > 1) ∧ (∀ b : ℕ, Nat.gcd b n = 1 → b ^ (n - 1) ≡ 1 [MOD n])


def is_composite (n : ℕ) : Prop := ¬ Nat.Prime n ∧ n > 1





def A309132_conjecture_carmichael : Prop := ∀ (n : ℕ),
  (is_composite n ∧ Squarefree (a n)) ↔ is_carmichael_number n

def A309132_conjecture : Prop :=
  ∀ n : ℕ, 1 < n → (a n = 1 ↔ Nat.Prime n)





def agoh_giuga_condition (n : ℕ) : Prop :=
  1 < n ∧ (n : ℤ) ∣ (Finset.sum (Finset.range n) (fun k : ℕ => (k : ℤ)^(n - 1)) + 1)



def agoh_giuga_conjecture : Prop :=
  ∀ n : ℕ, 1 < n → (Nat.Prime n ↔ agoh_giuga_condition n)







def oeis_309132_conjecture_2 : Prop := A309132_conjecture ↔ agoh_giuga_conjecture

set_option linter.unusedVariables false in




def oeis_309132_conjecture_key (n : ℕ) (hn : n > 1) : Prop := a n = 1 ↔ Nat.Prime n

end OpenConjectures.NumberTheory.OeisA309132
