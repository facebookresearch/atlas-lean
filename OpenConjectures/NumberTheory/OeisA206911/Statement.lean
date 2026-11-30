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
OeisA206911: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Filter
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

open Real Nat Finset Filter

namespace OpenConjectures.NumberTheory.OeisA206911











noncomputable def A206911 (n : ℕ) : ℕ :=

  let S_n_real : ℝ := (range n).sum fun k => 1 / ((k : ℝ) + 1)

  let count_log_terms : ℤ := floor (exp S_n_real - 1)

  n + count_log_terms.toNat


@[nolint defsWithUnderscore]
noncomputable def A206911_diff (n : ℕ) : ℕ := A206911 (n + 1) - A206911 n


@[nolint defsWithUnderscore]
noncomputable def A206911_count_3s (N : ℕ) : ℕ :=
  (range N).sum fun n => if A206911_diff (n + 1) = 3 then 1 else 0


@[nolint defsWithUnderscore]
noncomputable def A206911_count_2s (N : ℕ) : ℕ :=
 (range N).sum fun n => if A206911_diff (n + 1) = 2 then 1 else 0





@[nolint defsWithUnderscore]
def oeis_206911_conjecture : Prop :=

  (∀ n : ℕ, 1 ≤ n → A206911_diff n = 2 ∨ A206911_diff n = 3) ∧

  (∃ L : ℝ,
     (35/10 : ℝ) < L ∧ L < (36/10 : ℝ) ∧
     Tendsto (fun N : ℕ => (A206911_count_3s N : ℝ) / (A206911_count_2s N : ℝ)) atTop (nhds L))


@[nolint defsWithUnderscore]
noncomputable def count_threes (N : ℕ) : ℕ :=
  (range N).sum fun n => if A206911_diff (n + 1) = 3 then 1 else 0




@[nolint defsWithUnderscore]
noncomputable def count_twos (N : ℕ) : ℕ :=
  N - count_threes N


@[nolint defsWithUnderscore]
noncomputable def ratio_threes_to_twos (N : ℕ) : ℝ :=
  if count_twos N = 0 then 0
  else (count_threes N : ℝ) / (count_twos N : ℝ)







@[nolint defsWithUnderscore]
def oeis_a206911_conjecture : Prop := (∀ n : ℕ, 1 ≤ n → (A206911_diff n : ℤ) ∈ ({2, 3} : Set ℤ)) ∧
  (∃ l : ℝ,
    3.5 < l ∧ l < 3.6 ∧
    Tendsto ratio_threes_to_twos atTop (nhds l))

end OpenConjectures.NumberTheory.OeisA206911
