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
OeisA181546: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.Defs

@[expose] public section




section





def LucasSequence.V (P Q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => P
  | n + 2 => P * LucasSequence.V P Q (n + 1) - Q * LucasSequence.V P Q n





def lucasNumber : ℕ → ℤ := LucasSequence.V 1 (-1)

end

namespace OpenConjectures.NumberTheory.OeisA181546







def a (n : ℕ) : ℕ :=
  Finset.sum (Finset.range (n / 2 + 1)) fun k => ((n-k).choose k) ^ 4





def F (n L : ℕ) : ℕ :=
  Finset.sum (Finset.range (n / 2 + 1)) fun k => ((n-k).choose k) ^ L

open Filter Asymptotics Real






@[nolint defsWithUnderscore]
noncomputable def limit_value (L : ℕ) : ℝ :=
  let fib_L : ℝ := Nat.fib L
  let lucas_L : ℝ := (lucasNumber L : ℤ)
  (fib_L * sqrt 5 + lucas_L) / 2










@[nolint defsWithUnderscore]
def oeis_181546_conjecture_0 (L : ℕ) : Prop :=
  Tendsto (fun n => (F (n+1) L : ℝ) / (F n L : ℝ)) atTop (nhds (limit_value L))

end OpenConjectures.NumberTheory.OeisA181546
