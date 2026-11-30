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
OeisA087455: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: unknown; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

open scoped Topology

namespace OpenConjectures.NumberTheory.OeisA087455








def a : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * a (n + 1) - 3 * a n


noncomputable def significand (x : ℤ) : ℝ :=
  (x.natAbs : ℝ) / 10 ^ ((Nat.digits 10 x.natAbs).length - 1)


def SatisfiesBenford (s : ℕ → ℤ) : Prop :=
  ∀ t ∈ Set.Ico (1 : ℝ) 10,
    Filter.Tendsto
      (fun N : ℕ =>
        ((Finset.range N).filter (fun n => significand (s n) ≤ t)).card / (N : ℝ))
      Filter.atTop
      (nhds (Real.logb 10 t))


def conjecture : Prop :=
  SatisfiesBenford a

end OpenConjectures.NumberTheory.OeisA087455
