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
OeisA182510: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: open; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import MathlibExt.Data.Set.Density
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Bitwise
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Set.Card

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA182510






def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => Int.xor (a (n + 1)) (n + 2 : ℤ) - a n


def conjecture1 : Prop :=
  Set.ncard {n : ℕ | a n = 0} = 8


def conjecture2 : Prop :=
  ∃ d_pos d_neg : ℝ,
    ({n : ℕ | 0 < a n}).HasDensity d_pos ∧
    ({n : ℕ | a n < 0}).HasDensity d_neg ∧
    d_neg < d_pos

end OpenConjectures.NumberTheory.OeisA182510
