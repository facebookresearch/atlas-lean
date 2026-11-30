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
Material declarations and proofs are traced to the immutable upstream files in
provenance/open-conjectures.json. ATLAS adds notices and omits non-license source
prose; source declarations and proofs are unchanged. Historical source labels
below are retained from the source snapshot, not independently reverified.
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

/- Historical source status: open; source adequacy: source_faithful. -/




module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace OpenConjectures.Combinatorics.IncreasingTripleSequences


def ltTwo {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j

local infix:50 " <₂ " => ltTwo


def IsIncreasingTwo {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop := s.Pairwise ltTwo


noncomputable def maximalLength (n : ℕ) : ℕ :=
  sSup {
    List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasingTwo s) }

local notation "F" => maximalLength


def maximalLengthLeStrong (n : ℕ) : Prop := F n ≤ Real.sqrt n ^ 3

end OpenConjectures.Combinatorics.IncreasingTripleSequences
