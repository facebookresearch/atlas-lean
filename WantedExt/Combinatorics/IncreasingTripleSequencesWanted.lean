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
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- The Meta notice covers integration changes; the original notice covers upstream code. -/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.Pairwise
public import Mathlib.Order.Lattice.Nat
public import Batteries.Util.ProofWanted

/-!
# Increasing sequences of triples

Gowers–Long, Definitions 1.1 and 1.2 and Problem 1.3, define the maximum length
of sequences of triples in {1,…,n}³ for which every earlier triple is smaller in
at least two coordinates than every later triple. The relation is not transitive;
adjacent pairs alone do not suffice. Conjecture 1.8, p. 5, asserts F(n) ≤ n^(3/2)
for all n. For nonnegative n the bound is written as (√n)³ over the reals.
The length set is nonempty and bounded; the test module proves these facts and
attainment, including n = 0 and n = 1. The retrieved paper states the conjecture;
its present-day status is not independently established.

References and upstream attribution:

* https://arxiv.org/abs/1609.08688
* https://github.com/google-deepmind/formal-conjectures/blob/c057e4b79bf5ef7d596d03c8ba12085e7be72f41/FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean
* W. T. Gowers and J. Long, The length of an s-increasing sequence of r-tuples,
  arXiv:1609.08688v2, Definitions 1.1–1.2, Problem 1.3 and Conjecture 1.8.
* https://arxiv.org/abs/1609.08688v2
-/

@[expose] public section

namespace MathlibExt.Combinatorics.IncreasingTripleSequencesWanted

/-- Two triples are related when two distinct coordinates strictly increase. -/
def ltTwo {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j

local infix:50 " <₂ " => ltTwo

/-- All earlier/later pairs in the list satisfy the two-coordinate relation. -/
def IsIncreasingTwo {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop := s.Pairwise ltTwo

/-- The supremum in ℕ of the lengths of the two-increasing lists of triples of natural numbers
whose coordinates all lie in {1,…,n}. -/
noncomputable def maximalLength (n : ℕ) : ℕ :=
  sSup {
    List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasingTwo s) }

local notation "F" => maximalLength

/-- The real-valued upper bound F(n) ≤ (√n)³ for a fixed natural n. -/
def maximalLengthLeStrong (n : ℕ) : Prop := F n ≤ Real.sqrt n ^ 3

/-- Gowers–Long Conjecture 1.8: the bound holds for every natural n. -/
def conjecture : Prop := ∀ n : ℕ, maximalLengthLeStrong n

/-- Gowers–Long Conjecture 1.8: the bound holds for every natural n.

Moved from `OpenConjectures/Combinatorics/IncreasingTripleSequences`. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.IncreasingTripleSequencesWanted
