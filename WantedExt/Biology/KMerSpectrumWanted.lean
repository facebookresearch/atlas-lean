/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm
public import CSLibExt.Bioinformatics.Filtering.QGramLemma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Infix

/-! # K-mer spectrum filtering for semi-global edit distance -/

@[expose] public section

namespace WantedExt.Biology.KMerSpectrumWanted

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Filtering.QGramLemma

/-- The occurrence count of each length-`k` word, including overlapping occurrences.
Strings shorter than `k` have no windows. Counts are cast to integers for subtraction. -/
def spectrum {α : Type*} [DecidableEq α] (k : ℕ) (s : List α) : (Fin k → α) → ℤ :=
  fun w => (Finset.univ.filter fun i : Fin (s.length + 1 - k) =>
    qGram (fun j => s.get j) k i = w).card

/-- The sum of the positive entries of a finite integer vector. -/
def pos {ι : Type*} [Fintype ι] (v : ι → ℤ) : ℤ :=
  ∑ i, max (v i) 0

/-- The sum of the negative entries of a finite integer vector. -/
def neg {ι : Type*} [Fintype ι] (v : ι → ℤ) : ℤ :=
  ∑ i, min (v i) 0

/-- Over a finite alphabet, if `s₁` has unit-cost Levenshtein edit distance `d` from a
contiguous substring `sStar` of `s₂`, then for every `k ≥ 1` the positive part of the
`k`-mer spectrum difference between `s₁` and `s₂` is at most `k * d`, and in the global
case `sStar = s₂` the negative part is at least `-k * d`.
Boolean equality is lawful so the algorithm computes ordinary edit distance.
No lower bound on string lengths is required.

Consequently, if this positive spectrum difference exceeds `k * d`, no substring of
`s₂` has edit distance at most `d` from `s₁`, giving a safe semi-global alignment filter.

Source: M. Ghodsi, B. Liu and M. Pop, "DNACLUST: accurate and efficient clustering of
phylogenetic marker genes", BMC Bioinformatics 12:271 (2011), Methods, k-mer filtering,
Observations 1–2 and Lemma 1, https://doi.org/10.1186/1471-2105-12-271. -/
public theorem_wanted pos_spectrum_sub_le_mul_of_infix
    {α : Type*} [Fintype α] [DecidableEq α] [BEq α] [LawfulBEq α]
    (s₁ s₂ sStar : List α) (d k : ℕ) (hk : 1 ≤ k)
    (hsubstring : sStar.IsInfix s₂) (hdistance : (editDistance s₁ sStar).ret.distance = d) :
    pos (spectrum k s₁ - spectrum k s₂) ≤ (k : ℤ) * (d : ℤ) ∧
    (sStar = s₂ → -((k : ℤ) * (d : ℤ)) ≤ neg (spectrum k s₁ - spectrum k s₂))

end WantedExt.Biology.KMerSpectrumWanted
