/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.KmerTextRepresentationWeightWanted

open Cslib.Bioinformatics.Assembly.DeBruijn

/-- The multiset sum of all k-mer occurrences in the finite set of words `W`. -/
def kmerMultiset {α : Type*} (k : ℕ) (W : Finset (List α)) : Multiset (List α) :=
  ∑ w ∈ W, (kmers k w : Multiset (List α))

/-- A finite set of words of length at least `k` representing `M`, including frequencies. -/
def IsTextRepresentation {α : Type*} (k : ℕ) (M : Multiset (List α))
    (W : Finset (List α)) : Prop :=
  (∀ w ∈ W, k ≤ w.length) ∧ kmerMultiset k W = M

/-- Total word length plus one separator between words; the empty set has weight zero. -/
def textWeight {α : Type*} (W : Finset (List α)) : ℕ :=
  (∑ w ∈ W, w.length) + W.card - 1

/-- Storage weight of the plain list of k-mers; the empty multiset has weight zero. -/
def plainWeight {α : Type*} (k : ℕ) (M : Multiset (List α)) : ℕ :=
  (k + 1) * M.card - 1

/-- Ratio of the plain-list weight to the text weight, using rational division. -/
def compressionRatio {α : Type*} (k : ℕ) (M : Multiset (List α))
    (W : Finset (List α)) : ℚ :=
  (plainWeight k M : ℚ) / (textWeight W : ℚ)

/-- Every text representation has weight `|M| + k * |W| - 1`. Among all representations
of the same multiset, weight minimizers are exactly word-count minimizers. For a compressed
representation (text weight strictly less than plain weight), the compression ratio is at most
`k + 1 - k^2 / (|M| + k - 1)`, and this upper bound is strictly less than `k + 1`.

Storage weights use natural subtraction, extending the formulas to empty inputs with weight
zero. An empty representation is never compressed; compressed representations have positive
text weight. The subtraction and division in the ratio bound are rational.

Sources: H. Z. Q. Chen, S. Kitaev, X. Lang, A. Pyatkin and R. Tang, "Efficient k-mer dataset
compression using Eulerian covers of de Bruijn graphs and BWT", RAIRO - Theoretical Informatics
and Applications 59 (2025), 20, https://doi.org/10.1051/ita/2025020; arXiv:2510.22404,
"Preliminaries", Theorems 1 and 2, https://doi.org/10.48550/arXiv.2510.22404. -/
public theorem_wanted text_representation_weight {α : Type*} (k : ℕ) (hk : 2 ≤ k)
    (M : Multiset (List α)) (W : Finset (List α)) (hW : IsTextRepresentation k M W) :
    textWeight W = M.card + k * W.card - 1 ∧
      ((∀ V : Finset (List α), IsTextRepresentation k M V → textWeight W ≤ textWeight V) ↔
        (∀ V : Finset (List α), IsTextRepresentation k M V → W.card ≤ V.card)) ∧
      (textWeight W < plainWeight k M →
        compressionRatio k M W ≤ (k : ℚ) + 1 - (k : ℚ) ^ 2 / ((M.card : ℚ) + (k : ℚ) - 1) ∧
          (k : ℚ) + 1 - (k : ℚ) ^ 2 / ((M.card : ℚ) + (k : ℚ) - 1) < (k : ℚ) + 1)

end WantedExt.Biology.KmerTextRepresentationWeightWanted
