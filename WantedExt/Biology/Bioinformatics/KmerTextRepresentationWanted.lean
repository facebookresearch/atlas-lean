/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Multiset.Bind

/-!
# Weight of a text representation of a k-mer multiset

A `k`-mer multiset is stored as a set of words whose windows of length `k`, counted with
multiplicity, are exactly that multiset. The cost of such a text representation — the total
length of its words with one separator between consecutive words — depends on the words only
through how many there are, so the representations of least weight are exactly those with the
fewest words, and the compression ratio against a plain list of `k`-mers is below `k + 1`.

## Source

H. Z. Q. Chen, S. Kitaev, X. Lang, A. Pyatkin and R. Tang, "Efficient k-mer dataset compression
using Eulerian covers of de Bruijn graphs and BWT", *RAIRO — Theoretical Informatics and
Applications* 59 (2025), 20, doi:10.1051/ita/2025020: Sections 2.4 and 2.5, Theorem 2.2 and
Eqs. (2.5) and (2.6); also the preprint arXiv:2510.22404v1, Sections 1.4 and 1.5.
-/

@[expose] public section

open Finset

namespace WantedExt.Biology.Bioinformatics.KmerTextRepresentationWanted

variable {α : Type*}

/-- The `k`-mer multiset of a word: its `ℓ - k + 1` windows of length `k`, with multiplicity. -/
def kmers (k : ℕ) (w : List α) : Multiset (List α) :=
  ((List.range (w.length - k + 1)).map fun i => (w.drop i).take k : List (List α))

/-- The `k`-mer multiset of a set of words: the multiset union of their `k`-mer multisets. -/
def kmersOf [DecidableEq (List α)] (k : ℕ) (W : Finset (List α)) : Multiset (List α) :=
  W.val.bind (kmers k)

/-- `W` is a text representation of the `k`-mer multiset `M`: its words are at least `k` long
and their windows of length `k`, with multiplicity, are exactly `M`. -/
def IsTextRepresentation [DecidableEq (List α)] (k : ℕ) (M : Multiset (List α))
    (W : Finset (List α)) : Prop :=
  (∀ w ∈ W, k ≤ w.length) ∧ kmersOf k W = M

/-- The weight of a text representation: the total length of its words with one separator
between consecutive words. -/
def weight (W : Finset (List α)) : ℤ :=
  (∑ w ∈ W, (w.length : ℤ)) + W.card - 1

/-- The weight of the plain list of the `k`-mers of `M`. -/
def listWeight (k : ℕ) (M : Multiset (List α)) : ℤ :=
  (k + 1) * M.card - 1

/-- `W` is a compressed text representation of `M`: its weight is below that of the plain
list. -/
def IsCompressed [DecidableEq (List α)] (k : ℕ) (M : Multiset (List α))
    (W : Finset (List α)) : Prop :=
  IsTextRepresentation k M W ∧ weight W < listWeight k M

/-- The compression ratio of a text representation. -/
noncomputable def compressionRatio (k : ℕ) (M : Multiset (List α)) (W : Finset (List α)) : ℝ :=
  (listWeight k M : ℝ) / (weight W : ℝ)

/-- **The weight of a text representation, and the minimum-word criterion** (Theorem 2.2 of the
source, with Eqs. (2.5) and (2.6)).

Let `k ≥ 1` and let `M` be a nonempty `k`-mer multiset. Then:

1. every text representation `W` of `M` has weight `|M| + k |W| - 1`, so the weight depends on
   `W` only through the number of its words;
2. consequently the representations of least weight are exactly those with the fewest words:
   one weighs no more than another exactly when it has no more words;
3. every compressed representation has compression ratio at most
   `k + 1 - k² / (|M| + k - 1)`, which is less than `k + 1`.

Source: Chen, Kitaev, Lang, Pyatkin and Tang, RAIRO-ITA 59 (2025) 20, Theorem 2.2 with
Eqs. (2.5) and (2.6) of its proof. -/
theorem_wanted weight_of_text_representation [DecidableEq (List α)]
    (k : ℕ) (hk : 1 ≤ k) (M : Multiset (List α)) (hM : M ≠ 0) :
    (∀ W : Finset (List α), IsTextRepresentation k M W →
        weight W = (M.card : ℤ) + k * W.card - 1) ∧
      (∀ W W' : Finset (List α), IsTextRepresentation k M W → IsTextRepresentation k M W' →
        (weight W ≤ weight W' ↔ W.card ≤ W'.card)) ∧
      ∀ W : Finset (List α), IsCompressed k M W →
        compressionRatio k M W ≤ (k : ℝ) + 1 - (k : ℝ) ^ 2 / ((M.card : ℝ) + k - 1) ∧
          compressionRatio k M W < (k : ℝ) + 1

end WantedExt.Biology.Bioinformatics.KmerTextRepresentationWanted
