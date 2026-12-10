/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.KmerTextRepresentation
import Mathlib.Tactic.NormNum

/-!
# Tests for the weight of a text representation of a `k`-mer multiset

The source's example of a weight; a one-word text representation of the `3`-mers of `ACGTA`
(non-vacuity of `weight_spec`, with the compression bound attained); a two-word text
representation of the same multiset and the comparison the second clause gives; the case
`k = 1`, with the `1`-mers of `ACA`; and a set with a word shorter than `k`, which is no text
representation and whose weight differs from `|M| + k|W| - 1`.
-/

namespace Cslib.Bioinformatics.Assembly.KmerTextRepresentation

open DeBruijn

/-- The `3`-mers of `ACGTA`: `ACG`, `CGT` and `GTA`. -/
def M₃ : Multiset (List Char) := (kmers 3 "ACGTA".toList : Multiset (List Char))

/-- The source's example (Section 2.5): `{ATGC, ACGA, ACGTA}` has weight `4 + 4 + 5 + 2 = 15`. -/
example : weight ({"ATGC".toList, "ACGA".toList, "ACGTA".toList} : Finset (List Char)) = 15 := by
  decide

/-- Non-vacuity: `{ACGTA}` is a text representation of `M₃` for `k = 3`, and `|M₃| = 3`; its
weight is `5`, it is compressed (`5 < (3 + 1) · 3 - 1 = 11`), and its compression ratio and the
bound `3 + 1 - 3² / (|M₃| + 3 - 1)` of `weight_spec` are both `11 / 5`. -/
example : IsTextRepresentation 3 M₃ {"ACGTA".toList} ∧ M₃.card = 3 ∧
    weight ({"ACGTA".toList} : Finset (List Char)) = 5 ∧
    weight ({"ACGTA".toList} : Finset (List Char)) < (3 + 1) * M₃.card - 1 ∧
    ((3 + 1) * M₃.card - 1 : ℝ) / weight ({"ACGTA".toList} : Finset (List Char)) = 11 / 5 ∧
    (3 + 1 - 3 ^ 2 / (M₃.card + 3 - 1) : ℝ) = 11 / 5 := by
  have hrep : IsTextRepresentation 3 M₃ {"ACGTA".toList} := ⟨by decide, by decide⟩
  have hM : M₃.card = 3 := by decide
  have hw : weight ({"ACGTA".toList} : Finset (List Char)) = 5 := by decide
  refine ⟨hrep, hM, hw, by rw [hw, hM]; norm_num, ?_, ?_⟩ <;> rw [hM]
  · rw [hw]
    norm_num
  · norm_num

/-- `weight_spec` applied to `{ACGTA}`: its weight is `|M₃| + 3|W| - 1`, and its compression
ratio is at most `3 + 1 - 3² / (|M₃| + 3 - 1)`, which is less than `3 + 1`. -/
example : weight ({"ACGTA".toList} : Finset (List Char)) = M₃.card + 3 * 1 - 1 ∧
    ((3 + 1) * M₃.card - 1 : ℝ) / weight ({"ACGTA".toList} : Finset (List Char)) ≤
      3 + 1 - 3 ^ 2 / (M₃.card + 3 - 1) ∧
    (3 + 1 - 3 ^ 2 / (M₃.card + 3 - 1) : ℝ) < 3 + 1 := by
  have hrep : IsTextRepresentation 3 M₃ {"ACGTA".toList} := ⟨by decide, by decide⟩
  have h := weight_spec (k := 3) (by norm_num) M₃
  refine ⟨by simpa using h.1 _ hrep, ?_⟩
  exact_mod_cast h.2.2 _ hrep (by decide)

/-- A second text representation of `M₃`, `{ACG, CGTA}`, has two words and weight
`3 + 4 + 1 = 8`, more than the weight of the one-word representation `{ACGTA}`. -/
example : IsTextRepresentation 3 M₃ {"ACG".toList, "CGTA".toList} ∧
    ({"ACG".toList, "CGTA".toList} : Finset (List Char)).card = 2 ∧
    weight ({"ACG".toList, "CGTA".toList} : Finset (List Char)) = 8 ∧
    weight ({"ACGTA".toList} : Finset (List Char)) <
      weight ({"ACG".toList, "CGTA".toList} : Finset (List Char)) :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-- The second clause of `weight_spec`: `{ACGTA}` has the fewest words among the text
representations of `M₃` (every one is nonempty, as `M₃ ≠ 0`), so it has the least weight. -/
example (W : Finset (List Char)) (hW : IsTextRepresentation 3 M₃ W) :
    weight ({"ACGTA".toList} : Finset (List Char)) ≤ weight W := by
  have hrep : IsTextRepresentation 3 M₃ {"ACGTA".toList} := ⟨by decide, by decide⟩
  have hfew : ∀ W', IsTextRepresentation 3 M₃ W' →
      ({"ACGTA".toList} : Finset (List Char)).card ≤ W'.card := by
    intro W' hW'
    rw [Finset.card_singleton, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
    rintro rfl
    have : M₃ = 0 := by rw [← hW'.2, Finset.sum_empty]
    exact absurd this (by decide)
  have h := (weight_spec (k := 3) (by norm_num) M₃).2.1
  have hmem : ({"ACGTA".toList} : Finset (List Char)) ∈
      {W | IsTextRepresentation 3 M₃ W ∧
        ∀ W', IsTextRepresentation 3 M₃ W' → W.card ≤ W'.card} := ⟨hrep, hfew⟩
  rw [← h] at hmem
  exact hmem.2 W hW

/-- The `1`-mers of `ACA`: `A`, `C` and `A`. -/
def M₁ : Multiset (List Char) := (kmers 1 "ACA".toList : Multiset (List Char))

/-- The case `k = 1` of `weight_spec`: `{ACA}` is a text representation of `M₁`, its weight is
`3 = |M₁| + 1 · 1 - 1`, and its compression ratio `(2 · 3 - 1) / 3 = 5 / 3` is at most the bound
`1 + 1 - 1² / (|M₁| + 1 - 1) = 5 / 3`, which is less than `1 + 1`. -/
example : weight ({"ACA".toList} : Finset (List Char)) = M₁.card + 1 * 1 - 1 ∧
    ((1 + 1) * M₁.card - 1 : ℝ) / weight ({"ACA".toList} : Finset (List Char)) ≤
      1 + 1 - 1 ^ 2 / (M₁.card + 1 - 1) ∧
    (1 + 1 - 1 ^ 2 / (M₁.card + 1 - 1) : ℝ) < 1 + 1 := by
  have hrep : IsTextRepresentation 1 M₁ {"ACA".toList} := ⟨by decide, by decide⟩
  have h := weight_spec (k := 1) (by norm_num) M₁
  refine ⟨by simpa using h.1 _ hrep, ?_⟩
  exact_mod_cast h.2.2 _ hrep (by decide)

/-- Every word of a text representation has length at least `k`: the `3`-mer multisets of the
words of `{A, ACGT}` have as union the `3`-mer multiset `M` of `ACGT`, but `{A, ACGT}` is no text
representation of `M`, and its weight `1 + 4 + 1 = 6` is not `|M| + 3 · 2 - 1 = 7`. -/
example : ¬ IsTextRepresentation 3 (kmers 3 "ACGT".toList : Multiset (List Char))
      {"A".toList, "ACGT".toList} ∧
    ∑ w ∈ ({"A".toList, "ACGT".toList} : Finset (List Char)), (kmers 3 w : Multiset (List Char)) =
      (kmers 3 "ACGT".toList : Multiset (List Char)) ∧
    weight ({"A".toList, "ACGT".toList} : Finset (List Char)) = 6 ∧
    ((kmers 3 "ACGT".toList : Multiset (List Char)).card : ℤ) + 3 * 2 - 1 = 7 :=
  ⟨fun h => absurd (h.1 "A".toList (by decide)) (by decide), by decide, by decide, by decide⟩

end Cslib.Bioinformatics.Assembly.KmerTextRepresentation
