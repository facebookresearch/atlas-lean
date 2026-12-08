/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weight of a text representation of a `k`-mer multiset

Chen, Kitaev, Lang, Pyatkin and Tang (2025) store a multiset `M` of `k`-mers as a set of words
`W` whose `k`-mers, counted with multiplicity, are exactly `M`: a *text representation* of `M`.
Its *weight* is its total length with one separator between consecutive words,
`ω(W) = ∑_{w ∈ W} |w| + |W| - 1`, while the plain list of the `k`-mers of `M` has weight
`ω(M) = (k + 1)|M| - 1`. A word `w` of length at least `k` has `|w| - k + 1` `k`-mers, so the
weight of a text representation depends only on its number of words.

## Main definitions

* `IsTextRepresentation k M W`: every word of `W` has length at least `k`, and the multiset union
  of the `k`-mer multisets `kmers k w` of the words `w ∈ W` is `M`.
* `weight W`: `∑_{w ∈ W} |w| + |W| - 1`, in `ℤ`.

## Main results

* `weight_spec`: for `0 < k`, every text representation `W` of `M` has weight
  `|M| + k|W| - 1`; the text representations of `M` of least weight are exactly those with the
  fewest words; and every text representation `W` of `M` with `ω(W) < ω(M)` has compression ratio
  `ω(M) / ω(W) ≤ k + 1 - k² / (|M| + k - 1) < k + 1`.

The `k`-mers of a word are `DeBruijn.kmers`, in order of position; their multiset is the
`k`-mer multiset of the source.

## References

* H. Z. Q. Chen, S. Kitaev, X. Lang, A. Pyatkin and R. Tang, *Efficient `k`-mer dataset
  compression using Eulerian covers of de Bruijn graphs and BWT*, RAIRO Theor. Inform. Appl. 59
  (2025), 20, Sections 2.4–2.5 and Theorem 2.2 with its proof (equations (2.5) and (2.6)).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.KmerTextRepresentation

open DeBruijn

variable {α : Type*}

/-- **Text representation of a `k`-mer multiset** (Chen, Kitaev, Lang, Pyatkin and Tang,
*RAIRO Theor. Inform. Appl.* 59 (2025), 20, Sections 2.4–2.5): a set of words `W` is a text
representation of a multiset `M` of words when every word of `W` has length at least `k` and the
multiset union of the `k`-mer multisets `kmers k w` of the words `w ∈ W`, frequencies included,
is `M`; such an `M` consists of `k`-mers. -/
def IsTextRepresentation (k : ℕ) (M : Multiset (List α)) (W : Finset (List α)) : Prop :=
  (∀ w ∈ W, k ≤ w.length) ∧ ∑ w ∈ W, (kmers k w : Multiset (List α)) = M

/-- **Weight of a set of words** (Chen, Kitaev, Lang, Pyatkin and Tang, *RAIRO Theor. Inform.
Appl.* 59 (2025), 20, Section 2.5): the total length of the words of `W` with one separator
between consecutive words, `∑_{w ∈ W} |w| + |W| - 1`, as an integer (the empty set has weight
`-1`). -/
def weight (W : Finset (List α)) : ℤ := ∑ w ∈ W, (w.length : ℤ) + W.card - 1

/-- The weight of a text representation, without the hypothesis on `k`. -/
private theorem weight_eq {k : ℕ} {M : Multiset (List α)} {W : Finset (List α)}
    (hW : IsTextRepresentation k M W) : weight W = M.card + k * W.card - 1 := by
  obtain ⟨hlen, rfl⟩ := hW
  have hcard : ((Multiset.card (∑ w ∈ W, (kmers k w : Multiset (List α))) : ℕ) : ℤ) =
      ∑ w ∈ W, ((w.length : ℤ) + 1 - k) := by
    rw [Multiset.card_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have := hlen w hw
    simp only [Multiset.coe_card, kmers, List.length_map, List.length_range]
    omega
  rw [hcard, weight, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- **Weight of a text representation of a `k`-mer multiset** (Chen, Kitaev, Lang, Pyatkin and
Tang, *RAIRO Theor. Inform. Appl.* 59 (2025), 20, Theorem 2.2 and equations (2.5) and (2.6) in
its proof). Fix `0 < k` and a multiset `M` of words (one with a text representation consists of
`k`-mers). A text representation of `M` is a set `W` of words of length at least `k` whose
`k`-mer multisets `kmers k w` have multiset union `M` (`IsTextRepresentation`); its weight is
`ω(W) = ∑_{w ∈ W} |w| + |W| - 1` (`weight`), while the plain list of the `k`-mers of `M` has
weight `ω(M) = (k + 1)|M| - 1`. Then:

1. every text representation `W` of `M` has weight `ω(W) = |M| + k|W| - 1`;
2. the text representations of `M` of least weight are exactly those with the fewest words,
`argmin ω(W) = argmin |W|` over the text representations `W` of `M`;
3. every text representation `W` of `M` that is compressed, `ω(W) < ω(M)`, has compression ratio
`ω(M) / ω(W) ≤ k + 1 - k² / (|M| + k - 1) < k + 1`, computed in `ℝ`. -/
theorem weight_spec {k : ℕ} (hk : 0 < k) (M : Multiset (List α)) :
    (∀ W, IsTextRepresentation k M W → weight W = M.card + k * W.card - 1) ∧
    {W | IsTextRepresentation k M W ∧
        ∀ W', IsTextRepresentation k M W' → weight W ≤ weight W'} =
      {W | IsTextRepresentation k M W ∧
        ∀ W', IsTextRepresentation k M W' → W.card ≤ W'.card} ∧
    (∀ W, IsTextRepresentation k M W → weight W < (k + 1) * M.card - 1 →
      ((k + 1) * M.card - 1 : ℝ) / weight W ≤ k + 1 - k ^ 2 / (M.card + k - 1) ∧
      (k + 1 - k ^ 2 / (M.card + k - 1) : ℝ) < k + 1) := by
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  refine ⟨fun W hW => weight_eq hW, ?_, fun W hW hc => ?_⟩
  · ext W
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hW => forall₂_congr fun W' hW' => ?_
    rw [weight_eq hW, weight_eq hW', sub_le_sub_iff_right, add_le_add_iff_left,
      mul_le_mul_iff_right₀ hk0, Nat.cast_le]
  · have hw := weight_eq hW
    -- A compressed representation is nonempty: the empty set represents only `0`, with
    -- `ω(∅) = ω(0) = -1`.
    have hne : 1 ≤ W.card := by
      by_contra h
      have h0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
      have hM : M = 0 := by rw [← hW.2, h0, Finset.sum_empty]
      simp [hM, h0, weight] at hc
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hWR : (1 : ℝ) ≤ W.card := by exact_mod_cast hne
    have hwR : (weight W : ℝ) = M.card + k * W.card - 1 := by exact_mod_cast hw
    have hcR : (weight W : ℝ) < (k + 1) * M.card - 1 := by exact_mod_cast hc
    -- Compression forces `|W| < |M|`, so `|M| + k - 1 > 0` even when `k = 1`.
    have hMW : (W.card : ℝ) < M.card := by nlinarith
    have hden : (0 : ℝ) < M.card + k - 1 := by linarith
    have hle : (M.card + k - 1 : ℝ) ≤ weight W := by nlinarith
    refine ⟨?_, ?_⟩
    · calc ((k + 1) * M.card - 1 : ℝ) / weight W
          ≤ ((k + 1) * M.card - 1 : ℝ) / (M.card + k - 1) :=
            div_le_div_of_nonneg_left (by linarith) hden hle
        _ = k + 1 - k ^ 2 / (M.card + k - 1) := by
            field_simp
            ring
    · have : (0 : ℝ) < k ^ 2 / (M.card + k - 1) := by positivity
      linarith

end Cslib.Bioinformatics.Assembly.KmerTextRepresentation
