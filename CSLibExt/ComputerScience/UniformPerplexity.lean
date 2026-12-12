/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.PerTokenPerplexity

/-!
# Perplexity of a uniform next-token predictor

This module proves that a next-token predictor which assigns probability `1 / k` to every
output at every history of ordinary tokens has per-token perplexity `k` on any nonempty corpus
of complete sentences, where `k` is the cardinality of the finite nonempty output vocabulary.

## Main results

* `Cslib.MachineLearning.InformationTheory.perTokenPerplexity_uniform`: per-token perplexity
  of a uniform next-token predictor equals the vocabulary size.

## References

* Michael Collins, *Language Modeling*, §1.3.3, uniform-model example on p. 10,
  https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf.
-/

@[expose] public section

namespace Cslib.MachineLearning.InformationTheory

open scoped ENNReal BigOperators

/-- **Perplexity of a uniform next-token predictor.** Let `V` be a finite nonempty output
vocabulary including `stop`, with cardinality `k`. If a next-token predictor assigns probability
`1 / k` to every output at every history of ordinary tokens, its per-token perplexity on any
nonempty corpus of complete sentences is `k`.

Ordinary sentence tokens exclude `stop`. The sentence branch of `perTokenPerplexity` starts
with an empty history for each sentence, scores its tokens in order and then one final `stop`,
and normalizes by the positive total number of scored positions, including those stops.
A marker supplied only as initial context is not scored.
If `stop` is the only output, every nonempty corpus of empty sentences has perplexity `1`.

Source: Michael Collins, *Language Modeling*, §1.3.3, uniform-model example on p. 10,
https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf. -/
public theorem perTokenPerplexity_uniform {V : Type*} [Fintype V] [Nonempty V]
    (q : List V → PMF V) (stop : V)
    (sentences : List (List {token : V // token ≠ stop}))
    (hsentences : sentences ≠ [])
    (huniform : ∀ (c : List {token : V // token ≠ stop}) (w : V),
      q (c.map Subtype.val) w = (Fintype.card V : ℝ≥0∞)⁻¹) :
    perTokenPerplexity q stop (.inr sentences) = some (Fintype.card V : ℝ≥0∞) := by
  have hspec := perTokenPerplexity_spec q stop (.inr sentences)
  have hNlen : (heldOutTokenSample stop (.inr sentences)).length =
      (sentences.map fun sentence => sentence.length + 1).sum := hspec.1
  have hsum : (sentences.map fun sentence => sentence.length + 1).sum ≠ 0 := by
    intro h0
    rw [List.sum_eq_zero_iff_forall_eq_nat] at h0
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil sentences hsentences
    have hmem : s.length + 1 ∈ sentences.map (fun sentence => sentence.length + 1) := by
      rw [List.mem_map]
      exact ⟨s, hs, rfl⟩
    have hcontra := h0 _ hmem
    omega
  have hN : (heldOutTokenSample stop (.inr sentences)).length ≠ 0 := by
    rw [hNlen]
    exact hsum
  have hall : ∀ p ∈ heldOutTokenSample stop (.inr sentences),
      q p.1 p.2 = (Fintype.card V : ℝ≥0∞)⁻¹ := by
    intro p hp
    have hD : heldOutTokenSample stop (.inr sentences) =
        sentences.flatMap (fun sentence =>
          tokenStreamSample (sentence.map Subtype.val ++ [stop])) := rfl
    rw [hD, List.mem_flatMap] at hp
    obtain ⟨s, hs, hps⟩ := hp
    have hT : tokenStreamSample (s.map Subtype.val ++ [stop]) =
        List.ofFn (fun j : Fin (s.map Subtype.val ++ [stop]).length =>
          ((s.map Subtype.val ++ [stop]).take j.val,
           (s.map Subtype.val ++ [stop]).get j)) := rfl
    rw [hT, List.mem_ofFn] at hps
    obtain ⟨j, hj⟩ := hps
    have hp1 : p.1 = (s.map Subtype.val ++ [stop]).take j.val := by
      rw [← hj]
    have hle : j.val ≤ s.length := by
      have hjlt := j.isLt
      have hlen : (s.map Subtype.val ++ [stop]).length = s.length + 1 := by simp
      omega
    have htake : (s.map Subtype.val ++ [stop]).take j.val =
        (s.take j.val).map Subtype.val := by
      have h1 : (s.map Subtype.val ++ [stop]).take j.val =
          (s.map Subtype.val).take j.val := by
        apply List.take_append_of_le_length
        rw [List.length_map]
        exact hle
      rw [h1, ← List.map_take]
    rw [hp1, htake]
    exact huniform (s.take j.val) p.2
  have huni : ∀ i : Fin (heldOutTokenSample stop (.inr sentences)).length,
      q ((heldOutTokenSample stop (.inr sentences)).get i).1
        ((heldOutTokenSample stop (.inr sentences)).get i).2 =
      (Fintype.card V : ℝ≥0∞)⁻¹ := fun i => hall _ (List.get_mem _ i)
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  have hainv_ne0 : (Fintype.card V : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hL_eq : (∏ i : Fin (heldOutTokenSample stop (.inr sentences)).length,
      q ((heldOutTokenSample stop (.inr sentences)).get i).1
        ((heldOutTokenSample stop (.inr sentences)).get i).2) =
      ∏ _ : Fin (heldOutTokenSample stop (.inr sentences)).length,
        (Fintype.card V : ℝ≥0∞)⁻¹ := by
    apply Finset.prod_congr rfl
    intro i _
    exact huni i
  have hLne0 : (∏ i : Fin (heldOutTokenSample stop (.inr sentences)).length,
      q ((heldOutTokenSample stop (.inr sentences)).get i).1
        ((heldOutTokenSample stop (.inr sentences)).get i).2) ≠ 0 := by
    rw [hL_eq]
    intro h0
    rw [Finset.prod_eq_zero_iff] at h0
    obtain ⟨i, _, hi⟩ := h0
    exact hainv_ne0 hi
  have hLpos : 0 < ∏ i : Fin (heldOutTokenSample stop (.inr sentences)).length,
      q ((heldOutTokenSample stop (.inr sentences)).get i).1
        ((heldOutTokenSample stop (.inr sentences)).get i).2 :=
    pos_iff_ne_zero.mpr hLne0
  have hPPL := (hspec.2.2 hN).2.2.1 hLpos
  have hLle1 : (∏ i : Fin (heldOutTokenSample stop (.inr sentences)).length,
      q ((heldOutTokenSample stop (.inr sentences)).get i).1
        ((heldOutTokenSample stop (.inr sentences)).get i).2) ≤ 1 :=
    Finset.prod_le_one (fun i _ => PMF.coe_le_one _ _)
  have hLnetop : (∏ i : Fin (heldOutTokenSample stop (.inr sentences)).length,
      q ((heldOutTokenSample stop (.inr sentences)).get i).1
        ((heldOutTokenSample stop (.inr sentences)).get i).2) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) hLle1
  have hLne02 : (∏ _ : Fin (heldOutTokenSample stop (.inr sentences)).length,
      (Fintype.card V : ℝ≥0∞)⁻¹) ≠ 0 := by
    rw [← hL_eq]
    exact hLne0
  have hLnetop2 : (∏ _ : Fin (heldOutTokenSample stop (.inr sentences)).length,
      (Fintype.card V : ℝ≥0∞)⁻¹) ≠ ∞ := by
    rw [← hL_eq]
    exact hLnetop
  have hai_toReal : ((Fintype.card V : ℝ≥0∞)⁻¹).toReal =
      ((Fintype.card V : ℝ))⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hL_toReal : (∏ _ : Fin (heldOutTokenSample stop (.inr sentences)).length,
      (Fintype.card V : ℝ≥0∞)⁻¹).toReal =
      (((Fintype.card V : ℝ))⁻¹) ^
        (heldOutTokenSample stop (.inr sentences)).length := by
    rw [ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hai_toReal]
  have hLpos_toReal : 0 < (∏ _ : Fin (heldOutTokenSample stop (.inr sentences)).length,
      (Fintype.card V : ℝ≥0∞)⁻¹).toReal :=
    ENNReal.toReal_pos hLne02 hLnetop2
  have hL_ofReal : ENNReal.ofReal (∏ _ : Fin (heldOutTokenSample stop (.inr sentences)).length,
      (Fintype.card V : ℝ≥0∞)⁻¹).toReal =
      ∏ _ : Fin (heldOutTokenSample stop (.inr sentences)).length,
        (Fintype.card V : ℝ≥0∞)⁻¹ :=
    ENNReal.ofReal_toReal hLnetop2
  have hrpow : (∏ _ : Fin (heldOutTokenSample stop (.inr sentences)).length,
      (Fintype.card V : ℝ≥0∞)⁻¹) ^
        (-1 / ((heldOutTokenSample stop (.inr sentences)).length : ℝ)) =
      ENNReal.ofReal (((∏ _ : Fin (heldOutTokenSample stop (.inr sentences)).length,
        (Fintype.card V : ℝ≥0∞)⁻¹).toReal) ^
        (-1 / ((heldOutTokenSample stop (.inr sentences)).length : ℝ))) := by
    conv_lhs => rw [← hL_ofReal]
    rw [ENNReal.ofReal_rpow_of_pos hLpos_toReal]
  have hkr_pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hx_pos : 0 < ((Fintype.card V : ℝ))⁻¹ := inv_pos.mpr hkr_pos
  have hNne : ((heldOutTokenSample stop (.inr sentences)).length : ℝ) ≠ 0 := by
    exact_mod_cast hN
  have hreal : ((((Fintype.card V : ℝ))⁻¹) ^
      (heldOutTokenSample stop (.inr sentences)).length) ^
        (-1 / ((heldOutTokenSample stop (.inr sentences)).length : ℝ)) =
      (Fintype.card V : ℝ) := by
    have h1 : ((((Fintype.card V : ℝ))⁻¹) ^
        (heldOutTokenSample stop (.inr sentences)).length : ℝ) =
        (((Fintype.card V : ℝ))⁻¹) ^
          (((heldOutTokenSample stop (.inr sentences)).length : ℝ)) :=
      (Real.rpow_natCast _ _).symm
    rw [h1]
    have h2 : ((((Fintype.card V : ℝ))⁻¹) ^
        (((heldOutTokenSample stop (.inr sentences)).length : ℝ))) ^
          (-1 / ((heldOutTokenSample stop (.inr sentences)).length : ℝ)) =
        (((Fintype.card V : ℝ))⁻¹) ^
          (((heldOutTokenSample stop (.inr sentences)).length : ℝ) *
            (-1 / ((heldOutTokenSample stop (.inr sentences)).length : ℝ))) :=
      (Real.rpow_mul (le_of_lt hx_pos) _ _).symm
    rw [h2]
    have h3 : ((heldOutTokenSample stop (.inr sentences)).length : ℝ) *
        (-1 / ((heldOutTokenSample stop (.inr sentences)).length : ℝ)) = -1 := by
      field_simp
    rw [h3]
    rw [Real.rpow_neg (le_of_lt hx_pos) 1, Real.rpow_one, inv_inv]
  rw [hPPL, hL_eq, hrpow, hL_toReal, hreal, ENNReal.ofReal_natCast]

end Cslib.MachineLearning.InformationTheory

end
