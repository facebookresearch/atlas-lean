/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.StirlingFirstUnluckyRun
import Mathlib.Data.Finset.Card

/-!
# Bounds from the first preference in a Stirling permutation

For a Stirling permutation of order $n$ with at least three lucky cars, if its second lucky car
has index at least $n$, every lucky car parks at or below the first preference. Because the
lucky cars occupy distinct spots, the first preference also bounds their number.

## References

* Laura Colmenarejo, Jennifer Elder, Kimberly J. Harry, Dorian Smith, Aleyah Dawkins,
  Pamela E. Harris, Selvi Kara, and Bridget Eileen Tenner,
  *On the Lucky and Displacement Statistics of Stirling Permutations*,
  Journal of Integer Sequences 27 (2024), Article 24.6.7, Lemma 30 (p. 13), using Lemma 25 (p. 12).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.pdf
* The proof uses `stirlingParkSpot_before_second_lucky` from `StirlingFirstUnluckyRun`,
  and `ExtremelyLuckyDisplacement.spot_injective` and `stirlingLuckySet_basic`
  from `StirlingLuckyDisplacement`.
-/

namespace MetaMathlibExt

open Finset

private theorem card_lucky_le_of_spots_mem {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (s : Finset ℕ)
    (hs : ∀ i : Fin (2 * n), i.val + 1 ∈ stirlingLuckySet w → stirlingParkSpot w i ∈ s) :
    (stirlingLuckySet w).card ≤ s.card := by
  rw [stirlingLuckySet, card_image_of_injective _ (fun a b h ↦ Fin.ext (Nat.add_right_cancel h))]
  exact card_le_card_of_injOn (stirlingParkSpot w)
    (fun i hi ↦ hs i (mem_stirlingLuckySet_iff.mpr (mem_filter.mp hi).2))
    (ExtremelyLuckyDisplacement.spot_injective hw).injOn

/-- **The first preference bounds the lucky cars.** Let $w$ be a Stirling permutation of
order $n$, read as a parking function of length $2n$, with at least $3$ lucky cars, and let $x$
be the second-smallest lucky car of $w$. If $x \ge n$, then the number of lucky cars of $w$ is
at most $w_1$, and every lucky car parks in one of the spots $1, \dots, w_1$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Lemma 30 (p. 13) (`jis-2024-24.6.7-lem-30`). -/
public theorem stirling_first_pref_ge_lucky (n : ℕ) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) (h3 : 3 ≤ (stirlingLuckySet w).card) (x : ℕ)
    (hx : x ∈ stirlingLuckySet w) (hx2 : ((stirlingLuckySet w).filter (· < x)).card = 1)
    (hxn : n ≤ x) (i₀ : Fin (2 * n)) (hi₀ : i₀.val = 0) :
    (stirlingLuckySet w).card ≤ w i₀ ∧
      ∀ i : Fin (2 * n), i.val + 1 ∈ stirlingLuckySet w → stirlingParkSpot w i ≤ w i₀ := by
  have hpos := i₀.pos
  obtain ⟨hfirst, _, _, hcard⟩ := stirlingLuckySet_basic n (by omega) w hw
  have hletter (i : Fin (2 * n)) (hi : i.val + 1 ∈ stirlingLuckySet w) :
      stirlingParkSpot w i ∈ Icc 1 n := by
    rw [mem_stirlingLuckySet_iff.mp hi]
    exact hw.letter_mem_Icc i
  -- The initial unlucky cars occupy every spot strictly above w₁ through w₁ + x - 2.
  have hfree (i : Fin (2 * n)) (hi : i.val + 1 ∈ stirlingLuckySet w) :
      stirlingParkSpot w i ≤ w i₀ ∨ w i₀ + x - 2 < stirlingParkSpot w i := by
    by_contra! h
    have hmax := (mem_Icc.mp (hletter i hi)).2
    let j : Fin (2 * n) := ⟨stirlingParkSpot w i - w i₀, by omega⟩
    have hj₁ : 2 ≤ j.val + 1 := by dsimp [j]; omega
    have hj₂ : j.val + 1 ≤ x - 1 := by dsimp [j]; omega
    have heq : (⟨0, j.pos⟩ : Fin (2 * n)) = i₀ := Fin.ext hi₀.symm
    have hocc := stirlingParkSpot_before_second_lucky n w hw x hx hx2 j hj₁ hj₂
    rw [heq] at hocc
    have hj : j.val = stirlingParkSpot w i - w i₀ := rfl
    have hspot : stirlingParkSpot w j = stirlingParkSpot w i := by
      rw [hj] at hocc
      exact hocc.trans (Nat.add_sub_of_le h.1.le)
    have hij : j = i := ExtremelyLuckyDisplacement.spot_injective hw hspot
    have hjLucky : j.val + 1 ∈ (stirlingLuckySet w).filter (· < x) := by
      exact mem_filter.mpr ⟨hij ▸ hi, by omega⟩
    have hfirst' : 1 ∈ (stirlingLuckySet w).filter (· < x) :=
      mem_filter.mpr ⟨hfirst, by omega⟩
    have he := card_le_one.mp hx2.le (j.val + 1) hjLucky 1 hfirst'
    omega
  -- If w₁ were 1, at most spots 1 and n could be lucky, even when x = n.
  have hw₀ : 2 ≤ w i₀ := by
    have hwpos := (mem_Icc.mp (hw.letter_mem_Icc i₀)).1
    by_contra! h
    have htwo := card_lucky_le_of_spots_mem hw {1, n} fun i hi ↦ by
      have ⟨hlo, hup⟩ := mem_Icc.mp (hletter i hi)
      rcases hfree i hi with hleft | hright
      · exact mem_insert.mpr (Or.inl (by omega))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by omega)))
    have hcard₂ : ({1, n} : Finset ℕ).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    omega
  have hbound (i : Fin (2 * n)) (hi : i.val + 1 ∈ stirlingLuckySet w) :
      stirlingParkSpot w i ≤ w i₀ := by
    have hmax := (mem_Icc.mp (hletter i hi)).2
    rcases hfree i hi with h | h
    · exact h
    · omega
  refine ⟨?_, hbound⟩
  have h := card_lucky_le_of_spots_mem hw (Icc 1 (w i₀)) fun i hi ↦
    mem_Icc.mpr ⟨(mem_Icc.mp (hletter i hi)).1, hbound i hi⟩
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h

end MetaMathlibExt
