/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.StirlingLuckyBounds
import MathlibExt.Combinatorics.Enumerative.StirlingFirstUnluckyRun
import all MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacement

/-!
# The second lucky Stirling car at the midpoint

If the first preference exceeds one, the midpoint car must set a new record minimum and its
index is odd. Starting at one instead fills a consecutive block up to the midpoint.
-/

namespace MetaMathlibExt

/-- **Stirling permutations whose second lucky car is $n$.** Let $w = w_1 \cdots w_{2n}$ be a
Stirling permutation of order $n$, read as a parking function of length $2n$, such that car $n$
is lucky and exactly one lucky car of $w$ is smaller than $n$, so that $n$ is the second-smallest
element of the lucky set $\mathrm{Lucky}(w)$. (a) If $n$ is even, then $w_1 = 1$, $w_n = n$ and
$\mathrm{Lucky}(w)$ has exactly $2$ elements. (b) If $n$ is odd and $w_1 = 1$, then $w_n = n$ and
$\mathrm{Lucky}(w)$ has exactly $2$ elements.

The paper states this for an admissible lucky set $S$ and a Stirling permutation $w$ with
$\mathrm{Lucky}(w) = S$; here it holds for every such $w$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Lemma 4.3 (`jis-2024-24.6.7-lem-34`). -/
public theorem stirling_second_lucky_eq_n (n : ℕ) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) (hn : n ∈ stirlingLuckySet w)
    (hn2 : ((stirlingLuckySet w).filter (· < n)).card = 1) (i₀ iN : Fin (2 * n))
    (hi₀ : i₀.val = 0) (hiN : iN.val + 1 = n) :
    (Even n → w i₀ = 1 ∧ w iN = n ∧ (stirlingLuckySet w).card = 2) ∧
      (Odd n → w i₀ = 1 → w iN = n ∧ (stirlingLuckySet w).card = 2) := by
  have hp : 0 < n := by have := i₀.isLt; omega
  have hpos := (Finset.mem_Icc.mp (hw.letter_mem_Icc i₀)).1
  have hfirst := (stirlingLuckySet_basic n (by omega) w hw).1
  have hfirstSpot : stirlingParkSpot w i₀ = w i₀ :=
    mem_stirlingLuckySet_iff.mp (by simpa only [hi₀, Nat.zero_add] using hfirst)
  have hlucky : stirlingParkSpot w iN = w iN :=
    mem_stirlingLuckySet_iff.mp (by simpa only [hiN] using hn)
  have hNbig : 1 < n := by
    have hnon : ((stirlingLuckySet w).filter (· < n)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hnon
    obtain ⟨hz', hzn⟩ := Finset.mem_filter.mp hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz'
    omega
  have hblock (i : Fin (2 * n)) (hi : i < iN) : stirlingParkSpot w i = w i₀ + i.val := by
    by_cases hz : i.val = 0
    · have heq : i = i₀ := Fin.ext (hz.trans hi₀.symm)
      simpa only [heq, hi₀, Nat.add_zero] using hfirstSpot
    · have hzero : (⟨0, i.pos⟩ : Fin (2 * n)) = i₀ := Fin.ext hi₀.symm
      have hi' := Fin.lt_def.mp hi
      simpa only [hzero] using stirlingParkSpot_before_second_lucky n w hw n hn hn2 i
        (by omega) (by omega)
  have first_of_even (hEven : Even n) : w i₀ = 1 := by
    by_contra hw₀
    have hupper := (Finset.mem_Icc.mp (hw.letter_mem_Icc iN)).2
    have hbelow : w iN < w i₀ := by
      by_contra! hge
      let j : Fin (2 * n) := ⟨w iN - w i₀, by omega⟩
      have hj : j < iN := Fin.lt_def.mpr (show w iN - w i₀ < iN.val by omega)
      have hocc : stirlingParkSpot w j = stirlingParkSpot w iN := by
        rw [hblock j hj, hlucky]; exact Nat.add_sub_of_le hge
      exact hj.ne (ExtremelyLuckyDisplacement.spot_injective hw hocc)
    have hmin (i : Fin (2 * n)) (hi : i < iN) : w iN < w i := by
      by_contra! hsmall
      have he := ExtremelyLuckyDisplacement.earlier_of_skipped hw (i := i) (j := iN)
        (hlucky.symm ▸ hsmall) (by rw [hlucky, hblock i hi]; omega)
      exact (Fin.lt_asymm hi) he
    have hodd := stirling_odd_of_lt_all_before n w hw iN hmin
    rw [hiN] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) hEven
  have finish (hf : w i₀ = 1) : w iN = n ∧ (stirlingLuckySet w).card = 2 := by
    have hi : (⟨0, iN.pos⟩ : Fin (2 * n)) = i₀ := Fin.ext hi₀.symm
    have hb := stirling_second_lucky_pref n w hw n hn hn2 iN hiN (hi ▸ hf)
    refine ⟨le_antisymm hb.2 hb.1, ?_⟩
    have htwo : 2 ≤ (stirlingLuckySet w).card := by
      have hs : ({1, n} : Finset ℕ) ⊆ stirlingLuckySet w :=
        Finset.insert_subset hfirst (Finset.singleton_subset_iff.mpr hn)
      have hc := Finset.card_le_card hs
      simpa [ne_of_lt hNbig] using hc
    by_contra! hcard
    have h3 : 3 ≤ (stirlingLuckySet w).card := by omega
    have hbound := (stirling_first_pref_ge_lucky n w hw h3 n hn hn2 le_rfl i₀ hi₀).1
    omega
  exact ⟨fun he => ⟨first_of_even he, finish (first_of_even he)⟩, fun _ => finish⟩

end MetaMathlibExt
