/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.TrackerLinks
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.PolyBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Means of the tracker polynomials of a nibble round

For an `r`-uniform linear hypergraph `H` with all degrees at most `D` and edge probability
`p`, this file computes or bounds the means of the five tracker polynomials of
`PseudorandomMatching.TrackerLinks`:

* `covLin_mean`: $E[\mathrm{covLin}] = p\, \Phi(S)$;
* `covQuad_mean_le`: $E[\mathrm{covQuad}] \le p \cdot r p D \cdot \Phi(S)$;
* `survLin_mean_le`: $E[\mathrm{survLin}] \le (p + r p D)\, \Phi(S)$;
* `degLin_mean_ge`, `degLin_mean_le`: $d_H(v) (1 - (1 - p)^{(r-1)(D-1)}) \le E[\mathrm{degLin}]
  \le d_H(v) (r - 1) p D$;
* `degQuad_mean_le`: $E[\mathrm{degQuad}] \le d_H(v) ((r - 1) p D)^2 / 2$.

These are the expectations for the nibble behind Corollary 4.3 of D. Y. Kang, T. Kelly,
D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of
Math. 198 (2023), 537–618.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

theorem ieffect_empty {α ι : Type*} [DecidableEq α] (p : α → I) (J : Finset ι)
    (s : ι → Finset α) (w : ι → ℝ) :
    ieffect p J s w ∅ = ∑ j ∈ J, w j * ∏ i ∈ s j, (p i : ℝ) := by
  unfold ieffect
  rw [filter_true_of_mem fun j _ => empty_subset _]
  simp_rw [sdiff_empty]

variable {V : Type} [DecidableEq V] {H : Finset (Finset V)}

theorem sum_covJ (S : Finset V) (g : Finset V → ℝ) (hg : ∀ e, ¬ (S ∩ e).Nonempty → g e = 0) :
    ∑ e ∈ covJ H S, g e.1 = ∑ e ∈ H, g e := by
  rw [covJ, sum_filter_of_ne fun e _ hne => by_contra fun h => hne (hg _ h), sum_attach]

theorem card_inter_eq_zero_of_not_nonempty {S e : Finset V} (h : ¬ (S ∩ e).Nonempty) :
    ((S ∩ e).card : ℝ) = 0 := by
  rw [not_nonempty_iff_eq_empty] at h
  simp [h]

theorem card_degJ (v : V) : ((degJ H v).card : ℝ) = degree H v := by
  rw [degJ, card_attach_filter (fun e => v ∈ e), degree]

theorem coinProb_nonneg {p D : ℝ} (c : Coin H) : 0 ≤ (coinProb H p D c : ℝ) :=
  (coinProb H p D c).2.1

theorem coinProb_le_one {p D : ℝ} (c : Coin H) : (coinProb H p D c : ℝ) ≤ 1 :=
  (coinProb H p D c).2.2

variable {r : ℕ} {p D : ℝ}

/-- **Mean of the linear coverage polynomial.** $E[\mathrm{covLin}] = p\, \Phi_H(S)$. -/
theorem covLin_mean (hp0 : 0 ≤ p) (hp1 : p < 1) (S : Finset V) :
    ieffect (coinProb H p D) (covJ H S) (fun e => {Sum.inl e}) (fun e => ((S ∩ e.1).card : ℝ))
      ∅ = p * setWeight H S := by
  rw [ieffect_empty, setWeight, mul_sum,
    ← sum_covJ S (fun e => p * ((S ∩ e).card : ℝ))
      fun e h => by rw [card_inter_eq_zero_of_not_nonempty h, mul_zero]]
  refine sum_congr rfl fun e _ => ?_
  rw [prod_singleton, coinProb_inl ⟨hp0, hp1.le⟩, mul_comm]

/-- **Mean of the quadratic coverage polynomial, upper bound.** For an `r`-uniform linear
hypergraph with degrees at most `D` and $0 \le p < 1$,
$E[\mathrm{covQuad}] \le p \cdot r p D \cdot \Phi_H(S)$. -/
theorem covQuad_mean_le (hH : IsLinear H) (hr : ∀ e ∈ H, e.card = r) (hp0 : 0 ≤ p)
    (hp1 : p < 1) (hD : ∀ v, (degree H v : ℝ) ≤ D) (S : Finset V) :
    ieffect (coinProb H p D) ((covJ H S).sigma fun e => otherCoins H e.1)
      (fun j => {Sum.inl j.1, j.2}) (fun j => ((S ∩ j.1.1).card : ℝ)) ∅ ≤
      p * (r * (p * D)) * setWeight H S := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  rw [ieffect_empty, sum_sigma, setWeight, mul_sum,
    ← sum_covJ S (fun e => p * (r * (p * D)) * ((S ∩ e).card : ℝ))
      fun e h => by rw [card_inter_eq_zero_of_not_nonempty h, mul_zero]]
  refine sum_le_sum fun e _ => ?_
  have hmass : ∑ c ∈ otherCoins H e.1, (coinProb H p D c : ℝ) ≤ r * (p * D) := by
    rw [otherCoins_eq_meetCoins]
    have := sum_meetCoins_prob_le hH e.2 (subset_refl _) hp0 hp1 hD
    rwa [hr e.1 e.2] at this
  have h1 : ∑ c ∈ otherCoins H e.1, ((S ∩ e.1).card : ℝ) *
      ∏ i ∈ ({Sum.inl e, c} : Finset (Coin H)), (coinProb H p D i : ℝ) =
      ((S ∩ e.1).card : ℝ) * p * ∑ c ∈ otherCoins H e.1, (coinProb H p D c : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun c hc => ?_
    have hne : (Sum.inl e : Coin H) ≠ c := fun h => inl_notMem_otherCoins e.2 (h ▸ hc)
    rw [prod_pair hne, coinProb_inl hp]
    ring
  rw [h1]
  have h0 : 0 ≤ ((S ∩ e.1).card : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp0
  nlinarith [mul_le_mul_of_nonneg_left hmass h0]

/-- **Mean of the lost-weight polynomial, upper bound.** For an `r`-uniform linear hypergraph
with `r ≥ 1`, degrees at most `D` and $0 \le p < 1$,
$E[\mathrm{survLin}] \le (p + r p D)\, \Phi_H(S)$. -/
theorem survLin_mean_le (hH : IsLinear H) (hr1 : 1 ≤ r) (hr : ∀ e ∈ H, e.card = r)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hD : ∀ v, (degree H v : ℝ) ≤ D) (S : Finset V) :
    ieffect (coinProb H p D) ((covJ H S).sigma fun e => hitCoinsOf H e.1) (fun j => {j.2})
      (fun j => ((S ∩ j.1.1).card : ℝ)) ∅ ≤ (p + r * (p * D)) * setWeight H S := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  rw [ieffect_empty, sum_sigma, setWeight, mul_sum,
    ← sum_covJ S (fun e => (p + r * (p * D)) * ((S ∩ e).card : ℝ))
      fun e h => by rw [card_inter_eq_zero_of_not_nonempty h, mul_zero]]
  refine sum_le_sum fun e _ => ?_
  have hne : e.1.Nonempty := card_pos.1 (by rw [hr e.1 e.2]; omega)
  have hmass : ∑ c ∈ hitCoinsOf H e.1, (coinProb H p D c : ℝ) ≤ p + r * (p * D) := by
    rw [hitCoinsOf_eq_insert e.2 hne, sum_insert (inl_notMem_otherCoins e.2), coinProb_inl hp,
      otherCoins_eq_meetCoins]
    have := sum_meetCoins_prob_le hH e.2 (subset_refl _) hp0 hp1 hD
    rw [hr e.1 e.2] at this
    linarith
  have h1 : ∑ c ∈ hitCoinsOf H e.1, ((S ∩ e.1).card : ℝ) *
      ∏ i ∈ ({c} : Finset (Coin H)), (coinProb H p D i : ℝ) =
      ((S ∩ e.1).card : ℝ) * ∑ c ∈ hitCoinsOf H e.1, (coinProb H p D c : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by rw [prod_singleton]
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α := ℝ) (S ∩ e.1).card)]

theorem degLin_ieffect_empty (v : V) :
    ieffect (coinProb H p D) ((degJ H v).sigma fun e => meetCoins H e.1 (e.1.erase v))
      (fun j => {j.2}) (fun _ => 1) ∅ =
      ∑ e ∈ degJ H v, ∑ c ∈ meetCoins H e.1 (e.1.erase v), (coinProb H p D c : ℝ) := by
  rw [ieffect_empty, sum_sigma]
  exact sum_congr rfl fun e _ => sum_congr rfl fun c _ => by rw [prod_singleton, one_mul]

theorem card_erase_of_degJ {v : V} (hr : ∀ e ∈ H, e.card = r) {e : {e // e ∈ H}}
    (he : e ∈ degJ H v) : ((e.1.erase v).card : ℝ) = (r : ℝ) - 1 := by
  have hv : v ∈ e.1 := (mem_filter.1 he).2
  have hr1 : 1 ≤ r := by
    rw [← hr e.1 e.2]
    exact card_pos.2 ⟨v, hv⟩
  rw [card_erase_of_mem hv, hr e.1 e.2, Nat.cast_sub hr1, Nat.cast_one]

/-- **Mean of the linear degree polynomial, upper bound.**
$E[\mathrm{degLin}] \le d_H(v)\,(r - 1) p D$. -/
theorem degLin_mean_le (hH : IsLinear H) (hr : ∀ e ∈ H, e.card = r) (hp0 : 0 ≤ p)
    (hp1 : p < 1) (hD : ∀ v, (degree H v : ℝ) ≤ D) (v : V) :
    ieffect (coinProb H p D) ((degJ H v).sigma fun e => meetCoins H e.1 (e.1.erase v))
      (fun j => {j.2}) (fun _ => 1) ∅ ≤ degree H v * (((r : ℝ) - 1) * (p * D)) := by
  rw [degLin_ieffect_empty, ← card_degJ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  have := sum_meetCoins_prob_le hH e.2 (erase_subset v e.1) hp0 hp1 hD
  rwa [card_erase_of_degJ hr he] at this

/-- **Mean of the linear degree polynomial, lower bound.**
$d_H(v)\,\bigl(1 - (1 - p)^{(r-1)(D-1)}\bigr) \le E[\mathrm{degLin}]$. -/
theorem degLin_mean_ge (hH : IsLinear H) (hr : ∀ e ∈ H, e.card = r) (hp0 : 0 ≤ p)
    (hp1 : p < 1) (hD : ∀ v, (degree H v : ℝ) ≤ D) (v : V) :
    degree H v * (1 - (1 - p) ^ (((r : ℝ) - 1) * (D - 1))) ≤
      ieffect (coinProb H p D) ((degJ H v).sigma fun e => meetCoins H e.1 (e.1.erase v))
        (fun j => {j.2}) (fun _ => 1) ∅ := by
  rw [degLin_ieffect_empty, ← card_degJ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  have hW := one_sub_sum_le_prod (meetCoins H e.1 (e.1.erase v))
    (fun c => (coinProb H p D c : ℝ)) fun c _ => ⟨coinProb_nonneg c, coinProb_le_one c⟩
  rw [prod_meetCoins hH e.2 (erase_subset v e.1) hp0 hp1 hD, card_erase_of_degJ hr he] at hW
  linarith

/-- **Mean of the quadratic degree polynomial, upper bound.**
$E[\mathrm{degQuad}] \le d_H(v)\,((r - 1) p D)^2 / 2$. -/
theorem degQuad_mean_le (hH : IsLinear H) (hr : ∀ e ∈ H, e.card = r) (hp0 : 0 ≤ p)
    (hp1 : p < 1) (hD : ∀ v, (degree H v : ℝ) ≤ D) (v : V) :
    ieffect (coinProb H p D) ((degJ H v).sigma fun e => (meetCoins H e.1 (e.1.erase v)).offDiag)
      (fun j => {j.2.1, j.2.2}) (fun _ => 1 / 2) ∅ ≤
      degree H v * ((((r : ℝ) - 1) * (p * D)) ^ 2 / 2) := by
  rw [ieffect_empty, sum_sigma, ← card_degJ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  have h1 : ∑ x ∈ (meetCoins H e.1 (e.1.erase v)).offDiag,
      (1 / 2 : ℝ) * ∏ i ∈ ({x.1, x.2} : Finset (Coin H)), (coinProb H p D i : ℝ) =
      (1 / 2 : ℝ) * ∑ x ∈ (meetCoins H e.1 (e.1.erase v)).offDiag,
        (coinProb H p D x.1 : ℝ) * (coinProb H p D x.2 : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [prod_pair (mem_offDiag.1 hx).2.2]
  rw [h1]
  have hsq := sum_offDiag_le_sq (meetCoins H e.1 (e.1.erase v))
    (fun c => (coinProb H p D c : ℝ)) fun c _ => coinProb_nonneg c
  have hmass := sum_meetCoins_prob_le hH e.2 (erase_subset v e.1) hp0 hp1 hD
  rw [card_erase_of_degJ hr he] at hmass
  have hm0 : 0 ≤ ∑ c ∈ meetCoins H e.1 (e.1.erase v), (coinProb H p D c : ℝ) :=
    sum_nonneg fun c _ => coinProb_nonneg c
  have hsq2 : (∑ c ∈ meetCoins H e.1 (e.1.erase v), (coinProb H p D c : ℝ)) ^ 2 ≤
      (((r : ℝ) - 1) * (p * D)) ^ 2 := pow_le_pow_left₀ hm0 hmass 2
  linarith

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
