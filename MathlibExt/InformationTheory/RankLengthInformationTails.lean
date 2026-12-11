/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Real

namespace InformationTheory

open MeasureTheory Real Finset

/-- **Length distribution of the optimal rank code.** Rank a countable source by decreasing
probability, starting at index zero. Write $L(i)=\lfloor\log_2(i+1)\rfloor$ and let the
information-content CDF $F(t)$ be the mass of symbols with probability at least $2^{-t}$.
For every real $k\ge0$ and $s>0$, $F(k)\le\Pr[L\le k]\le F(k+s)+2^{1-s}$. Zero-mass
symbols do not satisfy either positive mass threshold. The positive slack is retained as in
the source; the bound does not require strict positivity.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §10.1, Theorem 10.4, pp. 200–201; the rank length is Theorem 10.2(1).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem rank_length_information_tails (p : PMF ℕ) (hp : Antitone p) {k s : ℝ}
    (hk : 0 ≤ k) (_hs : 0 < s) :
    let F := fun t : ℝ => p.toMeasure.real {i | (2:ℝ) ^ (-t) ≤ (p i).toReal}
    let G := p.toMeasure.real {i | (Nat.log 2 (i+1) : ℝ) ≤ k}
    F k ≤ G ∧ G ≤ F (k+s) + (2:ℝ) ^ (1-s) := by
  classical
  let μ := p.toMeasure
  let L := {i : ℕ | (Nat.log 2 (i+1) : ℝ) ≤ k}
  let H := fun t : ℝ => {i : ℕ | (2:ℝ) ^ (-t) ≤ (p i).toReal}
  have hcum (i : ℕ) : (i+1 : ℝ) * (p i).toReal ≤ 1 := by
    have he : (i+1 : ℕ) • p i ≤ 1 := calc
      _ = ∑ _j ∈ range (i+1), p i := by simp
      _ ≤ ∑ j ∈ range (i+1), p j := sum_le_sum fun j hj => hp (by simpa using mem_range.mp hj)
      _ ≤ ∑' j, p j := sum_le_tsum _
      _ = 1 := p.tsum_coe
    rw [nsmul_eq_mul] at he
    have hh := ENNReal.toReal_mono ENNReal.one_ne_top he
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one,
      Nat.cast_add, Nat.cast_one] at hh
    exact hh
  change μ.real (H k) ≤ μ.real L ∧ μ.real L ≤ μ.real (H (k+s)) + _
  constructor
  · refine measureReal_mono ?_ (measure_ne_top p.toMeasure _)
    intro i hi
    change (2:ℝ)^(-k) ≤ (p i).toReal at hi
    change (Nat.log 2 (i+1) : ℝ) ≤ k
    rw [← rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2), rpow_natCast]
    have hpow : (2:ℝ)^Nat.log 2 (i+1) ≤ (i+1:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 i.succ_ne_zero
    refine hpow.trans ?_
    rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hi
    have hpos := rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) k
    calc (i+1:ℝ) ≤ 1 / ((2:ℝ)^k)⁻¹ := (le_div_iff₀ (inv_pos.mpr hpos)).mpr
           ((mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ i+1)).trans (hcum i))
         _ = _ := by simp
  · let B := 2 ^ (⌊k⌋₊+1)
    let T := (range B).filter fun i => (p i).toReal < (2:ℝ)^(-(k+s))
    have hsub : L ⊆ H (k+s) ∪ (T : Set ℕ) := by
      intro i hi
      by_cases ht : i ∈ H (k+s)
      · exact Or.inl ht
      · refine Or.inr (mem_filter.mpr ⟨mem_range.mpr ?_, lt_of_not_ge ht⟩)
        have h := (Nat.le_floor_iff hk).mpr (show (Nat.log 2 (i+1):ℝ) ≤ k from hi)
        exact i.lt_succ_self.trans ((Nat.log_lt_iff_lt_pow (b := 2) (by decide) i.succ_ne_zero).mp
          (Nat.lt_succ_of_le h))
    have hT : μ.real T ≤ (B : ℝ) * (2:ℝ)^(-(k+s)) := by
      rw [Measure.real, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum (fun i _ => p.apply_ne_top i)]
      calc _ ≤ ∑ _i ∈ T, (2:ℝ)^(-(k+s)) := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
           _ = T.card * (2:ℝ)^(-(k+s)) := by simp [nsmul_eq_mul]
           _ ≤ _ := by gcongr; exact (card_le_card (filter_subset _ _)).trans_eq (card_range B)
    have hB : (B:ℝ) ≤ (2:ℝ) ^ (k+1) := by
      dsimp only [B]; push_cast
      rw [← rpow_natCast (2:ℝ) (⌊k⌋₊+1)]
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      simp only [Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hk]
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
    calc μ.real T ≤ _ := hT
         _ ≤ (2:ℝ)^(k+1) * (2:ℝ)^(-(k+s)) := by gcongr
         _ = _ := by rw [← rpow_add (by norm_num : (0:ℝ) < 2)]; congr 1; ring

end InformationTheory
