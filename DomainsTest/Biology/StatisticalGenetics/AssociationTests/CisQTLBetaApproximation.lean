/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.CisQTLBetaApproximation

/-!
# Tests of cis-QTL permutation beta adjustment

Concrete scans exercise ties and both adaptive stopping thresholds. Corollaries exercise
independent uniform minima, positive beta shapes, and the probability integral transform.
-/

section

namespace DomainsTest.Biology.CisQTLBetaApproximation

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.CisQTLBetaApproximationWanted
open MathlibExt.Probability.Statistics.MultipleTesting

private noncomputable def nominal (P g : Fin 2 → ℝ) : ℝ := max 0 (min 1 (P 0 + g 0 / 4))

private theorem nominal_bounds (P g : Fin 2 → ℝ) : nominal P g ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private def dosages : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, 0]]

private noncomputable def phenotype : Fin 2 → ℝ := ![1 / 4, 1 / 2]

private def draws (j : ℕ) : Equiv.Perm (Fin 2) :=
  if j % 2 = 0 then Equiv.swap 0 1 else 1

private noncomputable def minima (j : ℕ) : ℝ :=
  scanMinimum (by norm_num : 0 < 2) nominal dosages phenotype (draws j)

private theorem observed_minimum :
    scanMinimum (by norm_num : 0 < 2) nominal dosages phenotype 1 = 1 / 4 := by
  norm_num [scanMinimum, minimumPValue, Finset.univ_fin2, nominal, dosages, phenotype]

private theorem sampled_minimum (j : ℕ) : minima j = if j % 2 = 0 then 1 / 2 else 1 / 4 := by
  unfold minima draws
  split_ifs <;> norm_num [scanMinimum, minimumPValue, Finset.univ_fin2,
    nominal, dosages, phenotype, Equiv.swap_apply_def]

private theorem count_zero : extremeCount minima (1 / 4) 0 = 0 := by
  simp [extremeCount, numBelow]

private theorem count_one : extremeCount minima (1 / 4) 1 = 0 := by
  simp only [extremeCount, numBelow, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  norm_num [sampled_minimum]

private theorem count_two : extremeCount minima (1 / 4) 2 = 1 := by
  simp only [extremeCount, numBelow, Finset.card_filter]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  norm_num [sampled_minimum]

private theorem count_three : extremeCount minima (1 / 4) 3 = 1 := by
  simp only [extremeCount, numBelow, Finset.card_filter]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  norm_num [sampled_minimum]

private theorem count_four : extremeCount minima (1 / 4) 4 = 2 := by
  simp only [extremeCount, numBelow, Finset.card_filter]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  norm_num [sampled_minimum]

example : monteCarloPermutationPValue
    (fun σ => -scanMinimum (by norm_num : 0 < 2) nominal dosages phenotype σ)
    (1 : Equiv.Perm (Fin 2)) (fun j : Fin 4 => draws j) = 3 / 5 := by
  have h := cisQTL_permutation_beta_adjustment 2 2 4 1 5 (by norm_num)
    nominal nominal_bounds dosages phenotype draws
  have hd := h.2.1.1
  change monteCarloPermutationPValue _ _ _ =
    ((extremeCount minima (scanMinimum _ nominal dosages phenotype 1) 4 : ℝ) + 1) /
      ((4 : ℝ) + 1) at hd
  norm_num [observed_minimum, count_four] at hd
  exact hd

example : adaptiveStop minima (1 / 4) 1 5 = 2 ∧ adaptivePValue minima (1 / 4) 1 5 = 2 / 3 := by
  have h := cisQTL_permutation_beta_adjustment 2 2 4 1 5 (by norm_num)
    nominal nominal_bounds dosages phenotype draws
  have ha := h.2.2.1
  change adaptiveStop minima (scanMinimum _ nominal dosages phenotype 1) 1 5 ≤ 5 ∧ _ at ha
  rw [observed_minimum] at ha
  have ht : adaptiveStop minima (1 / 4) 1 5 ≤ 2 := by
    apply Nat.find_min'
    exact Or.inl (by rw [count_two])
  have ht' : adaptiveStop minima (1 / 4) 1 5 = 2 := by
    have hstop := ha.2.2.1
    change adaptiveStop minima (1 / 4) 1 5 = 5 ∨
      extremeCount minima (1 / 4) (adaptiveStop minima (1 / 4) 1 5) = 1 at hstop
    interval_cases hval : adaptiveStop minima (1 / 4) 1 5 <;>
      norm_num [hval, count_zero, count_one, count_two] at hstop; simp_all
  refine ⟨ht', ?_⟩
  have hf := ha.2.2.2.2
  change adaptivePValue minima (1 / 4) 1 5 =
    ((extremeCount minima (1 / 4) (adaptiveStop minima (1 / 4) 1 5) : ℝ) + 1) /
      ((adaptiveStop minima (1 / 4) 1 5 : ℝ) + 1) at hf
  norm_num [ht', count_two] at hf
  exact hf

example : adaptiveStop minima (1 / 4) 3 3 = 3 ∧ adaptivePValue minima (1 / 4) 3 3 = 1 / 2 := by
  have h := cisQTL_permutation_beta_adjustment 2 2 4 3 3 (by norm_num)
    nominal nominal_bounds dosages phenotype draws
  have ha := h.2.2.1
  change adaptiveStop minima (scanMinimum _ nominal dosages phenotype 1) 3 3 ≤ 3 ∧ _ at ha
  rw [observed_minimum] at ha
  have ht : adaptiveStop minima (1 / 4) 3 3 = 3 := by
    have hbound := ha.1
    change adaptiveStop minima (1 / 4) 3 3 ≤ 3 at hbound
    have hstop := ha.2.2.1
    change adaptiveStop minima (1 / 4) 3 3 = 3 ∨
      extremeCount minima (1 / 4) (adaptiveStop minima (1 / 4) 3 3) = 3 at hstop
    interval_cases hval : adaptiveStop minima (1 / 4) 3 3 <;>
      norm_num [hval, count_zero, count_one, count_two, count_three] at hstop; simp_all
  refine ⟨ht, ?_⟩
  have hf := ha.2.2.2.2
  change adaptivePValue minima (1 / 4) 3 3 =
    ((extremeCount minima (1 / 4) (adaptiveStop minima (1 / 4) 3 3) : ℝ) + 1) /
      ((adaptiveStop minima (1 / 4) 3 3 : ℝ) + 1) at hf
  norm_num [ht, count_three] at hf
  exact hf

example (θ : ℝ × ℝ) (hα : 0 < θ.1) (hβ : 0 < θ.2)
    (hmax : IsMaxOn (betaLogLikelihood (fun j : Fin 4 => minima j))
      {η : ℝ × ℝ | 0 < η.1 ∧ 0 < η.2} θ) :
    Real.exp (betaLogLikelihood (fun j : Fin 4 => minima j) θ) =
      ∏ j : Fin 4, betaPDFReal θ.1 θ.2 (minima j) := by
  have h := cisQTL_permutation_beta_adjustment 2 2 4 1 5 (by norm_num)
    nominal nominal_bounds dosages phenotype draws
  have hp (j : Fin 4) : minima j ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [sampled_minimum]
    split_ifs <;> norm_num
  have hl := (h.2.2.2.2.1 θ hα hβ hp hmax).1
  change betaLogLikelihood (fun j : Fin 4 => minima j) θ =
    ∑ j : Fin 4, Real.log (betaPDFReal θ.1 θ.2 (minima j)) at hl
  rw [hl, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  exact Real.exp_log (betaPDFReal_pos (hp j).1 (hp j).2 hα hβ)

example (θ : ℝ × ℝ) (hα : 0 < θ.1) (hβ : 0 < θ.2)
    (hmax : IsMaxOn (betaLogLikelihood (fun j : Fin 4 => minima j))
      {η : ℝ × ℝ | 0 < η.1 ∧ 0 < η.2} θ) :
    betaAdjustedPValue θ (1 / 4) ^ 2 ≤ betaAdjustedPValue θ (1 / 4) := by
  have h := cisQTL_permutation_beta_adjustment 2 2 4 1 5 (by norm_num)
    nominal nominal_bounds dosages phenotype draws
  have hp (j : Fin 4) : minima j ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [sampled_minimum]
    split_ifs <;> norm_num
  have hb := (h.2.2.2.2.1 θ hα hβ hp hmax).2.2.2
  change betaAdjustedPValue θ (scanMinimum _ nominal dosages phenotype 1) ∈
    Set.Icc (0 : ℝ) 1 at hb
  rw [observed_minimum] at hb
  nlinarith [hb.1, hb.2]

example : adaptiveStop minima (1 / 4) 0 5 = 0 := by
  have h := cisQTL_permutation_beta_adjustment 2 2 4 0 5 (by norm_num)
    nominal nominal_bounds dosages phenotype draws
  have hp := h.2.2.1.2.2.2.1
  change ∀ s < adaptiveStop minima (scanMinimum _ nominal dosages phenotype 1) 0 5,
    s < 5 ∧ extremeCount minima (scanMinimum _ nominal dosages phenotype 1) s < 0 at hp
  rw [observed_minimum] at hp
  by_contra ht
  have hc := hp 0 (Nat.pos_of_ne_zero ht)
  omega

example : adaptiveStop minima (1 / 4) 5 0 = 0 := by
  have h := cisQTL_permutation_beta_adjustment 2 2 4 5 0 (by norm_num)
    nominal nominal_bounds dosages phenotype draws
  have ht := h.2.2.1.1
  change adaptiveStop minima (scanMinimum _ nominal dosages phenotype 1) 5 0 ≤ 0 at ht
  rw [observed_minimum] at ht
  exact Nat.eq_zero_of_le_zero ht

example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin 3 → Ω → ℝ) (hi : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    μ.real {ω | minimumPValue (by norm_num : 0 < 3) (fun i => X i ω) ≤ 1 / 2} = 7 / 8 := by
  have h := cisQTL_permutation_beta_adjustment 2 3 4 1 5 (by norm_num)
    nominal nominal_bounds (fun _ => ![0, 0]) phenotype draws
  have ht := (h.2.2.2.1 Ω μ X hi hX).2 (1 / 2) (by norm_num)
  norm_num at ht
  exact ht

/-- `DomainsTest.Biology.CisQTLBetaApproximation.independent_minimum_adjustment_uniform`
combines the minimum law and beta adjustment for three independent uniform p-values. -/
private theorem independent_minimum_adjustment_uniform {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin 3 → Ω → ℝ) (hi : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    HasLaw (fun ω => betaAdjustedPValue (1, 3)
      (minimumPValue (by norm_num : 0 < 3) (fun i => X i ω)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) μ := by
  have h := cisQTL_permutation_beta_adjustment 2 3 4 1 5 (by norm_num)
    nominal nominal_bounds (fun _ => ![0, 0]) phenotype draws
  have hm := (h.2.2.2.1 Ω μ X hi hX).1
  exact h.2.2.2.2.2.2 Ω μ _ (1, 3) (by norm_num) (by norm_num) hm

example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → ℝ) (hU : HasLaw U (betaMeasure 2 3) μ) :
    HasLaw (fun ω => betaAdjustedPValue (2, 3) (U ω))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) μ := by
  have h := cisQTL_permutation_beta_adjustment 2 2 4 1 5 (by norm_num)
    nominal nominal_bounds dosages phenotype draws
  exact h.2.2.2.2.2.2 Ω μ U (2, 3) (by norm_num) (by norm_num) hU

example : ∃ q ∈ Set.Ioo (0 : ℝ) 1, betaAdjustedPValue (2, 3) q < 1 / 10000 := by
  have h := cisQTL_permutation_beta_adjustment 2 2 99 1 5 (by norm_num)
    nominal nominal_bounds dosages phenotype draws
  have hs := h.2.2.2.2.2.1 (2, 3) (by norm_num) (by norm_num) (1 / 100) (by norm_num)
  norm_num at hs
  exact hs

/-! ### Strict permutation adjustments -/

private noncomputable def tieThenSmaller (j : ℕ) : ℝ :=
  if j = 0 then 1 / 2 else 1 / 4

private theorem strict_count_first : strictExtremeCount tieThenSmaller (1 / 2) 1 = 0 := by
  norm_num [strictExtremeCount, tieThenSmaller, Finset.card_filter, Fin.sum_univ_one]

private theorem strict_count_second : strictExtremeCount tieThenSmaller (1 / 2) 2 = 1 := by
  simp only [strictExtremeCount, Finset.card_filter]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  norm_num [tieThenSmaller]

example : strictDirectPValue tieThenSmaller (1 / 2) 2 = 2 / 3 := by
  norm_num [strictDirectPValue, strict_count_second]

example : strictAdaptiveStop tieThenSmaller (1 / 2) 1 3 = 2 ∧
    strictAdaptivePValue tieThenSmaller (1 / 2) 1 3 = 2 / 3 := by
  have ht : strictAdaptiveStop tieThenSmaller (1 / 2) 1 3 = 2 := by
    unfold strictAdaptiveStop
    refine (Nat.find_eq_iff _).mpr ⟨Or.inl (by rw [strict_count_second]), ?_⟩
    intro j hj
    interval_cases j
    · simp [strictExtremeCount]
    · rw [strict_count_first]
      norm_num
  refine ⟨ht, ?_⟩
  norm_num [strictAdaptivePValue, ht, strict_count_second]

example : strictAdaptiveStop (fun _ => (1 / 2 : ℝ)) (1 / 2) 1 3 = 3 ∧
    strictAdaptivePValue (fun _ => (1 / 2 : ℝ)) (1 / 2) 1 3 = 1 / 4 := by
  have hz (t : ℕ) : strictExtremeCount (fun _ => (1 / 2 : ℝ)) (1 / 2) t = 0 := by
    simp [strictExtremeCount]
  have hs := (strictPermutationPValue_spec (fun _ => 1 / 2) (1 / 2) 3 1 3).2.2.2.1
  have ht : strictAdaptiveStop (fun _ => (1 / 2 : ℝ)) (1 / 2) 1 3 = 3 := by
    rcases hs with h | h
    · exact h
    · rw [hz] at h
      omega
  refine ⟨ht, ?_⟩
  norm_num [strictAdaptivePValue, ht, hz]

end DomainsTest.Biology.CisQTLBetaApproximation

end
