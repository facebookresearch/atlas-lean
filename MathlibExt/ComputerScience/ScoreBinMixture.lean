/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Event probability within a score bin as a mixture over sites

For a binary label (`true` represents `1`), a finite-range site and a finite-range score
taking values in `[0,1]`, and a positive-mass score bin, the conditional event probability
is the sum of the within-bin site weights times the site-and-bin conditional event rates.
The index contains exactly the positive-mass joint cells, so the rates are indexed only by
those cells. The measurable event, site fibres, and score supply the standard measurability
conditions. The proof expands each conditional probability with
`ProbabilityTheory.cond_apply`, cancels the joint cell masses, and partitions the bin by
the site fibres, summing only over the positive-mass cells.

## Main results

* `MathlibExt.ComputerScience.ScoreBinMixture.event_probability_eq_sum_site_weight_mul_rate`

Source: H. Pishro-Nik, *Introduction to Probability, Statistics, and Random Processes*
(2014), §1.4.2, “Law of Total Probability”, applied under the conditional law of the score bin.
https://www.probabilitycourse.com/chapter1/1_4_2_total_probability.php

Source: J. Vaicenavicius et al., *Evaluating model calibration in classification*
(2019), §3.1, equation (4), for the conditional-label interpretation of calibration.
https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.ComputerScience.ScoreBinMixture

/-- **Event probability within a score bin as a mixture over sites.** For a binary label
(`true` represents `1`), a finite-range site and a finite-range score taking values in `[0,1]`, and
a positive-mass score bin, the conditional event probability is the sum of the within-bin site
weights times the site-and-bin conditional event rates. The index `I` contains exactly the
positive-mass joint cells, so the rates `r` are indexed only by those cells. The measurable event,
site fibres, and score supply the standard measurability conditions for the law of total
probability.

Source: H. Pishro-Nik, *Introduction to Probability, Statistics, and Random Processes*
(2014), §1.4.2, “Law of Total Probability”, applied under the conditional law of the score bin.
https://www.probabilitycourse.com/chapter1/1_4_2_total_probability.php

Source: J. Vaicenavicius et al., *Evaluating model calibration in classification*
(2019), §3.1, equation (4), for the conditional-label interpretation of calibration.
https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf -/
public theorem event_probability_eq_sum_site_weight_mul_rate
    {Ω Γ : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Y : Ω → Bool) (G : Ω → Γ) (S : Ω → ℝ)
    (hY : MeasurableSet {ω | Y ω = true})
    (hG : ∀ g, MeasurableSet {ω | G ω = g}) (hS : Measurable S)
    (hGfinite : (Set.range G).Finite) (hSfinite : (Set.range S).Finite)
    (hSbounds : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 < Q {ω | S ω = s})
    (I : Finset Γ) (hI : ∀ g, g ∈ I ↔ 0 < Q {ω | G ω = g ∧ S ω = s}) :
    let w : I → ℝ := fun g => (Q[|{ω | S ω = s}]).real {ω | G ω = g.1}
    let r : I → ℝ := fun g =>
      (Q[|{ω | G ω = g.1 ∧ S ω = s}]).real {ω | Y ω = true}
    (Q[|{ω | S ω = s}]).real {ω | Y ω = true} = ∑ g : I, w g * r g := by
  simp only
  have _ := hSfinite
  have _ := hSbounds
  have _ := hs
  have hB : MeasurableSet {ω | S ω = s} := hS (measurableSet_singleton s)
  have hA : ∀ g : Γ, MeasurableSet {ω | G ω = g ∧ S ω = s} :=
    fun g => (hG g).inter hB
  have hAg_real_pos : ∀ g : Γ, g ∈ I → 0 < (Q {ω | G ω = g ∧ S ω = s}).toReal := by
    intro g hg
    have hpos : 0 < Q {ω | G ω = g ∧ S ω = s} := (hI g).mp hg
    exact ENNReal.toReal_pos (ne_of_gt hpos) (measure_lt_top Q _).ne
  have hLHS : (Q[|{ω | S ω = s}]).real {ω | Y ω = true}
      = (Q {ω | S ω = s}).toReal⁻¹ * (Q ({ω | Y ω = true} ∩ {ω | S ω = s})).toReal := by
    rw [Measure.real_def, cond_apply hB, Set.inter_comm]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hw : ∀ g : Γ, (Q[|{ω | S ω = s}]).real {ω | G ω = g}
      = (Q {ω | S ω = s}).toReal⁻¹ * (Q {ω | G ω = g ∧ S ω = s}).toReal := by
    intro g
    have hEq : ({ω | S ω = s} ∩ {ω | G ω = g}) = {ω | G ω = g ∧ S ω = s} := by
      ext ω
      simp [Set.mem_inter_iff, And.comm]
    rw [Measure.real_def, cond_apply hB, hEq]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hr : ∀ g : Γ, (Q[|{ω | G ω = g ∧ S ω = s}]).real {ω | Y ω = true}
      = (Q {ω | G ω = g ∧ S ω = s}).toReal⁻¹ *
        (Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})).toReal := by
    intro g
    rw [Measure.real_def, cond_apply (hA g), Set.inter_comm]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hprod : ∀ g : Γ, g ∈ I →
      (Q[|{ω | S ω = s}]).real {ω | G ω = g} *
        (Q[|{ω | G ω = g ∧ S ω = s}]).real {ω | Y ω = true}
      = (Q {ω | S ω = s}).toReal⁻¹ *
        (Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})).toReal := by
    intro g hg
    rw [hw g, hr g]
    have ha_ne : (Q {ω | G ω = g ∧ S ω = s}).toReal ≠ 0 :=
      ne_of_gt (hAg_real_pos g hg)
    have hcancel : (Q {ω | G ω = g ∧ S ω = s}).toReal *
        (Q {ω | G ω = g ∧ S ω = s}).toReal⁻¹ = 1 :=
      mul_inv_cancel₀ ha_ne
    calc ((Q {ω | S ω = s}).toReal⁻¹ * (Q {ω | G ω = g ∧ S ω = s}).toReal) *
          ((Q {ω | G ω = g ∧ S ω = s}).toReal⁻¹ *
            (Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})).toReal)
        = (Q {ω | S ω = s}).toReal⁻¹ *
          ((Q {ω | G ω = g ∧ S ω = s}).toReal *
            (Q {ω | G ω = g ∧ S ω = s}).toReal⁻¹) *
          (Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})).toReal := by ring
      _ = (Q {ω | S ω = s}).toReal⁻¹ *
          (Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})).toReal := by
          rw [hcancel, mul_one]
  have hUnion : (⋃ g ∈ hGfinite.toFinset,
        ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s}))
      = ({ω | Y ω = true} ∩ {ω | S ω = s}) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨g, -, hY, hG, hS⟩
      exact ⟨hY, hS⟩
    · rintro ⟨hY, hS⟩
      exact ⟨G ω, (hGfinite.mem_toFinset).mpr ⟨ω, rfl⟩, hY, rfl, hS⟩
  have hDisj : (↑hGfinite.toFinset : Set Γ).PairwiseDisjoint
      (fun g => ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})) := by
    intro g1 hg1 g2 hg2 hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ω ⟨hY1, hG1, hS1⟩ ⟨hY2, hG2, hS2⟩
    exact hne (hG1.symm.trans hG2)
  have hMeas : ∀ g ∈ hGfinite.toFinset,
      MeasurableSet ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s}) := by
    intro g hg
    exact hY.inter ((hG g).inter hB)
  have hmeas := measure_biUnion_finset (μ := Q) hDisj hMeas
  rw [hUnion] at hmeas
  have hIJ : I ⊆ hGfinite.toFinset := by
    intro g hg
    have hpos : 0 < Q {ω | G ω = g ∧ S ω = s} := (hI g).mp hg
    have hne : Q {ω | G ω = g ∧ S ω = s} ≠ 0 := ne_of_gt hpos
    have hnonempty : {ω | G ω = g ∧ S ω = s}.Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty.mp hcon, measure_empty] at hne
      exact hne rfl
    obtain ⟨ω, hω⟩ := hnonempty
    exact (hGfinite.mem_toFinset).mpr ⟨ω, hω.1⟩
  have hzero : ∀ g ∈ hGfinite.toFinset, g ∉ I →
      Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s}) = 0 := by
    intro g hg hgI
    have hnot : ¬ 0 < Q {ω | G ω = g ∧ S ω = s} := fun h => hgI ((hI g).mpr h)
    have hle : Q {ω | G ω = g ∧ S ω = s} ≤ 0 := not_lt.mp hnot
    have hzeroA : Q {ω | G ω = g ∧ S ω = s} = 0 := le_zero_iff.mp hle
    have hmono : Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})
        ≤ Q {ω | G ω = g ∧ S ω = s} :=
      measure_mono Set.inter_subset_right
    rw [hzeroA] at hmono
    exact le_zero_iff.mp hmono
  have hsumI_eq_sumJ : (∑ g ∈ I, Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s}))
      = ∑ g ∈ hGfinite.toFinset, Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s}) :=
    Finset.sum_subset hIJ hzero
  have hsumI : (∑ g ∈ I, Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s}))
      = Q ({ω | Y ω = true} ∩ {ω | S ω = s}) :=
    hsumI_eq_sumJ.trans hmeas.symm
  have hreal_sum : ((∑ g ∈ I, Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})).toReal)
      = ∑ g ∈ I, (Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})).toReal :=
    ENNReal.toReal_sum (fun g _ => (measure_lt_top Q _).ne)
  have hcoe : (∑ g : I, (Q[|{ω | S ω = s}]).real {ω | G ω = (g : Γ)} *
        (Q[|{ω | G ω = (g : Γ) ∧ S ω = s}]).real {ω | Y ω = true})
      = ∑ g ∈ I, (Q[|{ω | S ω = s}]).real {ω | G ω = g} *
        (Q[|{ω | G ω = g ∧ S ω = s}]).real {ω | Y ω = true} :=
    Finset.sum_coe_sort I (fun g =>
      (Q[|{ω | S ω = s}]).real {ω | G ω = g} *
        (Q[|{ω | G ω = g ∧ S ω = s}]).real {ω | Y ω = true})
  calc (Q[|{ω | S ω = s}]).real {ω | Y ω = true}
      = (Q {ω | S ω = s}).toReal⁻¹ * (Q ({ω | Y ω = true} ∩ {ω | S ω = s})).toReal :=
        hLHS
    _ = (Q {ω | S ω = s}).toReal⁻¹ *
        ((∑ g ∈ I, Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})).toReal) := by
        rw [← hsumI]
    _ = (Q {ω | S ω = s}).toReal⁻¹ *
        ∑ g ∈ I, (Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})).toReal := by
        rw [hreal_sum]
    _ = ∑ g ∈ I, (Q {ω | S ω = s}).toReal⁻¹ *
        (Q ({ω | Y ω = true} ∩ {ω | G ω = g ∧ S ω = s})).toReal := by
        rw [Finset.mul_sum]
    _ = ∑ g ∈ I, (Q[|{ω | S ω = s}]).real {ω | G ω = g} *
        (Q[|{ω | G ω = g ∧ S ω = s}]).real {ω | Y ω = true} := by
        apply Finset.sum_congr rfl
        intro g hg
        exact (hprod g hg).symm
    _ = ∑ g : I, (Q[|{ω | S ω = s}]).real {ω | G ω = (g : Γ)} *
        (Q[|{ω | G ω = (g : Γ) ∧ S ω = s}]).real {ω | Y ω = true} :=
        hcoe.symm

end MathlibExt.ComputerScience.ScoreBinMixture
