/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.DeNovoRescueProcess
public import Domains.Biology.PopulationGenetics.MulticopyPlasmidGenerations

/-!
# Evolutionary rescue on two-copy versus single-copy plasmids

This module proves `two_copy_vs_single_copy_rescue`: for one and two plasmid copies per cell,
it compares the establishment probabilities of a single mutant copy and the resulting
probabilities of evolutionary rescue, without and with a dosage effect.

The establishment probabilities are computed from the generation laws: the product of a
vector over the cells of a population is a generating functional, and one generation acts on
it by the offspring generating function. The extinction probabilities after `g` generations
then follow explicit quadratic recursions, whose limits are the smallest roots of the
backward equations. The rescue probability is computed from the Poisson law of the counting
process of successful lineages.

## References

* M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy Plasmids",
  Genetics 215 (2020), 847–868, https://doi.org/10.1534/genetics.119.303012.
-/

@[expose] public section

namespace WantedExt.Biology.TwoCopyVsSingleCopyRescueWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

section Establishment

open MulticopyPlasmidEstablishmentWanted Filter Topology
open scoped ENNReal

/-- The product of `s` over the cells of a population. -/
private noncomputable def gf (s : ℕ → ℝ≥0∞) (l : Population) : ℝ≥0∞ := (l.map s).prod

/-- The offspring generating function of a type-`i` cell. -/
private noncomputable def gfStep (n : ℕ) (birth death : ℕ → ℝ) (s : ℕ → ℝ≥0∞) (i : ℕ) :
    ℝ≥0∞ :=
  ∫⁻ c, gf s c ∂offspringLaw n birth death i

private lemma measurable_pop {β : Type*} [MeasurableSpace β] (f : Population → β) :
    Measurable f :=
  fun _ _ => MeasurableSpace.measurableSet_top

private lemma gf_append (s : ℕ → ℝ≥0∞) (a b : Population) :
    gf s (a ++ b) = gf s a * gf s b := by
  simp [gf]

private lemma lintegral_next (n : ℕ) (birth death : ℕ → ℝ) (s : ℕ → ℝ≥0∞) (l : Population) :
    ∫⁻ c, gf s c ∂nextGenerationLaw n birth death l = gf (gfStep n birth death s) l := by
  induction l with
  | nil => simp [nextGenerationLaw, gf, lintegral_dirac' _ (measurable_pop _)]
  | cons i rest ih =>
    rw [nextGenerationLaw, Measure.lintegral_bind (measurable_pop _).aemeasurable
      (measurable_pop _).aemeasurable]
    have h : ∀ children : Population,
        ∫⁻ x, gf s x ∂Measure.map (fun d => children ++ d) (nextGenerationLaw n birth death rest) =
          gf s children * gf (gfStep n birth death s) rest := by
      intro children
      rw [lintegral_map (measurable_pop _) (measurable_pop _)]
      simp_rw [gf_append]
      rw [lintegral_const_mul _ (measurable_pop _), ih]
    simp_rw [h]
    rw [lintegral_mul_const _ (measurable_pop _)]
    simp [gf, gfStep]

private lemma lintegral_generation (n : ℕ) (birth death : ℕ → ℝ) (g : ℕ) :
    ∀ (s : ℕ → ℝ≥0∞) (founders : Population),
      ∫⁻ c, gf s c ∂generationLaw n birth death g founders =
        gf ((gfStep n birth death)^[g] s) (founders.filter fun i => 0 < i) := by
  induction g with
  | zero =>
    intro s founders
    simp [generationLaw, lintegral_dirac' _ (measurable_pop _)]
  | succ g ih =>
    intro s founders
    rw [generationLaw, Measure.lintegral_bind (measurable_pop _).aemeasurable
      (measurable_pop _).aemeasurable]
    simp_rw [lintegral_next]
    rw [ih, Function.iterate_succ_apply]

private lemma generation_empty (n : ℕ) (birth death : ℕ → ℝ) (g : ℕ) :
    generationLaw n birth death g [1] {[]} = ((gfStep n birth death)^[g] 0) 1 := by
  have h := lintegral_generation n birth death g 0 [1]
  have hind : (fun c => gf 0 c) = Set.indicator {[]} 1 := by
    funext c
    cases c <;> simp [gf]
  rw [hind, lintegral_indicator_one (MeasurableSpace.measurableSet_top)] at h
  simpa [gf] using h

private lemma generation_univ (n : ℕ) (birth death : ℕ → ℝ) (g : ℕ) :
    generationLaw n birth death g [1] univ = ((gfStep n birth death)^[g] 1) 1 := by
  have h := lintegral_generation n birth death g 1 [1]
  have hone : (fun c => gf 1 c) = fun _ => 1 := by
    funext c
    induction c with
    | nil => rfl
    | cons a l ih =>
      simp only [gf, List.map_cons, List.prod_cons, Pi.one_apply, one_mul] at ih ⊢
      exact ih
  rw [hone, lintegral_one] at h
  simpa [gf] using h

private lemma gfStep_eq (n : ℕ) (birth death : ℕ → ℝ) (s : ℕ → ℝ≥0∞) {i : ℕ} (hi : i ≠ 0)
    (hbd : birth i + death i ≠ 0) :
    gfStep n birth death s i = ENNReal.ofReal (death i / (birth i + death i)) +
      ENNReal.ofReal (birth i / (birth i + death i)) *
        ∫⁻ a, gf s ([(daughterTypes n i a).1, (daughterTypes n i a).2].filter fun k => 0 < k)
          ∂Measure.uniformOfFinset
            (Finset.univ.powersetCard n : Finset (Finset (Fin (2 * n)))) := by
  rw [gfStep, offspringLaw, ite_eq_right hi, ite_eq_right hbd, lintegral_add_measure,
    lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ (measurable_pop _), daughterLaw,
    lintegral_map (measurable_pop _) Measurable.of_discrete,
    lintegral_map Measurable.of_discrete Measurable.of_discrete]
  simp [gf]

private lemma lintegral_uniform {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (S : Finset α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂Measure.uniformOfFinset S = (S.card : ℝ≥0∞)⁻¹ * ∑ a ∈ S, f a := by
  rw [Measure.uniformOfFinset, lintegral_finsetSum_measure]
  simp [lintegral_smul_measure, Finset.mul_sum]

private lemma sum_comp_eq {α β : Type*} (S : Finset α) (f : α → β) (h : β → ℝ≥0∞)
    (m : Multiset β) (hm : S.val.map f = m) : ∑ a ∈ S, h (f a) = (m.map h).sum := by
  rw [Finset.sum_eq_multiset_sum, ← hm, Multiset.map_map]
  rfl

private lemma gfStep_one_one (birth death : ℕ → ℝ) (s : ℕ → ℝ≥0∞)
    (hbd : birth 1 + death 1 ≠ 0) :
    gfStep 1 birth death s 1 = ENNReal.ofReal (death 1 / (birth 1 + death 1)) +
      ENNReal.ofReal (birth 1 / (birth 1 + death 1)) * (s 1 * s 1) := by
  rw [gfStep_eq 1 birth death s one_ne_zero hbd, lintegral_uniform,
    sum_comp_eq _ (daughterTypes 1 1) (fun p => gf s ([p.1, p.2].filter fun k => 0 < k))
      {(1, 1), (1, 1)} (by decide),
    show (Finset.univ.powersetCard 1 : Finset (Finset (Fin (2 * 1)))).card = 2 by decide]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  simp only [gf, List.filter]
  norm_num
  congr 1
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private lemma gfStep_two_two (birth death : ℕ → ℝ) (s : ℕ → ℝ≥0∞)
    (hbd : birth 2 + death 2 ≠ 0) :
    gfStep 2 birth death s 2 = ENNReal.ofReal (death 2 / (birth 2 + death 2)) +
      ENNReal.ofReal (birth 2 / (birth 2 + death 2)) * (s 2 * s 2) := by
  rw [gfStep_eq 2 birth death s two_ne_zero hbd, lintegral_uniform,
    sum_comp_eq _ (daughterTypes 2 2) (fun p => gf s ([p.1, p.2].filter fun k => 0 < k))
      {(2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2)} (by decide),
    show (Finset.univ.powersetCard 2 : Finset (Finset (Fin (2 * 2)))).card = 6 by decide]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  simp only [gf, List.filter]
  norm_num
  congr 1
  rw [show s 2 * s 2 + (s 2 * s 2 + (s 2 * s 2 + (s 2 * s 2 + (s 2 * s 2 + s 2 * s 2)))) =
    6 * (s 2 * s 2) by ring, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]

private lemma gfStep_two_one (birth death : ℕ → ℝ) (s : ℕ → ℝ≥0∞)
    (hbd : birth 1 + death 1 ≠ 0) :
    gfStep 2 birth death s 1 = ENNReal.ofReal (death 1 / (birth 1 + death 1)) +
      ENNReal.ofReal (birth 1 / (birth 1 + death 1)) *
        (6⁻¹ * (s 2 + s 2 + 4 * (s 1 * s 1))) := by
  rw [gfStep_eq 2 birth death s one_ne_zero hbd, lintegral_uniform,
    sum_comp_eq _ (daughterTypes 2 1) (fun p => gf s ([p.1, p.2].filter fun k => 0 < k))
      {(2, 0), (0, 2), (1, 1), (1, 1), (1, 1), (1, 1)} (by decide),
    show (Finset.univ.powersetCard 2 : Finset (Finset (Fin (2 * 2)))).card = 6 by decide]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  simp only [gf, List.filter]
  norm_num
  ring

/-- Extinction probabilities after `g` generations for the single-type recursion. -/
private noncomputable def seqOne (b d : ℝ) : ℕ → ℝ
  | 0 => 0
  | g + 1 => d / (b + d) + b / (b + d) * (seqOne b d g * seqOne b d g)

/-- Extinction probabilities after `g` generations of a one-copy cell when two copies are
carried. -/
private noncomputable def seqTwo (b1 d1 b2 d2 : ℝ) : ℕ → ℝ
  | 0 => 0
  | g + 1 => d1 / (b1 + d1) + b1 / (b1 + d1) *
      (6⁻¹ * (seqOne b2 d2 g + seqOne b2 d2 g + 4 * (seqTwo b1 d1 b2 d2 g * seqTwo b1 d1 b2 d2 g)))

private lemma tendsto_seqOne {b d : ℝ} (hd : 0 < d) (hdb : d < b) :
    Monotone (seqOne b d) ∧ (∀ g, 0 ≤ seqOne b d g ∧ seqOne b d g ≤ d / b) ∧
      Tendsto (seqOne b d) atTop (𝓝 (d / b)) := by
  have hb : 0 < b := hd.trans hdb
  have hbd : 0 < b + d := by linarith
  have hα : 0 ≤ d / (b + d) := div_nonneg hd.le hbd.le
  have hβ : 0 ≤ b / (b + d) := div_nonneg hb.le hbd.le
  have hfix : d / (b + d) + b / (b + d) * (d / b * (d / b)) = d / b := by
    field_simp
  have hbound : ∀ g, 0 ≤ seqOne b d g ∧ seqOne b d g ≤ d / b := by
    intro g
    induction g with
    | zero => exact ⟨le_rfl, div_nonneg hd.le hb.le⟩
    | succ g ih =>
      have hsq : seqOne b d g * seqOne b d g ≤ d / b * (d / b) :=
        mul_self_le_mul_self ih.1 ih.2
      refine ⟨?_, ?_⟩
      · rw [seqOne]
        exact add_nonneg hα (mul_nonneg hβ (mul_self_nonneg _))
      · rw [seqOne, ← hfix]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hsq hβ) _
  have hmono : Monotone (seqOne b d) := by
    refine monotone_nat_of_le_succ fun g => ?_
    induction g with
    | zero => exact (hbound 1).1
    | succ g ih =>
      rw [seqOne.eq_2 b d g, seqOne.eq_2 b d (g + 1)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_self_le_mul_self (hbound g).1 ih) hβ) _
  refine ⟨hmono, hbound, ?_⟩
  have hbdd : BddAbove (range (seqOne b d)) := ⟨d / b, by
    rintro _ ⟨g, rfl⟩
    exact (hbound g).2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ g, seqOne b d g with hL
  have hLle : L ≤ d / b := ciSup_le fun g => (hbound g).2
  have h1 : Tendsto (fun g => seqOne b d (g + 1)) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun g => seqOne b d (g + 1)) atTop
      (𝓝 (d / (b + d) + b / (b + d) * (L * L))) := by
    simp only [seqOne]
    exact ((hlim.mul hlim).const_mul _).const_add _
  have hfixL := tendsto_nhds_unique h1 h2
  have hq : (b + d) * L = d + b * (L * L) := by
    calc (b + d) * L = (b + d) * (d / (b + d) + b / (b + d) * (L * L)) :=
          congrArg ((b + d) * ·) hfixL
      _ = d + b * (L * L) := by field_simp
  have hfac : (L - 1) * (b * L - d) = 0 := by linear_combination (-1) * hq
  have hL1 : L - 1 ≠ 0 := by
    have : d / b < 1 := (div_lt_one hb).2 hdb
    linarith
  have hbL : b * L = d := by
    have := (mul_eq_zero.1 hfac).resolve_left hL1
    linarith
  have : L = d / b := by
    field_simp
    linarith
  rw [← this]
  exact hlim

private lemma tendsto_seqTwo {b1 d1 b2 d2 : ℝ} (hb1 : 0 < b1) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hdb2 : d2 < b2) :
    ∃ L : ℝ, Monotone (seqTwo b1 d1 b2 d2) ∧ (∀ g, 0 ≤ seqTwo b1 d1 b2 d2 g) ∧
      Tendsto (seqTwo b1 d1 b2 d2) atTop (𝓝 L) ∧ 0 ≤ L ∧ L < 1 ∧
      2 * L ^ 2 - 3 * (1 + d1 / b1) * L + 3 * (d1 / b1) + d2 / b2 = 0 ∧
      1 < 3 * (1 + d1 / b1) / 2 - L := by
  obtain ⟨hymono, hybound, hylim⟩ := tendsto_seqOne hd2 hdb2
  have hb2 : 0 < b2 := hd2.trans hdb2
  have hr1 : d2 / b2 < 1 := (div_lt_one hb2).2 hdb2
  have hbd : 0 < b1 + d1 := by linarith
  have hα : 0 ≤ d1 / (b1 + d1) := div_nonneg hd1.le hbd.le
  have hβ : 0 ≤ b1 / (b1 + d1) := div_nonneg hb1.le hbd.le
  have hsum : d1 / (b1 + d1) + b1 / (b1 + d1) = 1 := by
    field_simp
    ring
  set x := seqTwo b1 d1 b2 d2 with hx
  set y := seqOne b2 d2 with hy
  have hbound : ∀ g, 0 ≤ x g ∧ x g ≤ 1 := by
    intro g
    induction g with
    | zero => exact ⟨le_rfl, zero_le_one⟩
    | succ g ih =>
      have hyg := hybound g
      have hsq : x g * x g ≤ 1 := by nlinarith [ih.1, ih.2]
      have hin : 6⁻¹ * (y g + y g + 4 * (x g * x g)) ≤ 1 := by linarith
      have hin0 : 0 ≤ 6⁻¹ * (y g + y g + 4 * (x g * x g)) := by
        have := mul_self_nonneg (x g)
        linarith
      refine ⟨?_, ?_⟩
      · rw [hx, seqTwo]
        exact add_nonneg hα (mul_nonneg hβ hin0)
      · rw [hx, seqTwo]
        calc d1 / (b1 + d1) + b1 / (b1 + d1) *
              (6⁻¹ * (seqOne b2 d2 g + seqOne b2 d2 g + 4 * (x g * x g)))
            ≤ d1 / (b1 + d1) + b1 / (b1 + d1) * 1 :=
              add_le_add_right (mul_le_mul_of_nonneg_left hin hβ) _
          _ = 1 := by rw [mul_one, hsum]
  have hmono : Monotone x := by
    refine monotone_nat_of_le_succ fun g => ?_
    induction g with
    | zero => exact (hbound 1).1
    | succ g ih =>
      have hsq : x g * x g ≤ x (g + 1) * x (g + 1) := mul_self_le_mul_self (hbound g).1 ih
      have hyy : y g ≤ y (g + 1) := hymono (Nat.le_succ g)
      have hin : 6⁻¹ * (y g + y g + 4 * (x g * x g)) ≤
          6⁻¹ * (y (g + 1) + y (g + 1) + 4 * (x (g + 1) * x (g + 1))) := by linarith
      rw [hx, seqTwo.eq_2 b1 d1 b2 d2 g, seqTwo.eq_2 b1 d1 b2 d2 (g + 1)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hin hβ) _
  have hbdd : BddAbove (range x) := ⟨1, by
    rintro _ ⟨g, rfl⟩
    exact (hbound g).2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ g, x g with hL
  have hL1 : L ≤ 1 := ciSup_le fun g => (hbound g).2
  have hL0 : 0 ≤ L := le_ciSup_of_le hbdd 0 (hbound 0).1
  have h1 : Tendsto (fun g => x (g + 1)) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun g => x (g + 1)) atTop
      (𝓝 (d1 / (b1 + d1) + b1 / (b1 + d1) *
        (6⁻¹ * (d2 / b2 + d2 / b2 + 4 * (L * L))))) := by
    simp only [hx, seqTwo]
    exact ((((hylim.add hylim).add ((hlim.mul hlim).const_mul 4)).const_mul _).const_mul
      _).const_add _
  have hfixL := tendsto_nhds_unique h1 h2
  have hq : (b1 + d1) * L = d1 + b1 * (6⁻¹ * (d2 / b2 + d2 / b2 + 4 * (L * L))) := by
    calc (b1 + d1) * L = (b1 + d1) * (d1 / (b1 + d1) + b1 / (b1 + d1) *
          (6⁻¹ * (d2 / b2 + d2 / b2 + 4 * (L * L)))) := congrArg ((b1 + d1) * ·) hfixL
      _ = d1 + b1 * (6⁻¹ * (d2 / b2 + d2 / b2 + 4 * (L * L))) := by field_simp
  have hquad : 2 * L ^ 2 - 3 * (1 + d1 / b1) * L + 3 * (d1 / b1) + d2 / b2 = 0 := by
    have e : 2 * L ^ 2 - 3 * (1 + d1 / b1) * L + 3 * (d1 / b1) + d2 / b2 =
        (2 * b1 * L ^ 2 - 3 * (b1 + d1) * L + 3 * d1 + b1 * (d2 / b2)) / b1 := by
      field_simp
    rw [e, div_eq_zero_iff]
    left
    linear_combination (-3) * hq
  have hkey : 2 * (1 - L) * (1 - (3 * (1 + d1 / b1) / 2 - L)) = d2 / b2 - 1 := by
    linear_combination (-1) * hquad
  have hLlt : L < 1 := by
    rcases hL1.lt_or_eq with h | h
    · exact h
    · rw [h] at hkey
      linarith
  refine ⟨L, hmono, fun g => (hbound g).1, hlim, hL0, hLlt, hquad, ?_⟩
  nlinarith

private lemma toReal_iInf_ofReal {x : ℕ → ℝ} {L : ℝ} (hmono : Monotone x)
    (hlim : Tendsto x atTop (𝓝 L)) (hL : L ≤ 1) :
    (⨅ g, ENNReal.ofReal (1 - x g)).toReal = 1 - L := by
  have h1 : Tendsto (fun g => ENNReal.ofReal (1 - x g)) atTop
      (𝓝 (⨅ g, ENNReal.ofReal (1 - x g))) :=
    tendsto_atTop_iInf fun a b hab => ENNReal.ofReal_le_ofReal (by linarith [hmono hab])
  have h2 : Tendsto (fun g => ENNReal.ofReal (1 - x g)) atTop (𝓝 (ENNReal.ofReal (1 - L))) :=
    ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hlim)
  rw [tendsto_nhds_unique h1 h2, ENNReal.toReal_ofReal (by linarith)]

private lemma establishmentProb_of_seq {n : ℕ} {birth death : ℕ → ℝ} {x : ℕ → ℝ} {L : ℝ}
    (hmass : ∀ g, ((gfStep n birth death)^[g] 1) 1 = 1)
    (hext : ∀ g, ((gfStep n birth death)^[g] 0) 1 = ENNReal.ofReal (x g))
    (hx0 : ∀ g, 0 ≤ x g) (hmono : Monotone x) (hlim : Tendsto x atTop (𝓝 L)) (hL : L ≤ 1) :
    establishmentProb n birth death = 1 - L := by
  have hg : ∀ g, generationLaw n birth death g [1] {cells | cells ≠ []} =
      ENNReal.ofReal (1 - x g) := by
    intro g
    have hc : {cells : Population | cells ≠ []} = {[]}ᶜ := by
      ext c
      simp
    rw [hc, measure_compl MeasurableSpace.measurableSet_top
      (by rw [generation_empty, hext]; exact ENNReal.ofReal_ne_top),
      generation_univ, hmass, generation_empty, hext, ENNReal.ofReal_sub _ (hx0 g),
      ENNReal.ofReal_one]
  rw [establishmentProb]
  simp_rw [hg]
  exact toReal_iInf_ofReal hmono hlim hL

private lemma ofReal_quad {α β y : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hy : 0 ≤ y) :
    ENNReal.ofReal α + ENNReal.ofReal β * (ENNReal.ofReal y * ENNReal.ofReal y) =
      ENNReal.ofReal (α + β * (y * y)) := by
  rw [← ENNReal.ofReal_mul hy, ← ENNReal.ofReal_mul hβ,
    ← ENNReal.ofReal_add hα (mul_nonneg hβ (mul_self_nonneg y))]

private lemma ofReal_quad₂ {α β x y : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal α + ENNReal.ofReal β *
        (6⁻¹ * (ENNReal.ofReal y + ENNReal.ofReal y + 4 * (ENNReal.ofReal x * ENNReal.ofReal x))) =
      ENNReal.ofReal (α + β * (6⁻¹ * (y + y + 4 * (x * x)))) := by
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
  have h6 : (6⁻¹ : ℝ≥0∞) = ENNReal.ofReal 6⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hxx : 0 ≤ x * x := mul_self_nonneg x
  rw [h4, h6, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add hy hy, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hβ,
    ← ENNReal.ofReal_add hα (by positivity)]

private lemma establishment_one {birth death : ℕ → ℝ} (hd : 0 < death 1)
    (hdb : death 1 < birth 1) :
    establishmentProb 1 birth death = 1 - death 1 / birth 1 := by
  have hb : 0 < birth 1 := hd.trans hdb
  have hbd : birth 1 + death 1 ≠ 0 := by linarith
  have hα : 0 ≤ death 1 / (birth 1 + death 1) := div_nonneg hd.le (by linarith)
  have hβ : 0 ≤ birth 1 / (birth 1 + death 1) := div_nonneg hb.le (by linarith)
  have hsum : death 1 / (birth 1 + death 1) + birth 1 / (birth 1 + death 1) = 1 := by
    field_simp
    ring
  obtain ⟨hmono, hbound, hlim⟩ := tendsto_seqOne hd hdb
  refine establishmentProb_of_seq (x := seqOne (birth 1) (death 1)) ?_ ?_
    (fun g => (hbound g).1) hmono hlim ((div_le_one hb).2 hdb.le)
  · intro g
    induction g with
    | zero => rfl
    | succ g ih =>
      rw [Function.iterate_succ_apply', gfStep_one_one _ _ _ hbd, ih, mul_one, mul_one,
        ← ENNReal.ofReal_add hα hβ, hsum, ENNReal.ofReal_one]
  · intro g
    induction g with
    | zero => simp [seqOne]
    | succ g ih =>
      rw [Function.iterate_succ_apply', gfStep_one_one _ _ _ hbd, ih, seqOne,
        ofReal_quad hα hβ (hbound g).1]

private lemma establishment_two {birth death : ℕ → ℝ} (hb1 : 0 < birth 1) (hd1 : 0 < death 1)
    (hd2 : 0 < death 2) (hdb2 : death 2 < birth 2) :
    ∃ L : ℝ, establishmentProb 2 birth death = 1 - L ∧ 0 ≤ L ∧ L < 1 ∧
      2 * L ^ 2 - 3 * (1 + death 1 / birth 1) * L + 3 * (death 1 / birth 1) +
        death 2 / birth 2 = 0 ∧
      1 < 3 * (1 + death 1 / birth 1) / 2 - L := by
  obtain ⟨L, hmono, hx0, hlim, hL0, hL1, hquad, hL'⟩ :=
    tendsto_seqTwo (b2 := birth 2) hb1 hd1 hd2 hdb2
  obtain ⟨-, hybound, -⟩ := tendsto_seqOne hd2 hdb2
  have hb2 : 0 < birth 2 := hd2.trans hdb2
  have hbd1 : birth 1 + death 1 ≠ 0 := by linarith
  have hbd2 : birth 2 + death 2 ≠ 0 := by linarith
  have hα1 : 0 ≤ death 1 / (birth 1 + death 1) := div_nonneg hd1.le (by linarith)
  have hβ1 : 0 ≤ birth 1 / (birth 1 + death 1) := div_nonneg hb1.le (by linarith)
  have hα2 : 0 ≤ death 2 / (birth 2 + death 2) := div_nonneg hd2.le (by linarith)
  have hβ2 : 0 ≤ birth 2 / (birth 2 + death 2) := div_nonneg hb2.le (by linarith)
  have hsum1 : death 1 / (birth 1 + death 1) + birth 1 / (birth 1 + death 1) = 1 := by
    field_simp
    ring
  have hsum2 : death 2 / (birth 2 + death 2) + birth 2 / (birth 2 + death 2) = 1 := by
    field_simp
    ring
  have hmass : ∀ g, ((gfStep 2 birth death)^[g] 1) 1 = 1 ∧
      ((gfStep 2 birth death)^[g] 1) 2 = 1 := by
    intro g
    induction g with
    | zero => exact ⟨rfl, rfl⟩
    | succ g ih =>
      rw [Function.iterate_succ_apply', gfStep_two_one _ _ _ hbd1,
        gfStep_two_two _ _ _ hbd2, ih.1, ih.2]
      constructor
      · rw [show (6⁻¹ : ℝ≥0∞) * (1 + 1 + 4 * (1 * 1)) = 1 by
          rw [show (1 : ℝ≥0∞) + 1 + 4 * (1 * 1) = 6 by norm_num]
          exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top,
          mul_one, ← ENNReal.ofReal_add hα1 hβ1, hsum1, ENNReal.ofReal_one]
      · rw [mul_one, mul_one, ← ENNReal.ofReal_add hα2 hβ2, hsum2, ENNReal.ofReal_one]
  have hext : ∀ g, ((gfStep 2 birth death)^[g] 0) 1 =
      ENNReal.ofReal (seqTwo (birth 1) (death 1) (birth 2) (death 2) g) ∧
      ((gfStep 2 birth death)^[g] 0) 2 = ENNReal.ofReal (seqOne (birth 2) (death 2) g) := by
    intro g
    induction g with
    | zero => exact ⟨by simp [seqTwo], by simp [seqOne]⟩
    | succ g ih =>
      rw [Function.iterate_succ_apply', gfStep_two_one _ _ _ hbd1,
        gfStep_two_two _ _ _ hbd2, ih.1, ih.2, seqTwo, seqOne]
      exact ⟨ofReal_quad₂ hα1 hβ1 (hx0 g) (hybound g).1, ofReal_quad hα2 hβ2 (hybound g).1⟩
  exact ⟨L, establishmentProb_of_seq (fun g => (hmass g).1) (fun g => (hext g).1) hx0 hmono hlim
    hL1.le, hL0, hL1, hquad, hL'⟩

private lemma root_sign {a r L z : ℝ} (hL : 2 * L ^ 2 - 3 * (1 + a) * L + 3 * a + r = 0)
    (hL' : 1 < 3 * (1 + a) / 2 - L) (hz : z ≤ 1) :
    (z < L ↔ 0 < 2 * z ^ 2 - 3 * (1 + a) * z + 3 * a + r) ∧
      (L < z ↔ 2 * z ^ 2 - 3 * (1 + a) * z + 3 * a + r < 0) := by
  have e : 2 * z ^ 2 - 3 * (1 + a) * z + 3 * a + r =
      2 * (z - L) * (z - (3 * (1 + a) / 2 - L)) := by
    linear_combination hL
  have hneg : z - (3 * (1 + a) / 2 - L) < 0 := by linarith
  rw [e]
  constructor
  · constructor
    · intro h
      nlinarith
    · intro h
      by_contra h'
      nlinarith
  · constructor
    · intro h
      nlinarith
    · intro h
      by_contra h'
      nlinarith

private lemma noDosage_est {r a L : ℝ} (hr1 : r < 1)
    (hq : 2 * L ^ 2 - 3 * (1 + a) * L + 3 * a + r = 0) (hL' : 1 < 3 * (1 + a) / 2 - L) :
    1 - r > 1 - L ↔ a > 2 / 3 * r := by
  have h := (root_sign hq hL' hr1.le).1
  have e : 2 * r ^ 2 - 3 * (1 + a) * r + 3 * a + r = (1 - r) * (3 * a - 2 * r) := by ring
  rw [e, mul_pos_iff_of_pos_left (sub_pos.2 hr1)] at h
  constructor
  · intro h1
    have := h.1 (by linarith)
    linarith
  · intro h1
    have := h.2 (by linarith)
    linarith

private lemma noDosage_rescue {r a L : ℝ} (hr1 : r < 1)
    (hq : 2 * L ^ 2 - 3 * (1 + a) * L + 3 * a + r = 0) (hL' : 1 < 3 * (1 + a) / 2 - L) :
    1 - r < 2 * (1 - L) ↔ 3 * a < r + 2 := by
  have h := (root_sign hq hL' (z := (1 + r) / 2) (by linarith)).2
  have e : 2 * ((1 + r) / 2) ^ 2 - 3 * (1 + a) * ((1 + r) / 2) + 3 * a + r =
      (1 - r) * (3 * a - r - 2) / 2 := by ring
  rw [e] at h
  constructor
  · intro h1
    have h2 := h.1 (by linarith)
    by_contra hc
    have : 0 ≤ (1 - r) * (3 * a - r - 2) / 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  · intro h1
    have h2 : (1 - r) * (3 * a - r - 2) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have := h.2 (by linarith)
    linarith

private lemma dosage_est {r a L : ℝ} (ha1 : a < 1)
    (hq : 2 * L ^ 2 - 3 * (1 + a) * L + 3 * a + r = 0) (hL' : 1 < 3 * (1 + a) / 2 - L) :
    1 - L > 1 - a ↔ r < a ^ 2 := by
  have h := (root_sign hq hL' ha1.le).2
  have e : 2 * a ^ 2 - 3 * (1 + a) * a + 3 * a + r = r - a ^ 2 := by ring
  rw [e] at h
  constructor
  · intro h1
    have := h.1 (by linarith)
    linarith
  · intro h1
    have := h.2 (by linarith)
    linarith

private lemma dosage_rescue {r a L : ℝ} (hra : r ≤ a) (ha1 : a < 1)
    (hq : 2 * L ^ 2 - 3 * (1 + a) * L + 3 * a + r = 0) (hL' : 1 < 3 * (1 + a) / 2 - L) :
    1 - a < 2 * (1 - L) := by
  have h := (root_sign hq hL' (z := (1 + a) / 2) (by linarith)).2
  have e : 2 * ((1 + a) / 2) ^ 2 - 3 * (1 + a) * ((1 + a) / 2) + 3 * a + r =
      r - (a ^ 2 - a + 1) := by ring
  rw [e] at h
  have hsq : 0 < (a - 1) ^ 2 := by
    have : a - 1 ≠ 0 := by linarith
    positivity
  have := h.2 (by nlinarith)
  linarith

private lemma ratio_iff {lH mH lh mh : ℝ} (hlH : 0 < lH) (hmH : 0 < mH) (hlh : 0 < lh)
    (hmh : 0 < mh) :
    3 * (mh / lh) < mH / lH + 2 ↔ lh / mh > 3 * (lH / mH) / (1 + 2 * (lH / mH)) := by
  have e1 : 3 * (mh / lh) = 3 * mh / lh := by ring
  have e2 : mH / lH + 2 = (mH + 2 * lH) / lH := by field_simp
  have e3 : 3 * (lH / mH) / (1 + 2 * (lH / mH)) = 3 * lH / (mH + 2 * lH) := by
    field_simp
  rw [e1, e2, e3, gt_iff_lt, div_lt_div_iff₀ hlh hlH, div_lt_div_iff₀ (by positivity) hmh]
  constructor <;> intro h <;> linarith

private lemma alpha_iff {s α : ℝ} (hs : 0 < s) :
    (1 + α * s) / 1 > 3 * ((1 + s) / 1) / (1 + 2 * ((1 + s) / 1)) ↔ 1 / (3 + 2 * s) < α := by
  have key : (1 + α * s) / 1 - 3 * ((1 + s) / 1) / (1 + 2 * ((1 + s) / 1)) =
      s * (α - 1 / (3 + 2 * s)) := by
    field_simp
    ring
  rw [gt_iff_lt, ← sub_pos, key, mul_pos_iff_of_pos_left hs, sub_pos]

end Establishment

section Rescue

open DeNovoEvolutionaryRescueWanted Filter Topology

private lemma integral_intensity {Nbar lambda0 mu0 ν pEst : ℝ} (hd : lambda0 < mu0) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ x in Ioc (0 : ℝ) t, successfulLineageIntensity Nbar lambda0 mu0 ν pEst x =
      ν * lambda0 * Nbar / (mu0 - lambda0) * pEst * (1 - Real.exp (-(mu0 - lambda0) * t)) := by
  have hc : mu0 - lambda0 ≠ 0 := sub_ne_zero.2 hd.ne'
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x =>
      -(ν * lambda0 * Nbar / (mu0 - lambda0) * pEst) * Real.exp (-(mu0 - lambda0) * x))]
  · simp only [mul_zero, Real.exp_zero]
    ring
  · intro x _
    have := (((hasDerivAt_id' x).const_mul (-(mu0 - lambda0))).exp).const_mul
      (-(ν * lambda0 * Nbar / (mu0 - lambda0) * pEst))
    convert this using 1
    unfold successfulLineageIntensity
    field_simp
  · apply Continuous.intervalIntegrable
    unfold successfulLineageIntensity
    fun_prop

private lemma rescue_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {C : ℝ≥0 → Ω → ℕ} {Nbar lambda0 mu0 ν pEst : ℝ} (hd : lambda0 < mu0)
    (hK : 0 ≤ ν * lambda0 * Nbar / (mu0 - lambda0) * pEst)
    (h : IsRescueProcess P C Nbar lambda0 mu0 ν pEst) :
    rescueProbability P C = 1 - Real.exp (-(ν * lambda0 * Nbar / (mu0 - lambda0) * pEst)) := by
  obtain ⟨h0, hmono, -, hlaw⟩ := h
  set K := ν * lambda0 * Nbar / (mu0 - lambda0) * pEst with hKdef
  have hc : 0 < mu0 - lambda0 := sub_pos.2 hd
  have hk : ∀ k : ℕ, P {ω | ∃ j ≤ k, 0 < C (j : ℝ≥0) ω} =
      ENNReal.ofReal (1 - Real.exp (-(K * (1 - Real.exp (-(mu0 - lambda0) * k))))) := by
    intro k
    have hl := hlaw 0 (k : ℝ≥0) zero_le
    have hI : ∫ x in Ioc ((0 : ℝ≥0) : ℝ) ((k : ℝ≥0) : ℝ),
        successfulLineageIntensity Nbar lambda0 mu0 ν pEst x =
          K * (1 - Real.exp (-(mu0 - lambda0) * k)) := by
      rw [NNReal.coe_zero, NNReal.coe_natCast, integral_intensity hd (Nat.cast_nonneg k)]
    have hexp : Real.exp (-(mu0 - lambda0) * k) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (mu0 - lambda0) * k := mul_nonneg hc.le (Nat.cast_nonneg k)
      linarith
    have hInn : 0 ≤ K * (1 - Real.exp (-(mu0 - lambda0) * k)) :=
      mul_nonneg hK (by linarith)
    rw [hI] at hl
    have hae : {ω | ∃ j ≤ k, 0 < C (j : ℝ≥0) ω} =ᵐ[P]
        (fun ω => C (k : ℝ≥0) ω - C 0 ω) ⁻¹' ({0}ᶜ : Set ℕ) := by
      filter_upwards [h0, hmono] with ω hω0 hωm
      rw [Set.mem_preimage, hω0, Nat.sub_zero, Set.mem_compl_singleton_iff]
      constructor
      · rintro ⟨j, hj, hpos⟩
        exact (hpos.trans_le (hωm (Nat.cast_le.2 hj))).ne'
      · intro hne
        exact ⟨k, le_rfl, Nat.pos_of_ne_zero hne⟩
    rw [measure_congr hae, ← Measure.map_apply_of_aemeasurable hl.aemeasurable
      (measurableSet_singleton 0).compl, hl.map_eq, prob_compl_eq_one_sub
      (measurableSet_singleton 0), poissonMeasure_singleton, Real.coe_toNNReal _ hInn,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    simp
  have hU : {ω | ∃ k : ℕ, 0 < C (k : ℝ≥0) ω} = ⋃ k : ℕ, {ω | ∃ j ≤ k, 0 < C (j : ℝ≥0) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, k, le_rfl, hk⟩
    · rintro ⟨k, j, -, hj⟩
      exact ⟨j, hj⟩
  have hmonoB : Monotone fun k : ℕ => {ω | ∃ j ≤ k, 0 < C (j : ℝ≥0) ω} :=
    fun a b hab ω ⟨j, hj, h⟩ => ⟨j, hj.trans hab, h⟩
  have h1 := tendsto_measure_iUnion_atTop (μ := P) hmonoB
  rw [← hU] at h1
  have hexp0 : Tendsto (fun k : ℕ => Real.exp (-(mu0 - lambda0) * k)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ => (mu0 - lambda0) * (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr fun k => ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  have h2 : Tendsto (fun k : ℕ =>
      ENNReal.ofReal (1 - Real.exp (-(K * (1 - Real.exp (-(mu0 - lambda0) * k))))))
      atTop (𝓝 (ENNReal.ofReal (1 - Real.exp (-(K * (1 - 0)))))) := by
    apply ENNReal.tendsto_ofReal
    apply Tendsto.const_sub
    apply (Real.continuous_exp.tendsto _).comp
    exact ((tendsto_const_nhds.sub hexp0).const_mul K).neg
  have h3 : P {ω | ∃ k : ℕ, 0 < C (k : ℝ≥0) ω} =
      ENNReal.ofReal (1 - Real.exp (-(K * (1 - 0)))) := by
    refine tendsto_nhds_unique h1 ?_
    simpa only [Function.comp_def, hk] using h2
  have hle : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [rescueProbability, measureReal_def, h3, ENNReal.toReal_ofReal] <;> simp [hle]

end Rescue

/-- **Evolutionary rescue on two-copy versus single-copy plasmids.** Compare one-copy
(`n = 1`) and two-copy (`n = 2`) plasmids under deterministic wild-type decline
(`lambda0 < mu0`, shared across copy numbers: no plasmid cost), first-order mutation
(`ν = u * n`) and copy-dependent establishment probabilities `establishmentProb` feeding
the rescue model `IsRescueProcess` / `rescueProbability`.

*No dosage effect:* mutant homozygotes have the same rates `lambdaHom`, `muHom` for both
copy numbers, with `muHom < lambdaHom`, and the two-copy heterozygote has rates
`lambdaHet`, `muHet`. Heterozygotes no fitter than homozygotes in the birth–death ratio
(`lambdaHet / muHet ≤ lambdaHom / muHom`) gives `p_est(1) > p_est(2)`; more generally this
holds iff `muHet / lambdaHet > 2 / 3 * (muHom / lambdaHom)`. Rescue is likelier with two
copies iff `lambdaHet / muHet > 3 * R / (1 + 2 * R)` with `R = lambdaHom / muHom`, which
for `muHom = muHet = 1`, `lambdaHom = 1 + s`, `lambdaHet = 1 + α * s` reads
`1 / (3 + 2 * s) < α`.
*Dosage effect:* rates depend only on the number of mutant copies: a cell with one mutant
copy has rates `lambda1`, `mu1` for both copy numbers, with `mu1 < lambda1`, and the
two-copy cell with two mutant copies has rates `lambda2`, `mu2`, with `lambda1 ≤ lambda2`
and `mu2 ≤ mu1`. Then `p_est(2) > p_est(1)` iff `lambda2 / mu2 > (lambda1 / mu1) ^ 2`, and
rescue is always likelier with two copies.

Positive death rates, a positive heterozygote division rate (`0 < lambdaHet`) and the
`[0, 1]`-membership of the establishment probabilities are the source's standard
conditions needed to write the ratio forms and to feed the rescue model. Strict positivity
of `u`, `lambda0`, `Nbar` and `u * 2 ≤ 1` are the nondegenerate source regime of the
rescue comparison.

Source: M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy
Plasmids", Genetics 215 (2020), 847–868, section "Analytical solutions for one and two
plasmid copies per cell", Equations 6, 7, 9 and 10,
https://doi.org/10.1534/genetics.119.303012. -/
public theorem two_copy_vs_single_copy_rescue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Nbar lambda0 mu0 u : ℝ)
    (hNbar : 0 < Nbar) (hlambda0 : 0 < lambda0) (hdecline : lambda0 < mu0)
    (hu : 0 < u) (hu2 : u * 2 ≤ 1) :
    (∀ (lambdaHom muHom lambdaHet muHet : ℝ)
      (birthS deathS birthD deathD : ℕ → ℝ) (p : ℕ → ℝ) (C₁ C₂ : ℝ≥0 → Ω → ℕ),
      muHom < lambdaHom →
      0 < muHom → 0 < muHet → 0 < lambdaHet →
      (∀ i ≤ 1, 0 ≤ birthS i) → (∀ i ≤ 1, 0 ≤ deathS i) →
      (∀ i ≤ 2, 0 ≤ birthD i) → (∀ i ≤ 2, 0 ≤ deathD i) →
      birthS 0 = lambda0 → deathS 0 = mu0 →
      birthS 1 = lambdaHom → deathS 1 = muHom →
      birthD 0 = lambda0 → deathD 0 = mu0 →
      birthD 1 = lambdaHet → deathD 1 = muHet →
      birthD 2 = lambdaHom → deathD 2 = muHom →
      p 1 = MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birthS deathS →
      p 2 = MulticopyPlasmidEstablishmentWanted.establishmentProb 2 birthD deathD →
      p 1 ∈ Icc 0 1 → p 2 ∈ Icc 0 1 →
      DeNovoEvolutionaryRescueWanted.IsRescueProcess P C₁ Nbar lambda0 mu0 (u * 1) (p 1) →
      DeNovoEvolutionaryRescueWanted.IsRescueProcess P C₂ Nbar lambda0 mu0 (u * 2) (p 2) →
      (MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birthS deathS >
          MulticopyPlasmidEstablishmentWanted.establishmentProb 2 birthD deathD ↔
        muHet / lambdaHet > 2 / 3 * (muHom / lambdaHom)) ∧
      (lambdaHet / muHet ≤ lambdaHom / muHom →
        MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birthS deathS >
          MulticopyPlasmidEstablishmentWanted.establishmentProb 2 birthD deathD) ∧
      (DeNovoEvolutionaryRescueWanted.rescueProbability P C₂ >
          DeNovoEvolutionaryRescueWanted.rescueProbability P C₁ ↔
        lambdaHet / muHet > 3 * (lambdaHom / muHom) / (1 + 2 * (lambdaHom / muHom))) ∧
      (∀ s α : ℝ, muHom = 1 → muHet = 1 → lambdaHom = 1 + s → lambdaHet = 1 + α * s →
        (DeNovoEvolutionaryRescueWanted.rescueProbability P C₂ >
          DeNovoEvolutionaryRescueWanted.rescueProbability P C₁ ↔
          1 / (3 + 2 * s) < α))) ∧
    ∀ (lambda1 mu1 lambda2 mu2 : ℝ)
      (birth1 death1 birth2 death2 : ℕ → ℝ) (q : ℕ → ℝ) (D₁ D₂ : ℝ≥0 → Ω → ℕ),
      mu1 < lambda1 →
      0 < mu1 → 0 < mu2 →
      lambda1 ≤ lambda2 → mu2 ≤ mu1 →
      (∀ i ≤ 1, 0 ≤ birth1 i) → (∀ i ≤ 1, 0 ≤ death1 i) →
      (∀ i ≤ 2, 0 ≤ birth2 i) → (∀ i ≤ 2, 0 ≤ death2 i) →
      birth1 0 = lambda0 → death1 0 = mu0 →
      birth1 1 = lambda1 → death1 1 = mu1 →
      birth2 0 = lambda0 → death2 0 = mu0 →
      birth2 1 = lambda1 → death2 1 = mu1 →
      birth2 2 = lambda2 → death2 2 = mu2 →
      q 1 = MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birth1 death1 →
      q 2 = MulticopyPlasmidEstablishmentWanted.establishmentProb 2 birth2 death2 →
      q 1 ∈ Icc 0 1 → q 2 ∈ Icc 0 1 →
      DeNovoEvolutionaryRescueWanted.IsRescueProcess P D₁ Nbar lambda0 mu0 (u * 1) (q 1) →
      DeNovoEvolutionaryRescueWanted.IsRescueProcess P D₂ Nbar lambda0 mu0 (u * 2) (q 2) →
      (MulticopyPlasmidEstablishmentWanted.establishmentProb 2 birth2 death2 >
          MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birth1 death1 ↔
        lambda2 / mu2 > (lambda1 / mu1) ^ 2) ∧
      DeNovoEvolutionaryRescueWanted.rescueProbability P D₂ >
        DeNovoEvolutionaryRescueWanted.rescueProbability P D₁
    := by
  -- The bound `u * 2 ≤ 1` keeps `u * n` a probability; the comparison itself does not use it.
  have _ := hu2
  have hc : 0 < mu0 - lambda0 := sub_pos.2 hdecline
  have hK : 0 < lambda0 * Nbar / (mu0 - lambda0) := div_pos (mul_pos hlambda0 hNbar) hc
  have hcmp : ∀ {C C' : ℝ≥0 → Ω → ℕ} {p1 p2 : ℝ}, p1 ∈ Icc (0 : ℝ) 1 → p2 ∈ Icc (0 : ℝ) 1 →
      DeNovoEvolutionaryRescueWanted.IsRescueProcess P C Nbar lambda0 mu0 (u * 1) p1 →
      DeNovoEvolutionaryRescueWanted.IsRescueProcess P C' Nbar lambda0 mu0 (u * 2) p2 →
      (DeNovoEvolutionaryRescueWanted.rescueProbability P C' >
        DeNovoEvolutionaryRescueWanted.rescueProbability P C ↔ p1 < 2 * p2) := by
    intro C C' p1 p2 hp1 hp2 h1 h2
    have e1 : u * 1 * lambda0 * Nbar / (mu0 - lambda0) * p1 =
        u * (lambda0 * Nbar / (mu0 - lambda0)) * p1 := by ring
    have e2 : u * 2 * lambda0 * Nbar / (mu0 - lambda0) * p2 =
        u * (lambda0 * Nbar / (mu0 - lambda0)) * (2 * p2) := by ring
    have huK : 0 < u * (lambda0 * Nbar / (mu0 - lambda0)) := mul_pos hu hK
    rw [rescue_eq hdecline (by rw [e1]; exact mul_nonneg huK.le hp1.1) h1,
      rescue_eq hdecline (by rw [e2]; exact mul_nonneg huK.le (by linarith [hp2.1])) h2,
      gt_iff_lt, sub_lt_sub_iff_left, Real.exp_lt_exp, neg_lt_neg_iff, e1, e2]
    exact ⟨fun h => lt_of_mul_lt_mul_left h huK.le, fun h => mul_lt_mul_of_pos_left h huK⟩
  refine ⟨?_, ?_⟩
  · intro lambdaHom muHom lambdaHet muHet birthS deathS birthD deathD p C₁ C₂ hHom hmuHom hmuHet
      hlambdaHet _ _ _ _ _ _ hbS1 hdS1 _ _ hbD1 hdD1 hbD2 hdD2 hp1 hp2 hp1I hp2I hC₁ hC₂
    have hlH : 0 < lambdaHom := hmuHom.trans hHom
    have hE1 : MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birthS deathS =
        1 - muHom / lambdaHom := by
      rw [establishment_one (by rw [hdS1]; exact hmuHom) (by rw [hdS1, hbS1]; exact hHom),
        hdS1, hbS1]
    obtain ⟨L, hE2, -, -, hq, hL'⟩ := establishment_two (birth := birthD) (death := deathD)
      (by rw [hbD1]; exact hlambdaHet) (by rw [hdD1]; exact hmuHet) (by rw [hdD2]; exact hmuHom)
      (by rw [hdD2, hbD2]; exact hHom)
    rw [hbD1, hdD1, hbD2, hdD2] at hq
    rw [hbD1, hdD1] at hL'
    have hr0 : 0 < muHom / lambdaHom := div_pos hmuHom hlH
    have hr1 : muHom / lambdaHom < 1 := (div_lt_one hlH).2 hHom
    have hA : MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birthS deathS >
        MulticopyPlasmidEstablishmentWanted.establishmentProb 2 birthD deathD ↔
        muHet / lambdaHet > 2 / 3 * (muHom / lambdaHom) := by
      rw [hE1, hE2]
      exact noDosage_est hr1 hq hL'
    have hC : DeNovoEvolutionaryRescueWanted.rescueProbability P C₂ >
        DeNovoEvolutionaryRescueWanted.rescueProbability P C₁ ↔
        lambdaHet / muHet > 3 * (lambdaHom / muHom) / (1 + 2 * (lambdaHom / muHom)) := by
      rw [hcmp hp1I hp2I hC₁ hC₂, hp1, hp2, hE1, hE2, noDosage_rescue hr1 hq hL']
      exact ratio_iff hlH hmuHom hlambdaHet hmuHet
    refine ⟨hA, fun h => hA.2 ?_, hC, ?_⟩
    · have h' := inv_anti₀ (div_pos hlambdaHet hmuHet) h
      rw [inv_div, inv_div] at h'
      linarith
    · intro s α hmH hmh hlH' hlh
      rw [hC, hmH, hmh, hlH', hlh]
      rw [hmH, hlH'] at hHom
      exact alpha_iff (by linarith)
  · intro lambda1 mu1 lambda2 mu2 birth1 death1 birth2 death2 q D₁ D₂ h1 hmu1 hmu2 hl12 hm21
      _ _ _ _ _ _ hb11 hd11 _ _ hb21 hd21 hb22 hd22 hq1 hq2 hq1I hq2I hD₁ hD₂
    have hl1 : 0 < lambda1 := hmu1.trans h1
    have hl2 : 0 < lambda2 := hl1.trans_le hl12
    have h2 : mu2 < lambda2 := by linarith
    have hE1 : MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birth1 death1 =
        1 - mu1 / lambda1 := by
      rw [establishment_one (by rw [hd11]; exact hmu1) (by rw [hd11, hb11]; exact h1),
        hd11, hb11]
    obtain ⟨L, hE2, -, -, hq, hL'⟩ := establishment_two (birth := birth2) (death := death2)
      (by rw [hb21]; exact hl1) (by rw [hd21]; exact hmu1) (by rw [hd22]; exact hmu2)
      (by rw [hd22, hb22]; exact h2)
    rw [hb21, hd21, hb22, hd22] at hq
    rw [hb21, hd21] at hL'
    have ha1 : mu1 / lambda1 < 1 := (div_lt_one hl1).2 h1
    have hra : mu2 / lambda2 ≤ mu1 / lambda1 := div_le_div₀ hmu1.le hm21 hl1 hl12
    refine ⟨?_, ?_⟩
    · rw [hE1, hE2, dosage_est ha1 hq hL', ← inv_div lambda2 mu2, ← inv_div lambda1 mu1, inv_pow,
        gt_iff_lt, inv_lt_inv₀ (div_pos hl2 hmu2) (pow_pos (div_pos hl1 hmu1) 2)]
    · rw [hcmp hq1I hq2I hD₁ hD₂, hq1, hq2, hE1, hE2]
      exact dosage_rescue hra ha1 hq hL'

end WantedExt.Biology.TwoCopyVsSingleCopyRescueWanted
