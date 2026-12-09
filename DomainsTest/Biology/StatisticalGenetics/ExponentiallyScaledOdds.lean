/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ExponentiallyScaledOdds

/-! Tests for exponentially scaled odds: a two-by-two finite instance with one supporting
item (posterior `3 / 4`, uncertain significance), a three-bit instance with one supporting
and one benign strong item (posterior `1 / 28`, likely benign, also checked as a positive
predictive value), a very strong instance at the `X = 2`, very-strong-odds-`350`
calibration (posterior `350 / 351`, pathogenic, with the rounded level bounds), the five
classifier values on interior points, and the benign reciprocal odds. -/

namespace DomainsTest.Biology.ExponentiallyScaledOdds

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.ExponentiallyScaledOddsWanted

private instance measC : MeasurableSpace (Fin 2 × Fin 2) := ⊤

/-- A two-by-two finite population: first coordinate pathogenic status, second coordinate
evidence presence, with joint masses `3/8, 1/8, 1/8, 3/8`. -/
private noncomputable def muC : Measure (Fin 2 × Fin 2) :=
  (3 / 8 : ENNReal) • Measure.dirac (0, 0) + (1 / 8 : ENNReal) • Measure.dirac (0, 1) +
    ((1 / 8 : ENNReal) • Measure.dirac (1, 0) + (3 / 8 : ENNReal) • Measure.dirac (1, 1))

/-- Pathogenic status: first coordinate zero. -/
private def P : Set (Fin 2 × Fin 2) := {x | x.1 = 0}

/-- The single evidence item: second coordinate zero. -/
private def E : Fin 1 → Set (Fin 2 × Fin 2) := fun _ => {x | x.2 = 0}

/-- The single item has supporting strength. -/
private def kind1 : Fin 1 → EvidenceKind := fun _ => .supporting

private lemma e38_top : (3 / 8 : ENNReal) ≠ ⊤ := by
  rw [div_eq_mul_inv]
  exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (by
    rw [ENNReal.inv_ne_top]; positivity)

private lemma e8inv_top : (8⁻¹ : ENNReal) ≠ ⊤ := by
  rw [ENNReal.inv_ne_top]; positivity

private lemma mass_univ : muC.real Set.univ = 1 := by
  simp [muC, measureReal_def]
  have g1 : (3 / 8 + 8⁻¹ : ENNReal) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨e38_top, e8inv_top⟩
  have g2 : (8⁻¹ + 3 / 8 : ENNReal) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨e8inv_top, e38_top⟩
  rw [ENNReal.toReal_add g1 g2, ENNReal.toReal_add e38_top e8inv_top,
    ENNReal.toReal_add e8inv_top e38_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma mass_P : muC.real P = 1 / 2 := by
  simp [muC, measureReal_def, P]
  rw [ENNReal.toReal_add e38_top e8inv_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma mass_PE : muC.real (P ∩ E 0) = 3 / 8 := by
  simp [muC, measureReal_def, P, E]

private lemma mass_PcE : muC.real (Pᶜ ∩ E 0) = 1 / 8 := by
  simp [muC, measureReal_def, P, E]

private lemma huniv : muC Set.univ = 1 :=
  (ENNReal.toReal_eq_one_iff _).mp (by rw [← measureReal_def]; exact mass_univ)

private instance probC : IsProbabilityMeasure muC := ⟨huniv⟩

private lemma hP : MeasurableSet P := by simp [P]

private lemma hE : ∀ i, MeasurableSet (E i) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [E]

private lemma hPcmass : muC.real Pᶜ = 1 / 2 := by
  rw [probReal_compl_eq_one_sub hP, mass_P]; norm_num

private lemma hcondP : (muC[|P]).real (E 0) = 3 / 4 := by
  have h1 : (muC[|P]).real (E 0) = (muC P).toReal⁻¹ * (muC (P ∩ E 0)).toReal := by
    rw [measureReal_def, cond_apply hP, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [h1]
  simp only [← measureReal_def]
  rw [mass_P, mass_PE]
  norm_num

private lemma hcondB : (muC[|Pᶜ]).real (E 0) = 1 / 4 := by
  have h1 : (muC[|Pᶜ]).real (E 0) = (muC Pᶜ).toReal⁻¹ * (muC (Pᶜ ∩ E 0)).toReal := by
    rw [measureReal_def, cond_apply hP.compl, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [h1]
  simp only [← measureReal_def]
  rw [hPcmass, mass_PcE]
  norm_num

private lemma hratios : ∀ i, likelihoodRatio muC P (E i)
    = evidenceOdds 3 9 81 6561 (kind1 i) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp only [likelihoodRatio]
  rw [hcondP, hcondB]
  simp only [kind1, evidenceOdds]
  norm_num

private lemma hcounts : ∀ k, (Finset.univ.filter (fun i => kind1 i = k)).card =
    evidenceCount 1 0 0 0 0 0 k := by
  intro k
  cases k <;> decide

private lemma fin1_cases : ∀ s : Finset (Fin 1), s = ∅ ∨ s = {0} := by decide

private lemma hPne : muC P ≠ 0 := by
  rintro hcon
  have h := mass_P
  rw [measureReal_def, hcon] at h
  simp at h

private lemma hPcne : muC Pᶜ ≠ 0 := by
  rintro hcon
  have h := hPcmass
  rw [measureReal_def, hcon] at h
  simp at h

private instance probCondP : IsProbabilityMeasure muC[|P] := cond_isProbabilityMeasure hPne

private instance probCondB : IsProbabilityMeasure muC[|Pᶜ] := cond_isProbabilityMeasure hPcne

private lemma hindep_P : iIndepSet E muC[|P] := by
  refine (iIndepSet_iff_meas_biInter (f := E) (μ := muC[|P]) hE).mpr ?_
  intro s
  have hcases := fin1_cases s
  rcases hcases with rfl | rfl <;> simp

private lemma hindep_B : iIndepSet E muC[|Pᶜ] := by
  refine (iIndepSet_iff_meas_biInter (f := E) (μ := muC[|Pᶜ]) hE).mpr ?_
  intro s
  have hcases := fin1_cases s
  rcases hcases with rfl | rfl <;> simp

private lemma hpositive : ∀ i, 0 < (muC[|Pᶜ]).real (E i) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [hcondB]
  norm_num

private lemma hscale : (3 : ℝ) ^ (2 : ℝ) = 9 ∧ (9 : ℝ) ^ (2 : ℝ) = 81 ∧
    (81 : ℝ) ^ (2 : ℝ) = 6561 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Real.rpow_two] <;> norm_num

/-- The two-by-two instance: one supporting item with odds `3`, prior `1 / 2`, posterior
`3 / 4`, classified as uncertain significance. -/
example : (muC[|⋂ i, E i]).real P = 3 / 4 ∧
    classify ((muC[|⋂ i, E i]).real P) = .uncertainSignificance := by
  have h := exponentially_scaled_odds muC P E kind1 (1 / 2) 2 3 9 81 6561 1 0 0 0 0 0
    hP hE mass_P (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ hscale
    hindep_P hindep_B hpositive hratios hcounts
  obtain ⟨-, hprod, -, -, -, -, -, hbayes, -, -, -, -, hunc, -⟩ := h
  have hOP : likelihoodRatio muC P (⋂ i, E i) = 3 := by
    rw [hprod, Fin.prod_univ_one, kind1, evidenceOdds]
  have hPost : (muC[|⋂ i, E i]).real P = 3 / 4 := by
    rw [hbayes, hOP]
    norm_num
  constructor
  · exact hPost
  · rw [hPost] at hunc ⊢
    exact hunc.mpr ⟨by norm_num, by norm_num⟩

/-- Posterior `0.995` is pathogenic. -/
example : classify 0.995 = .pathogenic := by
  unfold classify
  rw [ite_eq_left (by norm_num : (99 / 100 : ℝ) < 0.995)]

/-- Posterior `0.95` is likely pathogenic. -/
example : classify 0.95 = .likelyPathogenic := by
  unfold classify
  rw [ite_eq_right (by norm_num : ¬ (99 / 100 : ℝ) < 0.95),
    ite_eq_left (by norm_num : (9 / 10 : ℝ) < 0.95)]

/-- Posterior `0.5` is of uncertain significance. -/
example : classify 0.5 = .uncertainSignificance := by
  unfold classify
  rw [ite_eq_right (by norm_num : ¬ (99 / 100 : ℝ) < 0.5),
    ite_eq_right (by norm_num : ¬ (9 / 10 : ℝ) < 0.5),
    ite_eq_right (by norm_num : ¬ (0.5 : ℝ) < 1 / 1000),
    ite_eq_right (by norm_num : ¬ (0.5 : ℝ) < 1 / 10)]

/-- Posterior `0.05` is likely benign. -/
example : classify 0.05 = .likelyBenign := by
  unfold classify
  rw [ite_eq_right (by norm_num : ¬ (99 / 100 : ℝ) < 0.05),
    ite_eq_right (by norm_num : ¬ (9 / 10 : ℝ) < 0.05),
    ite_eq_right (by norm_num : ¬ (0.05 : ℝ) < 1 / 1000),
    ite_eq_left (by norm_num : (0.05 : ℝ) < 1 / 10)]

/-- Posterior `0.0005` is benign. -/
example : classify 0.0005 = .benign := by
  unfold classify
  rw [ite_eq_right (by norm_num : ¬ (99 / 100 : ℝ) < 0.0005),
    ite_eq_right (by norm_num : ¬ (9 / 10 : ℝ) < 0.0005),
    ite_eq_left (by norm_num : (0.0005 : ℝ) < 1 / 1000)]

/-- Benign supporting odds are the reciprocal of supporting odds. -/
example (O_Su O_M O_St O_VSt : ℝ) :
    evidenceOdds O_Su O_M O_St O_VSt .benignSupporting = O_Su⁻¹ := rfl

/-- Benign strong odds are the reciprocal of strong odds. -/
example (O_Su O_M O_St O_VSt : ℝ) :
    evidenceOdds O_Su O_M O_St O_VSt .benignStrong = O_St⁻¹ := rfl

private instance meas2 : MeasurableSpace (Fin 2 × Fin 2 × Fin 2) := ⊤

/-- A three-bit finite population: pathogenic status, first evidence bit and second
evidence bit, with joint masses giving first-item likelihood ratio `3` and second-item
likelihood ratio `1 / 81` under prior `1 / 2`. -/
private noncomputable def mu2 : Measure (Fin 2 × Fin 2 × Fin 2) :=
  ((1 / 240 : ENNReal) • Measure.dirac (0, 0, 0) + (89 / 240 : ENNReal) • Measure.dirac (0, 0, 1) +
    ((1 / 720 : ENNReal) • Measure.dirac (0, 1, 0) + (89 / 720 : ENNReal) • Measure.dirac (0, 1, 1))) +
    ((9 / 80 : ENNReal) • Measure.dirac (1, 0, 0) + (1 / 80 : ENNReal) • Measure.dirac (1, 0, 1) +
    ((27 / 80 : ENNReal) • Measure.dirac (1, 1, 0) + (3 / 80 : ENNReal) • Measure.dirac (1, 1, 1)))

/-- Pathogenic status: first coordinate zero. -/
private def P2 : Set (Fin 2 × Fin 2 × Fin 2) := {x | x.1 = 0}

/-- The two evidence items: second coordinate zero, then third coordinate zero. -/
private def E2 (i : Fin 2) : Set (Fin 2 × Fin 2 × Fin 2) :=
  if i = 0 then {x | x.2.1 = 0} else {x | x.2.2 = 0}

/-- The first item has supporting strength, the second is benign strong. -/
private def kind2 (i : Fin 2) : EvidenceKind :=
  if i = 0 then .supporting else .benignStrong

private lemma E2_zero : E2 0 = {x : Fin 2 × Fin 2 × Fin 2 | x.2.1 = 0} := rfl

private lemma E2_one : E2 1 = {x : Fin 2 × Fin 2 × Fin 2 | x.2.2 = 0} := rfl

private lemma k2_zero : kind2 0 = .supporting := rfl

private lemma k2_one : kind2 1 = .benignStrong := rfl

private lemma e240inv_top : (240⁻¹ : ENNReal) ≠ ⊤ := by
  rw [ENNReal.inv_ne_top]; positivity

private lemma e89240_top : (89 / 240 : ENNReal) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.ofNat_ne_top (by positivity)

private lemma e720inv_top : (720⁻¹ : ENNReal) ≠ ⊤ := by
  rw [ENNReal.inv_ne_top]; positivity

private lemma e89720_top : (89 / 720 : ENNReal) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.ofNat_ne_top (by positivity)

private lemma e980_top : (9 / 80 : ENNReal) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.ofNat_ne_top (by positivity)

private lemma e80inv_top : (80⁻¹ : ENNReal) ≠ ⊤ := by
  rw [ENNReal.inv_ne_top]; positivity

private lemma e2780_top : (27 / 80 : ENNReal) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.ofNat_ne_top (by positivity)

private lemma e380_top : (3 / 80 : ENNReal) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.ofNat_ne_top (by positivity)

private lemma g2_12_top : (240⁻¹ + 89 / 240 : ENNReal) ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨e240inv_top, e89240_top⟩

private lemma g2_34_top : (720⁻¹ + 89 / 720 : ENNReal) ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨e720inv_top, e89720_top⟩

private lemma g2_56_top : (9 / 80 + 80⁻¹ : ENNReal) ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨e980_top, e80inv_top⟩

private lemma g2_78_top : (27 / 80 + 3 / 80 : ENNReal) ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨e2780_top, e380_top⟩

private lemma g2_1234_top : (240⁻¹ + 89 / 240 + (720⁻¹ + 89 / 720) : ENNReal) ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨g2_12_top, g2_34_top⟩

private lemma g2_5678_top : (9 / 80 + 80⁻¹ + (27 / 80 + 3 / 80) : ENNReal) ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨g2_56_top, g2_78_top⟩

private lemma mass2_univ : mu2.real Set.univ = 1 := by
  simp [mu2, measureReal_def]
  rw [ENNReal.toReal_add g2_1234_top g2_5678_top, ENNReal.toReal_add g2_12_top g2_34_top,
    ENNReal.toReal_add g2_56_top g2_78_top, ENNReal.toReal_add e240inv_top e89240_top,
    ENNReal.toReal_add e720inv_top e89720_top, ENNReal.toReal_add e980_top e80inv_top,
    ENNReal.toReal_add e2780_top e380_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma mass2_P : mu2.real P2 = 1 / 2 := by
  simp [mu2, measureReal_def, P2]
  rw [ENNReal.toReal_add g2_12_top g2_34_top, ENNReal.toReal_add e240inv_top e89240_top,
    ENNReal.toReal_add e720inv_top e89720_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma mass2_PE0 : mu2.real (P2 ∩ E2 0) = 3 / 8 := by
  simp [mu2, measureReal_def, P2, E2_zero]
  rw [ENNReal.toReal_add e240inv_top e89240_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma mass2_PcE0 : mu2.real (P2ᶜ ∩ E2 0) = 1 / 8 := by
  simp [mu2, measureReal_def, P2, E2_zero]
  rw [ENNReal.toReal_add e980_top e80inv_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma mass2_PE1 : mu2.real (P2 ∩ E2 1) = 1 / 180 := by
  simp [mu2, measureReal_def, P2, E2_one]
  rw [ENNReal.toReal_add e240inv_top e720inv_top]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma mass2_PcE1 : mu2.real (P2ᶜ ∩ E2 1) = 9 / 20 := by
  simp [mu2, measureReal_def, P2, E2_one]
  rw [ENNReal.toReal_add e980_top e2780_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num

private lemma mass2_PE01 : mu2.real (P2 ∩ (E2 0 ∩ E2 1)) = 1 / 240 := by
  simp [mu2, measureReal_def, P2, E2_zero, E2_one]

private lemma mass2_PcE01 : mu2.real (P2ᶜ ∩ (E2 0 ∩ E2 1)) = 9 / 80 := by
  simp [mu2, measureReal_def, P2, E2_zero, E2_one]

private lemma huniv2 : mu2 Set.univ = 1 :=
  (ENNReal.toReal_eq_one_iff _).mp (by rw [← measureReal_def]; exact mass2_univ)

private instance prob2 : IsProbabilityMeasure mu2 := ⟨huniv2⟩

private lemma hP2 : MeasurableSet P2 := by simp [P2]

private lemma hE2 : ∀ i, MeasurableSet (E2 i) := by
  rw [Fin.forall_fin_two]
  constructor
  · simp [E2_zero]
  · simp [E2_one]

private lemma hPc2mass : mu2.real P2ᶜ = 1 / 2 := by
  rw [probReal_compl_eq_one_sub hP2, mass2_P]; norm_num

private lemma hcond2P0 : (mu2[|P2]).real (E2 0) = 3 / 4 := by
  have h1 : (mu2[|P2]).real (E2 0) = (mu2 P2).toReal⁻¹ * (mu2 (P2 ∩ E2 0)).toReal := by
    rw [measureReal_def, cond_apply hP2, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [h1]
  simp only [← measureReal_def]
  rw [mass2_P, mass2_PE0]
  norm_num

private lemma hcond2B0 : (mu2[|P2ᶜ]).real (E2 0) = 1 / 4 := by
  have h1 : (mu2[|P2ᶜ]).real (E2 0) = (mu2 P2ᶜ).toReal⁻¹ * (mu2 (P2ᶜ ∩ E2 0)).toReal := by
    rw [measureReal_def, cond_apply hP2.compl, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [h1]
  simp only [← measureReal_def]
  rw [hPc2mass, mass2_PcE0]
  norm_num

private lemma hcond2P1 : (mu2[|P2]).real (E2 1) = 1 / 90 := by
  have h1 : (mu2[|P2]).real (E2 1) = (mu2 P2).toReal⁻¹ * (mu2 (P2 ∩ E2 1)).toReal := by
    rw [measureReal_def, cond_apply hP2, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [h1]
  simp only [← measureReal_def]
  rw [mass2_P, mass2_PE1]
  norm_num

private lemma hcond2B1 : (mu2[|P2ᶜ]).real (E2 1) = 9 / 10 := by
  have h1 : (mu2[|P2ᶜ]).real (E2 1) = (mu2 P2ᶜ).toReal⁻¹ * (mu2 (P2ᶜ ∩ E2 1)).toReal := by
    rw [measureReal_def, cond_apply hP2.compl, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [h1]
  simp only [← measureReal_def]
  rw [hPc2mass, mass2_PcE1]
  norm_num

private lemma hcond2P01 : (mu2[|P2]).real (E2 0 ∩ E2 1) = 1 / 120 := by
  have h1 : (mu2[|P2]).real (E2 0 ∩ E2 1)
      = (mu2 P2).toReal⁻¹ * (mu2 (P2 ∩ (E2 0 ∩ E2 1))).toReal := by
    rw [measureReal_def, cond_apply hP2, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [h1]
  simp only [← measureReal_def]
  rw [mass2_P, mass2_PE01]
  norm_num

private lemma hcond2B01 : (mu2[|P2ᶜ]).real (E2 0 ∩ E2 1) = 9 / 40 := by
  have h1 : (mu2[|P2ᶜ]).real (E2 0 ∩ E2 1)
      = (mu2 P2ᶜ).toReal⁻¹ * (mu2 (P2ᶜ ∩ (E2 0 ∩ E2 1))).toReal := by
    rw [measureReal_def, cond_apply hP2.compl, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [h1]
  simp only [← measureReal_def]
  rw [hPc2mass, mass2_PcE01]
  norm_num

private lemma hratios2 : ∀ i, likelihoodRatio mu2 P2 (E2 i)
    = evidenceOdds 3 9 81 6561 (kind2 i) := by
  rw [Fin.forall_fin_two]
  constructor
  · simp only [likelihoodRatio]
    rw [hcond2P0, hcond2B0, k2_zero]
    simp only [evidenceOdds]
    norm_num
  · simp only [likelihoodRatio]
    rw [hcond2P1, hcond2B1, k2_one]
    simp only [evidenceOdds]
    norm_num

private lemma hcounts2 : ∀ k, (Finset.univ.filter (fun i => kind2 i = k)).card =
    evidenceCount 1 0 0 0 0 1 k := by
  intro k
  cases k <;> decide

private lemma fin2_cases : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1} := by
  decide

private lemma hP2ne : mu2 P2 ≠ 0 := by
  rintro hcon
  have h := mass2_P
  rw [measureReal_def, hcon] at h
  simp at h

private lemma hPc2ne : mu2 P2ᶜ ≠ 0 := by
  rintro hcon
  have h := hPc2mass
  rw [measureReal_def, hcon] at h
  simp at h

private instance probCond2P : IsProbabilityMeasure mu2[|P2] := cond_isProbabilityMeasure hP2ne

private instance probCond2B : IsProbabilityMeasure mu2[|P2ᶜ] := cond_isProbabilityMeasure hPc2ne

private lemma hindep2_P : iIndepSet E2 mu2[|P2] := by
  refine (iIndepSet_iff_meas_biInter (f := E2) (μ := mu2[|P2]) hE2).mpr ?_
  intro s
  have hcases := fin2_cases s
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · rw [Finset.set_biInter_insert, Finset.set_biInter_singleton,
      Finset.prod_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
      Finset.prod_singleton]
    have e01 : mu2[|P2] (E2 0 ∩ E2 1) = ENNReal.ofReal (1 / 120) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp only [← measureReal_def, hcond2P01]
    have e0 : mu2[|P2] (E2 0) = ENNReal.ofReal (3 / 4) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp only [← measureReal_def, hcond2P0]
    have e1 : mu2[|P2] (E2 1) = ENNReal.ofReal (1 / 90) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp only [← measureReal_def, hcond2P1]
    rw [e01, e0, e1, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num

private lemma hindep2_B : iIndepSet E2 mu2[|P2ᶜ] := by
  refine (iIndepSet_iff_meas_biInter (f := E2) (μ := mu2[|P2ᶜ]) hE2).mpr ?_
  intro s
  have hcases := fin2_cases s
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · rw [Finset.set_biInter_insert, Finset.set_biInter_singleton,
      Finset.prod_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
      Finset.prod_singleton]
    have e01 : mu2[|P2ᶜ] (E2 0 ∩ E2 1) = ENNReal.ofReal (9 / 40) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp only [← measureReal_def, hcond2B01]
    have e0 : mu2[|P2ᶜ] (E2 0) = ENNReal.ofReal (1 / 4) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp only [← measureReal_def, hcond2B0]
    have e1 : mu2[|P2ᶜ] (E2 1) = ENNReal.ofReal (9 / 10) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp only [← measureReal_def, hcond2B1]
    rw [e01, e0, e1, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num

private lemma hpositive2 : ∀ i, 0 < (mu2[|P2ᶜ]).real (E2 i) := by
  rw [Fin.forall_fin_two]
  constructor
  · rw [hcond2B0]
    norm_num
  · rw [hcond2B1]
    norm_num

/-- The three-bit instance: a supporting item with odds `3` and a benign strong item
with odds `1 / 81`, prior `1 / 2`, combined odds `1 / 27`, posterior `1 / 28`,
classified as likely benign. -/
example : likelihoodRatio mu2 P2 (E2 1) = 1 / 81 ∧
    0 < likelihoodRatio mu2 P2 (E2 1) ∧ likelihoodRatio mu2 P2 (E2 1) < 1 ∧
    likelihoodRatio mu2 P2 (⋂ i, E2 i) = 1 / 27 ∧
    likelihoodRatio mu2 P2 (⋂ i, E2 i) = (6561 : ℝ) ^ ((-3 / 8 : ℝ)) ∧
    (mu2[|⋂ i, E2 i]).real P2 = 1 / 28 ∧
    classify ((mu2[|⋂ i, E2 i]).real P2) = .likelyBenign := by
  have h := exponentially_scaled_odds mu2 P2 E2 kind2 (1 / 2) 2 3 9 81 6561 1 0 0 0 0 1
    hP2 hE2 mass2_P (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ hscale
    hindep2_P hindep2_B hpositive2 hratios2 hcounts2
  obtain ⟨hbenign, hprod2, hexp2, -, -, -, -, hbayes2, -, -, hclben, -, -, -⟩ := h
  have hr1 : likelihoodRatio mu2 P2 (E2 1) = 1 / 81 := by
    have h1 := hratios2 1
    rw [k2_one] at h1
    simp only [evidenceOdds] at h1
    rw [h1]
    norm_num
  have hben1 := hbenign 1 (Or.inr k2_one)
  have hOP27 : likelihoodRatio mu2 P2 (⋂ i, E2 i) = 1 / 27 := by
    rw [hprod2, Fin.prod_univ_two, k2_zero, k2_one]
    simp only [evidenceOdds]
    norm_num
  have hOPexp : likelihoodRatio mu2 P2 (⋂ i, E2 i) = (6561 : ℝ) ^ ((-3 / 8 : ℝ)) := by
    rw [hexp2]
    congr 1
    push_cast
    norm_num
  have hPost28 : (mu2[|⋂ i, E2 i]).real P2 = 1 / 28 := by
    rw [hbayes2, hOP27]
    norm_num
  refine ⟨hr1, hben1.1, hben1.2, hOP27, hOPexp, hPost28, ?_⟩
  rw [hPost28] at hclben ⊢
  exact hclben.mpr ⟨by norm_num, by norm_num⟩

private lemma hunion2 : (⋂ i, E2 i) = E2 0 ∩ E2 1 := by
  ext x
  simp [Fin.forall_fin_two]

private lemma hse2 : (mu2[|P2]).real (⋂ i, E2 i) = 1 / 120 := by
  rw [hunion2]
  exact hcond2P01

private lemma hsf2 : (mu2[|P2ᶜ]).real (⋂ i, E2 i) = 9 / 40 := by
  rw [hunion2]
  exact hcond2B01

/-- The three-bit instance has positive combined odds and posterior below one, and its
posterior is the positive predictive value at sensitivity `1 / 120` and specificity
`1 - 9 / 40`. -/
example : 0 < likelihoodRatio mu2 P2 (⋂ i, E2 i) ∧ 0 < (mu2[|⋂ i, E2 i]).real P2 ∧
    (mu2[|⋂ i, E2 i]).real P2 < 1 ∧ (mu2[|⋂ i, E2 i]).real P2 =
    MathlibExt.Biology.Diagnostics.BinaryObservation.ppv (1 / 2, 1 / 120, 1 - 9 / 40) := by
  have h := exponentially_scaled_odds mu2 P2 E2 kind2 (1 / 2) 2 3 9 81 6561 1 0 0 0 0 1
    hP2 hE2 mass2_P (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ hscale
    hindep2_P hindep2_B hpositive2 hratios2 hcounts2
  obtain ⟨-, -, -, hopos, hpostpos, hpostlt, hppv, -, -, -, -, -, -, -⟩ := h
  have hppv2 : (mu2[|⋂ i, E2 i]).real P2 =
      MathlibExt.Biology.Diagnostics.BinaryObservation.ppv (1 / 2, 1 / 120, 1 - 9 / 40) := by
    rw [hse2, hsf2] at hppv
    exact hppv
  exact ⟨hopos, hpostpos, hpostlt, hppv2⟩

private instance measV : MeasurableSpace (Fin 2 × Fin 2) := ⊤

/-- A two-by-two finite population for the `X = 2`, very-strong-odds-`350` calibration:
joint masses giving a very strong item with likelihood ratio `350` under prior `1 / 2`. -/
private noncomputable def muV : Measure (Fin 2 × Fin 2) :=
  (175 / 351 : ENNReal) • Measure.dirac (0, 0) + (1 / 702 : ENNReal) • Measure.dirac (0, 1) +
    ((1 / 702 : ENNReal) • Measure.dirac (1, 0) + (175 / 351 : ENNReal) • Measure.dirac (1, 1))

/-- Pathogenic status: first coordinate zero. -/
private def PV : Set (Fin 2 × Fin 2) := {x | x.1 = 0}

/-- The single evidence item: second coordinate zero. -/
private def EV : Fin 1 → Set (Fin 2 × Fin 2) := fun _ => {x | x.2 = 0}

/-- The single item has very strong strength. -/
private def kindV : Fin 1 → EvidenceKind := fun _ => .veryStrong

private lemma e175351_top : (175 / 351 : ENNReal) ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.ofNat_ne_top (by positivity)

private lemma e702inv_top : (702⁻¹ : ENNReal) ≠ ⊤ := by
  rw [ENNReal.inv_ne_top]; positivity

private lemma massV_univ : muV.real Set.univ = 1 := by
  simp [muV, measureReal_def]
  have g1 : (175 / 351 + 702⁻¹ : ENNReal) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨e175351_top, e702inv_top⟩
  have g2 : (702⁻¹ + 175 / 351 : ENNReal) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨e702inv_top, e175351_top⟩
  rw [ENNReal.toReal_add g1 g2, ENNReal.toReal_add e175351_top e702inv_top,
    ENNReal.toReal_add e702inv_top e175351_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma massV_P : muV.real PV = 1 / 2 := by
  simp [muV, measureReal_def, PV]
  rw [ENNReal.toReal_add e175351_top e702inv_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private lemma massV_PE : muV.real (PV ∩ EV 0) = 175 / 351 := by
  simp [muV, measureReal_def, PV, EV]

private lemma massV_PcE : muV.real (PVᶜ ∩ EV 0) = 1 / 702 := by
  simp [muV, measureReal_def, PV, EV]

private lemma hunivV : muV Set.univ = 1 :=
  (ENNReal.toReal_eq_one_iff _).mp (by rw [← measureReal_def]; exact massV_univ)

private instance probV : IsProbabilityMeasure muV := ⟨hunivV⟩

private lemma hPV : MeasurableSet PV := by simp [PV]

private lemma hEV : ∀ i, MeasurableSet (EV i) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [EV]

private lemma hPcVmass : muV.real PVᶜ = 1 / 2 := by
  rw [probReal_compl_eq_one_sub hPV, massV_P]; norm_num

private lemma hcondVP : (muV[|PV]).real (EV 0) = 350 / 351 := by
  have h1 : (muV[|PV]).real (EV 0) = (muV PV).toReal⁻¹ * (muV (PV ∩ EV 0)).toReal := by
    rw [measureReal_def, cond_apply hPV, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [h1]
  simp only [← measureReal_def]
  rw [massV_P, massV_PE]
  norm_num

private lemma hcondVB : (muV[|PVᶜ]).real (EV 0) = 1 / 351 := by
  have h1 : (muV[|PVᶜ]).real (EV 0) = (muV PVᶜ).toReal⁻¹ * (muV (PVᶜ ∩ EV 0)).toReal := by
    rw [measureReal_def, cond_apply hPV.compl, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [h1]
  simp only [← measureReal_def]
  rw [hPcVmass, massV_PcE]
  norm_num

private lemma hratiosV : ∀ i, likelihoodRatio muV PV (EV i)
    = evidenceOdds ((350 : ℝ) ^ (1 / 8 : ℝ)) ((350 : ℝ) ^ (1 / 4 : ℝ))
      ((350 : ℝ) ^ (1 / 2 : ℝ)) 350 (kindV i) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp only [likelihoodRatio]
  rw [hcondVP, hcondVB]
  simp only [kindV, evidenceOdds]
  norm_num

private lemma hcountsV : ∀ k, (Finset.univ.filter (fun i => kindV i = k)).card =
    evidenceCount 0 0 0 1 0 0 k := by
  intro k
  cases k <;> decide

private lemma hPVne : muV PV ≠ 0 := by
  rintro hcon
  have h := massV_P
  rw [measureReal_def, hcon] at h
  simp at h

private lemma hPcVne : muV PVᶜ ≠ 0 := by
  rintro hcon
  have h := hPcVmass
  rw [measureReal_def, hcon] at h
  simp at h

private instance probCondVP : IsProbabilityMeasure muV[|PV] := cond_isProbabilityMeasure hPVne

private instance probCondVB : IsProbabilityMeasure muV[|PVᶜ] := cond_isProbabilityMeasure hPcVne

private lemma hindepV_P : iIndepSet EV muV[|PV] := by
  refine (iIndepSet_iff_meas_biInter (f := EV) (μ := muV[|PV]) hEV).mpr ?_
  intro s
  have hcases := fin1_cases s
  rcases hcases with rfl | rfl <;> simp

private lemma hindepV_B : iIndepSet EV muV[|PVᶜ] := by
  refine (iIndepSet_iff_meas_biInter (f := EV) (μ := muV[|PVᶜ]) hEV).mpr ?_
  intro s
  have hcases := fin1_cases s
  rcases hcases with rfl | rfl <;> simp

private lemma hpositiveV : ∀ i, 0 < (muV[|PVᶜ]).real (EV i) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [hcondVB]
  norm_num

private lemma hscaleV : ((350 : ℝ) ^ (1 / 8 : ℝ)) ^ (2 : ℝ) = (350 : ℝ) ^ (1 / 4 : ℝ) ∧
    ((350 : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) = (350 : ℝ) ^ (1 / 2 : ℝ) ∧
    ((350 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = 350 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_mul (by norm_num), show (1 / 8 : ℝ) * 2 = 1 / 4 by norm_num]
  · rw [← Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
  · rw [← Real.rpow_mul (by norm_num), show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]

private lemma hpathV : 1 < (350 : ℝ) ^ (1 / 8 : ℝ) ∧ 1 < (350 : ℝ) ^ (1 / 4 : ℝ) ∧
    1 < (350 : ℝ) ^ (1 / 2 : ℝ) ∧ 1 < (350 : ℝ) := by
  have lt8 : (1 : ℝ) < (350 : ℝ) ^ (1 / 8 : ℝ) := by
    have h := Real.rpow_lt_rpow zero_le_one (show (1 : ℝ) < 350 by norm_num)
      (show (0 : ℝ) < 1 / 8 by norm_num)
    rwa [Real.one_rpow] at h
  have lt4 : (1 : ℝ) < (350 : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_lt_rpow zero_le_one (show (1 : ℝ) < 350 by norm_num)
      (show (0 : ℝ) < 1 / 4 by norm_num)
    rwa [Real.one_rpow] at h
  have lt2 : (1 : ℝ) < (350 : ℝ) ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_lt_rpow zero_le_one (show (1 : ℝ) < 350 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)
    rwa [Real.one_rpow] at h
  exact ⟨lt8, lt4, lt2, by norm_num⟩

/-- The calibration instance: one very strong item with odds `350` at `X = 2`, prior
`1 / 2`, posterior `350 / 351`, classified as pathogenic, with the rounded level bounds. -/
example : |(350 : ℝ) ^ (1 / 8 : ℝ) - 2.08| < 0.005 ∧
    |(350 : ℝ) ^ (1 / 4 : ℝ) - 4.33| < 0.005 ∧
    |(350 : ℝ) ^ (1 / 2 : ℝ) - 18.7| < 0.05 ∧ (muV[|⋂ i, EV i]).real PV = 350 / 351 ∧
    classify ((muV[|⋂ i, EV i]).real PV) = .pathogenic := by
  have h := exponentially_scaled_odds muV PV EV kindV (1 / 2) 2 ((350 : ℝ) ^ (1 / 8 : ℝ))
    ((350 : ℝ) ^ (1 / 4 : ℝ)) ((350 : ℝ) ^ (1 / 2 : ℝ)) 350 0 0 0 1 0 0
    hPV hEV massV_P (by norm_num) (by norm_num) (by norm_num)
    hpathV hscaleV hindepV_P hindepV_B hpositiveV hratiosV hcountsV
  obtain ⟨-, hprodV, -, -, -, -, -, hbayesV, hcpath, -, -, -, -, hcalib⟩ := h
  have hOP350 : likelihoodRatio muV PV (⋂ i, EV i) = 350 := by
    rw [hprodV, Fin.prod_univ_one, kindV, evidenceOdds]
  have hPost : (muV[|⋂ i, EV i]).real PV = 350 / 351 := by
    rw [hbayesV, hOP350]
    norm_num
  have hc := hcalib rfl rfl
  obtain ⟨-, -, -, hbSu, hbM, hbSt⟩ := hc
  refine ⟨hbSu, hbM, hbSt, hPost, ?_⟩
  rw [hPost] at hcpath ⊢
  exact hcpath.mpr (by norm_num)

end DomainsTest.Biology.ExponentiallyScaledOdds
