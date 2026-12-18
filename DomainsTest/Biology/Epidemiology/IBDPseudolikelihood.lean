/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.IBDPseudolikelihood

/-! Tests for two chromosomes with endpoint, interior and unseen-count cases. -/

open MeasureTheory ProbabilityTheory
open scoped unitInterval BigOperators
open WantedExt.Biology.IBDPseudolikelihoodWanted

namespace DomainsTest.Biology.Epidemiology.IBDPseudolikelihood

private def u0 : unitInterval := ⟨(0 : ℝ), by simp only [unitInterval, Set.mem_Icc]; norm_num⟩

private noncomputable def uHalf : unitInterval :=
  ⟨((1 / 2 : ℝ)), by simp only [unitInterval, Set.mem_Icc]; norm_num⟩

private def u1 : unitInterval := ⟨(1 : ℝ), by simp only [unitInterval, Set.mem_Icc]; norm_num⟩

private noncomputable def testFit : FittingRules where
  betaFit _ := ⟨1, 1, one_pos, one_pos⟩
  kernelFit _ _ _ := 1
  kernel_nonneg _ _ _ := zero_le_one
  kernel_integrable _ _ := by
    apply MeasureTheory.integrableOn_const
    · simp [Real.volume_Ioo]
    · simp
  kernel_mass _ _ := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    rw [MeasureTheory.measureReal_def, Real.volume_Ioo]
    norm_num

private noncomputable def obsHalf : IBDFeatures 2 := ⟨uHalf, fun _ => uHalf, fun _ => 0⟩

private noncomputable def obs0 : IBDFeatures 2 := ⟨uHalf, fun _ => u0, fun _ => 0⟩

private noncomputable def obs1 : IBDFeatures 2 := ⟨uHalf, fun _ => u1, fun _ => 0⟩

private noncomputable def simsMixed : Bool → List (IBDFeatures 2)
  | false => [obs0, obsHalf]
  | true => [obsHalf]

private theorem total_pos : 0 < totalComponent testFit [obsHalf] uHalf := by
  unfold totalComponent
  simp only [testFit, uHalf]
  apply betaPDFReal_pos <;> norm_num

private theorem count_seen (i : Fin 2) :
    countComponent [obsHalf] i 0 = 2 / 3 := by
  simp only [countComponent, countCategory, seenCounts, obsHalf]
  norm_num

private theorem count_unseen (i : Fin 2) :
    countComponent [obsHalf] i 5 = 1 / 3 := by
  simp only [countComponent, countCategory, seenCounts, obsHalf]
  norm_num

private theorem count_mixed (i : Fin 2) :
    countComponent [obs0, obsHalf] i 0 = 3 / 4 := by
  simp only [countComponent, countCategory, seenCounts, obs0, obsHalf]
  norm_num

private theorem longest_zero (i : Fin 2) :
    longestComponent testFit [obs0] i u0 = 1 := by
  simp only [longestComponent, endpointMass, obs0, u0]
  norm_num

private theorem longest_one (i : Fin 2) :
    longestComponent testFit [obs1] i u1 = 1 := by
  simp only [longestComponent, endpointMass, obs1, u1]
  norm_num

private theorem longest_interior (i : Fin 2) :
    longestComponent testFit [obsHalf] i uHalf = 1 := by
  have h0 : (0 : ℝ) < ((uHalf : unitInterval) : ℝ) := by
    show (0 : ℝ) < 1 / 2
    norm_num
  have h1 : ((uHalf : unitInterval) : ℝ) < 1 := by
    show (1 / 2 : ℝ) < 1
    norm_num
  have hne0 : ((uHalf : unitInterval) : ℝ) ≠ 0 := ne_of_gt h0
  have hne1 : ((uHalf : unitInterval) : ℝ) ≠ 1 := ne_of_lt h1
  have hpos : (0 : unitInterval) < uHalf := unitInterval.coe_pos.mp h0
  have hlt : uHalf < (1 : unitInterval) := unitInterval.coe_lt_one.mp h1
  have hdec0 : decide ((0 : unitInterval) < uHalf) = true := decide_eq_true hpos
  have hdec1 : decide (uHalf < (1 : unitInterval)) = true := decide_eq_true hlt
  simp [longestComponent, interiorSamples, interiorKDE, obsHalf, testFit, hdec0, hdec1, hne0,
    hne1]

private theorem longest_mixed (i : Fin 2) :
    longestComponent testFit [obs0, obsHalf] i uHalf = 1 / 2 := by
  have h0 : (0 : ℝ) < ((uHalf : unitInterval) : ℝ) := by
    show (0 : ℝ) < 1 / 2
    norm_num
  have h1 : ((uHalf : unitInterval) : ℝ) < 1 := by
    show (1 / 2 : ℝ) < 1
    norm_num
  have hne0 : ((uHalf : unitInterval) : ℝ) ≠ 0 := ne_of_gt h0
  have hne1 : ((uHalf : unitInterval) : ℝ) ≠ 1 := ne_of_lt h1
  have hpos : (0 : unitInterval) < uHalf := unitInterval.coe_pos.mp h0
  have hlt : uHalf < (1 : unitInterval) := unitInterval.coe_lt_one.mp h1
  have hdec0 : decide ((0 : unitInterval) < uHalf) = true := decide_eq_true hpos
  have hdec1 : decide (uHalf < (1 : unitInterval)) = true := decide_eq_true hlt
  have hu0 : ¬ ((0 : unitInterval) < u0) := fun h => lt_irrefl 0 (unitInterval.coe_pos.mpr h)
  have hdecU0 : decide ((0 : unitInterval) < u0) = false := decide_eq_false hu0
  simp [longestComponent, interiorSamples, interiorKDE, obsHalf, obs0, testFit, hdec0, hdec1,
    hdecU0, hne0, hne1]

private theorem pseudo_pos : 0 < pseudolikelihood testFit [obsHalf] obsHalf := by
  have hTotalObs : obsHalf.total = uHalf := rfl
  have hLongObs : ∀ i : Fin 2, obsHalf.longest i = uHalf := fun _ => rfl
  have hSegObs : ∀ i : Fin 2, obsHalf.segments i = 0 := fun _ => rfl
  unfold pseudolikelihood
  simp only [hTotalObs, hLongObs, hSegObs, longest_interior, count_seen]
  apply mul_pos total_pos
  apply Finset.prod_pos
  intro i _
  norm_num

private theorem pseudo_mixed_lt_single :
    pseudolikelihood testFit [obs0, obsHalf] obsHalf <
      pseudolikelihood testFit [obsHalf] obsHalf := by
  have hTotalObs : obsHalf.total = uHalf := rfl
  have hLongObs : ∀ i : Fin 2, obsHalf.longest i = uHalf := fun _ => rfl
  have hSegObs : ∀ i : Fin 2, obsHalf.segments i = 0 := fun _ => rfl
  have hTotal : ∀ S : List (IBDFeatures 2),
      totalComponent testFit S uHalf = totalComponent testFit [obsHalf] uHalf := by
    intro S
    simp only [totalComponent, testFit]
  unfold pseudolikelihood
  simp only [hTotalObs, hLongObs, hSegObs, longest_mixed, longest_interior, count_mixed,
    count_seen, hTotal, Fin.prod_univ_two]
  exact mul_lt_mul_of_pos_left (by norm_num) total_pos

-- Endpoint and interior longest-segment branches all give `1` on singletons.
example (i : Fin 2) : longestComponent testFit [obs0] i u0 = 1 := longest_zero i

example (i : Fin 2) : longestComponent testFit [obs1] i u1 = 1 := longest_one i

example (i : Fin 2) : longestComponent testFit [obsHalf] i uHalf = 1 := longest_interior i

-- A mixed endpoint/interior sample scales the interior component by `1 / 2`.
example (i : Fin 2) :
    longestComponent testFit [obs0, obsHalf] i uHalf = 1 / 2 := longest_mixed i

-- Seen and unseen count categories give `2 / 3` and `1 / 3`.
example (i : Fin 2) : countComponent [obsHalf] i 0 = 2 / 3 := count_seen i

example (i : Fin 2) : countComponent [obsHalf] i 5 = 1 / 3 := count_unseen i

-- Two simulations sharing one seen count give `3 / 4` for the seen category.
example (i : Fin 2) : countComponent [obs0, obsHalf] i 0 = 3 / 4 := count_mixed i

-- Beta component is positive on the interior.
example : 0 < totalComponent testFit [obsHalf] uHalf := total_pos

-- Classification retains the tie and the hypothesis ratio is `1`.
example : ∃ (classified : Finset Bool) (ratio : ℝ),
    classified = {false, true} ∧ ratio = 1 ∧ classified.Nonempty := by
  have hC : 0 < 2 := by norm_num
  have hSim : ∀ g : Bool, (fun _ : Bool => [obsHalf]) g ≠ [] := fun _ h => by cases h
  have hCand : ({false, true} : Finset Bool).Nonempty := ⟨false, by simp⟩
  have hΘ₀ : ({false} : Finset Bool).Nonempty := ⟨false, by simp⟩
  have hΘ₁ : ({true} : Finset Bool).Nonempty := ⟨true, by simp⟩
  have hSup1 :
      (({true} : Finset Bool).sup' hΘ₁
        (fun g => pseudolikelihood testFit ((fun _ : Bool => [obsHalf]) g) obsHalf)) =
        pseudolikelihood testFit [obsHalf] obsHalf :=
    Finset.sup'_singleton _
  have hDen :
      0 <
        ({true} : Finset Bool).sup' hΘ₁
          (fun g => pseudolikelihood testFit ((fun _ : Bool => [obsHalf]) g) obsHalf) := by
    rw [hSup1]
    exact pseudo_pos
  obtain ⟨score, classified, ratio, hScore, hClass, hNe, hRatio⟩ :=
    ibd_pseudolikelihood_classification (C := 2) hC (G := Bool) testFit
      (fun _ => [obsHalf]) hSim obsHalf {false, true} {false} {true}
      hCand hΘ₀ hΘ₁ hDen
  have hEq : score false = score true := by rw [hScore false, hScore true]
  have hFalseMem : false ∈ classified := by
    rw [hClass false]
    refine ⟨by simp, fun g' _ => ?_⟩
    cases g'
    · exact le_rfl
    · exact le_of_eq hEq.symm
  have hTrueMem : true ∈ classified := by
    rw [hClass true]
    refine ⟨by simp, fun g' _ => ?_⟩
    cases g'
    · exact le_of_eq hEq
    · exact le_rfl
  have hSub1 : classified ⊆ {false, true} := fun g hg => ((hClass g).mp hg).1
  have hSub2 : {false, true} ⊆ classified := by
    intro g _
    cases g
    · exact hFalseMem
    · exact hTrueMem
  have hClassEq : classified = {false, true} := Finset.Subset.antisymm hSub1 hSub2
  have hScorePos : 0 < score false := by
    rw [hScore false]
    exact pseudo_pos
  have hSupFalse : (({false} : Finset Bool).sup' hΘ₀ score) = score false :=
    Finset.sup'_singleton _
  have hSupTrue : (({true} : Finset Bool).sup' hΘ₁ score) = score true :=
    Finset.sup'_singleton _
  have hRatioEq : ratio = 1 := by
    rw [hRatio, hSupFalse, hSupTrue, hEq]
    exact div_self (ne_of_gt (hEq ▸ hScorePos))
  exact ⟨classified, ratio, hClassEq, hRatioEq, hNe⟩

-- Classification excludes the strict loser and the hypothesis ratio differs from `1`.
example : ∃ (classified : Finset Bool) (ratio : ℝ),
    true ∈ classified ∧ false ∉ classified ∧ ratio ≠ 1 := by
  have hC : 0 < 2 := by norm_num
  have hSim : ∀ g : Bool, simsMixed g ≠ [] := by
    intro g
    cases g <;> simp [simsMixed]
  have hCand : ({false, true} : Finset Bool).Nonempty := ⟨false, by simp⟩
  have hΘ₀ : ({false} : Finset Bool).Nonempty := ⟨false, by simp⟩
  have hΘ₁ : ({true} : Finset Bool).Nonempty := ⟨true, by simp⟩
  have hSup1 :
      (({true} : Finset Bool).sup' hΘ₁
        (fun g => pseudolikelihood testFit (simsMixed g) obsHalf)) =
        pseudolikelihood testFit [obsHalf] obsHalf :=
    Finset.sup'_singleton _
  have hDen :
      0 <
        ({true} : Finset Bool).sup' hΘ₁
          (fun g => pseudolikelihood testFit (simsMixed g) obsHalf) := by
    rw [hSup1]
    exact pseudo_pos
  obtain ⟨score, classified, ratio, hScore, hClass, hNe, hRatio⟩ :=
    ibd_pseudolikelihood_classification (C := 2) hC (G := Bool) testFit
      simsMixed hSim obsHalf {false, true} {false} {true}
      hCand hΘ₀ hΘ₁ hDen
  have hlt : score false < score true := by
    rw [hScore false, hScore true]
    exact pseudo_mixed_lt_single
  have hFalseOut : false ∉ classified := by
    intro hmem
    rw [hClass false] at hmem
    obtain ⟨-, hmax⟩ := hmem
    have hle := hmax true (by simp)
    exact (not_le_of_gt hlt) hle
  have hTrueMem : true ∈ classified := by
    rw [hClass true]
    refine ⟨by simp, fun g' _ => ?_⟩
    cases g'
    · exact le_of_lt hlt
    · exact le_rfl
  have hSupFalse : (({false} : Finset Bool).sup' hΘ₀ score) = score false :=
    Finset.sup'_singleton _
  have hSupTrue : (({true} : Finset Bool).sup' hΘ₁ score) = score true :=
    Finset.sup'_singleton _
  have hpos : 0 < score true := by
    rw [hScore true]
    exact pseudo_pos
  have hRatioNe : ratio ≠ 1 := by
    rw [hRatio, hSupFalse, hSupTrue]
    intro hcon
    have heq : score false = score true :=
      (div_eq_one_iff_eq (ne_of_gt hpos)).mp hcon
    exact (ne_of_lt hlt) heq
  exact ⟨classified, ratio, hTrueMem, hFalseOut, hRatioNe⟩

end DomainsTest.Biology.Epidemiology.IBDPseudolikelihood
