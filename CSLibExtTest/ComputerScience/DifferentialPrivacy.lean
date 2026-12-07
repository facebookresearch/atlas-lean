/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.DifferentialPrivacy
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Tests for advanced composition

Randomized response exercises pure privacy and small positive privacy budgets.
A mixture that occasionally discloses the input exercises approximate privacy.
The same nonconstant mechanisms also exercise deviation budgets at least one.

C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*, Foundations and
Trends in Theoretical Computer Science 9(3–4), 2014,
https://www.cis.upenn.edu/~aaroth/privacybook.html, Theorem 3.20.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open Cslib.Crypto.Privacy

namespace CSLibExtTest.ComputerScience.DifferentialPrivacy

private noncomputable def randomizedResponse (d : Bool) : Measure Bool :=
  (ENNReal.ofReal (101 / 201)) • Measure.dirac d + (ENNReal.ofReal (100 / 201)) • Measure.dirac (!d)

private instance randomizedResponse_probability (d : Bool) :
    IsProbabilityMeasure (randomizedResponse d) := ⟨by
  simp only [randomizedResponse, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private theorem randomizedResponse_private :
    DifferentiallyPrivate (fun _ _ : Bool ↦ True) randomizedResponse (Real.log (101 / 100)) 0 := by
  intro d e _ S hS
  have he : Real.exp (Real.log (101 / 100)) = (101 / 100 : ℝ) := Real.exp_log (by norm_num)
  cases d <;> cases e <;> by_cases ht : true ∈ S <;> by_cases hf : false ∈ S <;>
    norm_num [randomizedResponse, add_apply, smul_apply,
      Measure.dirac_apply, hS, he, ht, hf, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]

private noncomputable def disclosureResponse (d : Bool) : Measure (Bool × Bool) :=
  (ENNReal.ofReal (999 / 1000)) • (randomizedResponse d).map (fun b ↦ (false, b)) +
    (ENNReal.ofReal (1 / 1000)) • Measure.dirac (true, d)

private instance disclosureResponse_probability (d : Bool) :
    IsProbabilityMeasure (disclosureResponse d) := ⟨by
  simp only [disclosureResponse, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private theorem disclosureResponse_private :
    DifferentiallyPrivate (fun _ _ : Bool ↦ True) disclosureResponse
      (Real.log (101 / 100)) (ENNReal.ofReal (1 / 1000)) := by
  have hf : Measurable (fun b : Bool ↦ (false, b)) := measurable_const.prodMk measurable_id
  have hn := randomizedResponse_private.map hf
  intro d e hde S hS
  have hb := hn (x := d) (y := e) hde S hS
  simp only [add_zero] at hb
  simp only [disclosureResponse, add_apply, smul_apply, smul_eq_mul]
  calc
    _ ≤ (ENNReal.ofReal (999 / 1000)) *
          (ENNReal.ofReal (Real.exp (Real.log (101 / 100))) *
            ((randomizedResponse e).map (fun b ↦ (false, b))) S) + ENNReal.ofReal (1 / 1000) :=
      add_le_add (mul_le_mul' le_rfl hb)
        (mul_le_of_le_one_right' (prob_le_one (μ := Measure.dirac (true, d))))
    _ = ENNReal.ofReal (Real.exp (Real.log (101 / 100))) *
          ((ENNReal.ofReal (999 / 1000)) * ((randomizedResponse e).map (fun b ↦ (false, b))) S) +
          ENNReal.ofReal (1 / 1000) := by ring
    _ ≤ _ := add_le_add (mul_le_mul' le_rfl le_self_add) le_rfl

private instance completeAdjacency_symmetric : Std.Symm (fun _ _ : Bool ↦ True) :=
  ⟨fun _ _ _ ↦ trivial⟩

/-- Thirty-two independent randomized responses with a positive deviation budget. -/
private theorem pure_composition :
    DifferentiallyPrivate (fun _ _ : Bool ↦ True)
      (fun d ↦ Measure.pi fun _ : Fin 32 ↦ randomizedResponse d)
      (Real.sqrt (2 * 32 * Real.log (1 / (1 / 10))) * Real.log (101 / 100) +
        32 * Real.log (101 / 100) * (Real.exp (Real.log (101 / 100)) - 1))
      (ENNReal.ofReal (1 / 10)) := by
  simpa using differentiallyPrivate_pi_advanced (M := fun _ : Fin 32 ↦ randomizedResponse)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 101 / 100)) (by norm_num : (0 : ℝ) < 1 / 10)
    (fun _ ↦ randomizedResponse_private)

/-- Independent mechanisms with an input-dependent disclosure of probability one thousandth. -/
private theorem approximate_composition :
    DifferentiallyPrivate (fun _ _ : Bool ↦ True)
      (fun d ↦ Measure.pi fun _ : Fin 32 ↦ disclosureResponse d)
      (Real.sqrt (2 * 32 * Real.log (1 / (1 / 10))) * Real.log (101 / 100) +
        32 * Real.log (101 / 100) * (Real.exp (Real.log (101 / 100)) - 1))
      (32 * (ENNReal.ofReal (1 / 1000)) + ENNReal.ofReal (1 / 10)) :=
  differentiallyPrivate_pi_advanced (M := fun _ : Fin 32 ↦ disclosureResponse)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 101 / 100)) (by norm_num)
    (fun _ ↦ disclosureResponse_private)

/-- The deviation budget may equal one, on the same nonconstant randomized response. -/
private theorem deviation_one :
    DifferentiallyPrivate (fun _ _ : Bool ↦ True)
      (fun d ↦ Measure.pi fun _ : Fin 32 ↦ randomizedResponse d)
      (32 * Real.log (101 / 100) * (Real.exp (Real.log (101 / 100)) - 1)) 1 := by
  simpa using differentiallyPrivate_pi_advanced (M := fun _ : Fin 32 ↦ randomizedResponse)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 101 / 100)) (by norm_num : (0 : ℝ) < 1)
    (fun _ ↦ randomizedResponse_private)

/-- A deviation budget above one is also admitted for approximate-private mechanisms. -/
private theorem deviation_above_one :
    DifferentiallyPrivate (fun _ _ : Bool ↦ True)
      (fun d ↦ Measure.pi fun _ : Fin 32 ↦ disclosureResponse d)
      (Real.sqrt (2 * 32 * Real.log (1 / 2)) * Real.log (101 / 100) +
        32 * Real.log (101 / 100) * (Real.exp (Real.log (101 / 100)) - 1))
      (32 * (ENNReal.ofReal (1 / 1000)) + 2) := by
  simpa using differentiallyPrivate_pi_advanced (M := fun _ : Fin 32 ↦ disclosureResponse)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 101 / 100)) (by norm_num : (0 : ℝ) < 2)
    (fun _ ↦ disclosureResponse_private)

/-- The disclosure mechanism needs an additive budget for every finite privacy parameter. -/
private theorem disclosure_not_pure (ε : ℝ) :
    ¬ DifferentiallyPrivate (fun _ _ : Bool ↦ True) disclosureResponse ε 0 := by
  intro h
  have hS : MeasurableSet ({(true, true)} : Set (Bool × Bool)) := measurableSet_singleton _
  have hf : Measurable (fun b : Bool ↦ (false, b)) := measurable_const.prodMk measurable_id
  have he : (fun b : Bool ↦ (false, b)) ⁻¹' {(true, true)} = ∅ := by ext b; simp
  have hp := h (x := true) (y := false) trivial {(true, true)} hS
  norm_num [disclosureResponse, add_apply, smul_apply, Measure.map_apply hf hS,
    he, Measure.dirac_apply, hS] at hp

/-- Continuous Gaussian noise can accompany each randomized response. -/
private theorem continuous_composition :
    DifferentiallyPrivate (fun _ _ : Bool ↦ True)
      (fun d ↦ Measure.pi fun _ : Fin 32 ↦
        (randomizedResponse d).prod (ProbabilityTheory.gaussianReal 0 1))
      (Real.sqrt (2 * 32 * Real.log (1 / (1 / 10))) * Real.log (101 / 100) +
        32 * Real.log (101 / 100) * (Real.exp (Real.log (101 / 100)) - 1))
      (ENNReal.ofReal (1 / 10)) := by
  have hg : DifferentiallyPrivate (fun _ _ : Bool ↦ True)
      (fun _ ↦ ProbabilityTheory.gaussianReal 0 1) 0 0 := by
    intro d e _ S hS
    simp
  convert differentiallyPrivate_pi_advanced
    (k := 32) (Ω := fun _ ↦ Bool × ℝ) (δ := 0)
    (M := fun _ : Fin 32 ↦ fun d ↦
      (randomizedResponse d).prod (ProbabilityTheory.gaussianReal 0 1))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 101 / 100)) (by norm_num : (0 : ℝ) < 1 / 10)
    (fun _ ↦ by simpa using randomizedResponse_private.prod hg) using 1
  norm_num

private noncomputable def rareDisclosure (d : Bool) : Measure (Bool × Bool) :=
  ENNReal.ofReal (999 / 1000) • Measure.dirac (false, false) +
    ENNReal.ofReal (1 / 1000) • Measure.dirac (true, d)

private instance rareDisclosure_probability (d : Bool) :
    IsProbabilityMeasure (rareDisclosure d) := ⟨by
  simp only [rareDisclosure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private theorem rareDisclosure_private :
    DifferentiallyPrivate (fun _ _ : Bool ↦ True) rareDisclosure 0
      (ENNReal.ofReal (1 / 1000)) := by
  intro d e _ S hS
  simp only [rareDisclosure, add_apply, smul_apply, smul_eq_mul, Real.exp_zero,
    ENNReal.ofReal_one, one_mul]
  exact (add_le_add le_rfl
    (mul_le_of_le_one_right' (prob_le_one (μ := Measure.dirac (true, d))))).trans
    (add_le_add le_self_add le_rfl)

/-- Zero epsilon still allows rare input-dependent disclosure with a positive additive budget. -/
private theorem zero_epsilon :
    DifferentiallyPrivate (fun _ _ : Bool ↦ True)
      (fun d ↦ Measure.pi fun _ : Fin 32 ↦ rareDisclosure d) 0
      (32 * ENNReal.ofReal (1 / 1000) + ENNReal.ofReal (1 / 10)) := by
  simpa using differentiallyPrivate_pi_advanced (M := fun _ : Fin 32 ↦ rareDisclosure)
    le_rfl (by norm_num : (0 : ℝ) < 1 / 10) (fun _ ↦ rareDisclosure_private)

/-- The empty product also satisfies the stated bound. -/
private theorem zero_mechanisms :
    DifferentiallyPrivate (fun _ _ : Bool ↦ True)
      (fun d ↦ Measure.pi fun _ : Fin 0 ↦ randomizedResponse d) 0
      (ENNReal.ofReal (1 / 10)) := by
  simpa using differentiallyPrivate_pi_advanced (M := fun _ : Fin 0 ↦ randomizedResponse)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 101 / 100)) (by norm_num : (0 : ℝ) < 1 / 10)
    (fun _ ↦ randomizedResponse_private)

end CSLibExtTest.ComputerScience.DifferentialPrivacy
