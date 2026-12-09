/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Particles.BinomialSurvival

/-!
# Two independent atoms observed after one and two half-lives

`MathlibExtTest.Physics.BinomialSurvival.two_atoms_half_lives` checks survival probabilities,
binomial masses and laws, moments, relative spread, the half-life shift, conditional thinning,
conditional expectation, and the decrement law on two independent rate-one exponential
lifetimes. The conditioning event has probability `1 / 2`.
The private definitions `MathlibExtTest.Physics.BinomialSurvival.independentAtoms` and
`MathlibExtTest.Physics.BinomialSurvival.count` specify the product measure and survivor count;
`MathlibExtTest.Physics.BinomialSurvival.probabilityIndependentAtoms` supplies its probability
instance.

## References

E. Rutherford and F. Soddy, "Radioactive change", *Philosophical Magazine*, Series 6,
5 (1903), 576–591, §4, pp. 580–581, https://doi.org/10.1080/14786440309462960;
"The cause and nature of radioactivity. Part I", Series 6, 4 (1902), 370–396, §IV,
pp. 380–382, https://doi.org/10.1080/14786440209462856.
-/

open MeasureTheory ProbabilityTheory Set

namespace MathlibExtTest.Physics.BinomialSurvival

private noncomputable def independentAtoms : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ => expMeasure 1

private instance probabilityIndependentAtoms : IsProbabilityMeasure independentAtoms := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  unfold independentAtoms
  infer_instance

private noncomputable def count (t : ℝ) (ω : Fin 2 → ℝ) : ℕ :=
  WantedExt.Physics.survivingAtoms (fun i ω => ω i) t ω

/-- `MathlibExtTest.Physics.BinomialSurvival.two_atoms_half_lives` gives explicit non-degenerate
laws and moments at one and two half-lives, including thinning given exactly one survivor. -/
private theorem two_atoms_half_lives :
    independentAtoms.real {ω | Real.log 2 < ω 0} = 1 / 2 ∧
    HasLaw (count (Real.log 2)) (binomial 2 ⟨1 / 2, by norm_num⟩) independentAtoms ∧
    independentAtoms.real {ω | count (Real.log 2) ω = 1} = 1 / 2 ∧
    (∫ ω, (count (Real.log 2) ω : ℝ) ∂independentAtoms) = 1 ∧
    variance (fun ω => (count (Real.log 2) ω : ℝ)) independentAtoms = 1 / 2 ∧
    Real.sqrt (variance (fun ω => (count (Real.log 2) ω : ℝ)) independentAtoms) /
      (∫ ω, (count (Real.log 2) ω : ℝ) ∂independentAtoms) = Real.sqrt (1 / 2) ∧
    (∫ ω, (count (Real.log 2 +
      MathlibExt.Biology.Biophysics.CompartmentKinetics.halfLife 1) ω : ℝ)
      ∂independentAtoms) = 1 / 2 ∧
    HasLaw (count (2 * Real.log 2)) (binomial 1 ⟨1 / 2, by norm_num⟩)
      (cond independentAtoms {ω | count (Real.log 2) ω = 1}) ∧
    (condExp (MeasurableSpace.comap (count (Real.log 2)) inferInstance) independentAtoms
      (fun ω => (count (2 * Real.log 2) ω : ℝ)) =ᵐ[independentAtoms]
      fun ω => (count (Real.log 2) ω : ℝ) / 2) ∧
    HasLaw (fun ω => count (Real.log 2) ω - count (2 * Real.log 2) ω)
      (binomial 2 ⟨1 / 4, by norm_num⟩) independentAtoms := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have h := WantedExt.Physics.binomial_survival independentAtoms 2 (by norm_num)
    1 (by norm_num) (fun i ω => ω i) (fun i => measurable_pi_apply i)
    (iIndepFun_pi (μ := fun _ : Fin 2 => expMeasure 1)
      (X := fun _ => (id : ℝ → ℝ)) (fun _ => aemeasurable_id))
    (fun i => (measurePreserving_eval (fun _ : Fin 2 => expMeasure 1) i).hasLaw)
  change _ ∧ (∀ t, 0 ≤ t → _) ∧ (∀ s t, 0 ≤ s → s ≤ t → _) at h
  have ha : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hb : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hd : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [show -(2 * Real.log 2) = -Real.log 2 + -Real.log 2 by ring, Real.exp_add, hb]
    norm_num
  have hstep : Real.exp (-(2 * Real.log 2 - Real.log 2)) = 1 / 2 := by
    rw [show 2 * Real.log 2 - Real.log 2 = Real.log 2 by ring, hb]
  have hu := h.2.1 (Real.log 2) ha
  have hs := h.2.2 (Real.log 2) (2 * Real.log 2) ha (by nlinarith)
  have hmass : independentAtoms.real {ω | count (Real.log 2) ω = 1} = 1 / 2 := by
    convert hu.2.1 1 (by norm_num) using 1 <;> norm_num [count, one_mul, hb]
  have hpos : 0 < independentAtoms {ω | count (Real.log 2) ω = 1} := by
    apply pos_iff_ne_zero.2
    intro hz
    rw [Measure.real, hz, ENNReal.toReal_zero] at hmass
    norm_num at hmass
  have hmean : (∫ ω, (count (Real.log 2) ω : ℝ) ∂independentAtoms) = 1 := by
    convert hu.2.2.1 using 1 <;> norm_num [count, one_mul, hb]
  obtain ⟨_, hLaw⟩ := hu.1
  obtain ⟨_, hCond⟩ := hs.1 1 hpos
  obtain ⟨_, hDec⟩ := hs.2.2
  refine ⟨?_, ?_, hmass, hmean, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul, hb] using h.1 0 (Real.log 2) ha
  · change HasLaw (WantedExt.Physics.survivingAtoms (fun i ω => ω i) (Real.log 2))
      (binomial 2 ⟨1 / 2, by norm_num⟩) independentAtoms
    simpa only [one_mul, hb] using hLaw
  · convert hu.2.2.2.1 using 1 <;> norm_num [count, one_mul, hb]
  · convert hu.2.2.2.2.1 using 1 <;>
      norm_num [count, one_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  · have hh := hu.2.2.2.2.2
    change (∫ ω, (count (Real.log 2 +
      MathlibExt.Biology.Biophysics.CompartmentKinetics.halfLife 1) ω : ℝ)
      ∂independentAtoms) = (1 / 2 : ℝ) *
        (∫ ω, (count (Real.log 2) ω : ℝ) ∂independentAtoms) at hh
    simpa only [hmean, mul_one] using hh
  · change HasLaw (WantedExt.Physics.survivingAtoms (fun i ω => ω i) (2 * Real.log 2))
      (binomial 1 ⟨1 / 2, by norm_num⟩)
      (cond independentAtoms {ω | WantedExt.Physics.survivingAtoms
        (fun i ω => ω i) (Real.log 2) ω = 1})
    simpa only [one_mul, hstep] using hCond
  · change (condExp (MeasurableSpace.comap
      (WantedExt.Physics.survivingAtoms (fun i ω => ω i) (Real.log 2)) inferInstance)
      independentAtoms (fun ω => (WantedExt.Physics.survivingAtoms
        (fun i ω => ω i) (2 * Real.log 2) ω : ℝ)) =ᵐ[independentAtoms]
      fun ω => (WantedExt.Physics.survivingAtoms (fun i ω => ω i) (Real.log 2) ω : ℝ) / 2)
    simpa only [one_mul, hstep, mul_one_div] using hs.2.1
  · convert hDec using 1 <;> norm_num [count, one_mul, hb, hd]

end MathlibExtTest.Physics.BinomialSurvival
