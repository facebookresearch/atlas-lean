/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.MeasureTheory.Integral.TonelliCounterexample

/-!
# Failure of the Radon–Nikodym conclusion without sigma-finiteness

A singleton of infinite reference mass cannot carry a nonzero integrable density. Counting
measure on the real line gives a different obstruction: each singleton has finite mass but
reading a putative density on all singletons leaves no way to represent a diffuse measure.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **An infinite-mass singleton obstructs a nonzero density mass there.**
On a measurable space with measurable singletons, suppose $\mu(\{a\})=\infty$ but a
Banach-valued measure $v$ has $v(\{a\})\ne0$. No $\mu$-integrable function $h$ represents
$v$ by $v(A)=\int_A h\,d\mu$ on all measurable sets $A$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 13,
p. 279, https://measure.axler.net/; the infinite-singleton obstruction is derived here. -/
theorem no_integrable_density_of_infinite_singleton (μ : Measure X) (v : VectorMeasure X E)
    {a : X} (ha : μ {a} = ∞) (hv : v {a} ≠ 0) :
    ¬∃ h : X → E, Integrable h μ ∧ μ.withDensityᵥ h = v := by
  rintro ⟨h, hi, he⟩
  have hzero : h a = 0 := eNorm_eq_zero.mp <| ((integrableOn_singleton_iff (by finiteness)).mp
    (hi.integrableOn (s := {a}))).resolve_right (by simp [ha])
  apply hv
  rw [← he, withDensityᵥ_apply hi (measurableSet_singleton _), integral_singleton, hzero, smul_zero]

/-- **A one-point counterexample to the Radon–Nikodym conclusion.**
On a one-point space let $\mu$ give the point infinite mass, and let the complex measure
$\nu$ give it mass one. Then $\mu$ is a countable sum of finite measures but is not
$\sigma$-finite. Although $\nu\ll\mu$, no integrable complex density represents $\nu$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 13,
p. 279, https://measure.axler.net/; the one-point example also shows that a countable sum
of finite measures does not suffice. -/
theorem one_point_no_radonNikodym_density :
    let μ : Measure Unit := (∞ : ℝ≥0∞) • Measure.dirac ()
    let ν : ComplexMeasure Unit := VectorMeasure.dirac () (1 : ℂ)
    SFinite μ ∧ ¬SigmaFinite μ ∧ ν ≪ᵥ μ.toENNRealVectorMeasure ∧
      ¬∃ h : Unit → ℂ, Integrable h μ ∧ μ.withDensityᵥ h = ν := by
  dsimp only
  have hz : (((∞ : ℝ≥0∞) • Measure.dirac ()) : Measure Unit) {()} = ∞ := by simp
  refine ⟨inferInstance, fun h ↦ ?_, ?_, no_integrable_density_of_infinite_singleton _ _ hz ?_⟩
  · exact (measure_singleton_lt_top (μ := (∞ : ℝ≥0∞) • Measure.dirac ()) (a := ())).ne hz
  · refine VectorMeasure.AbsolutelyContinuous.mk fun S hS hμ ↦ ?_
    by_cases hin : () ∈ S
    · simp [Measure.toENNRealVectorMeasure_apply_measurable hS,
        Measure.dirac_apply_of_mem hin] at hμ
    · exact VectorMeasure.dirac_apply_of_notMem hin
  · simp

/-- **Counting measure has no density for a nonzero measure that vanishes on singletons.**
Let $v$ be a nonzero measure with values in a real Banach space on a measurable space where
each singleton is measurable. Suppose $v(\{x\})=0$ for every $x$. Counting measure dominates
$v$ in the sense of absolute continuity, yet no integrable density for counting measure
represents $v$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 13,
p. 279, https://measure.axler.net/; this criterion for a Banach-valued measure is derived
here by testing individual points. -/
theorem ac_count_no_density_of_null_singletons (v : VectorMeasure X E) (hv : v ≠ 0)
    (hpts : ∀ x, v {x} = 0) : v ≪ᵥ (Measure.count : Measure X).toENNRealVectorMeasure ∧
      ¬∃ h : X → E, Integrable h Measure.count ∧ Measure.count.withDensityᵥ h = v := by
  constructor
  · refine VectorMeasure.AbsolutelyContinuous.mk fun S hS hz ↦ ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable hS, Measure.count_eq_zero_iff] at hz
    simp [hz]
  · rintro ⟨h, hi, he⟩
    have hzero : h = 0 := by
      funext x
      have hx := hpts x
      rw [← he, withDensityᵥ_apply hi (measurableSet_singleton _), integral_singleton] at hx
      simpa [Measure.real] using hx
    apply hv
    rw [← he, hzero, withDensityᵥ_zero]

/-- **Lebesgue mass on the unit interval has no complex density for counting measure.**
Give the Borel real line counting measure $\mu$. Let $\nu$ be Lebesgue measure restricted
to $[0,1]$ and regarded as complex-valued. Its total mass is one. Although $\nu\ll\mu$,
no integrable complex density with respect to $\mu$ gives $\nu$. This reference measure
is not a countable sum of finite measures, even though all its singletons have mass one.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 13,
p. 279, https://measure.axler.net/; the Borel counting-measure example is constructed here. -/
theorem lebesgue_unit_mass_no_counting_density :
    let ν := (volume.restrict (Icc (0 : ℝ) 1)).withDensityᵥ (fun _ ↦ (1 : ℂ))
    ¬SFinite (Measure.count : Measure ℝ) ∧ ν univ = 1 ∧
      ν ≪ᵥ (Measure.count : Measure ℝ).toENNRealVectorMeasure ∧
      ¬∃ h : ℝ → ℂ, Integrable h Measure.count ∧ Measure.count.withDensityᵥ h = ν := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let ν := μ.withDensityᵥ (fun _ ↦ (1 : ℂ))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  have hi : Integrable (fun _ : ℝ ↦ (1 : ℂ)) μ := integrable_const _
  have hu : ν univ = 1 := by
    rw [show ν = _ from rfl, withDensityᵥ_apply hi MeasurableSet.univ, setIntegral_const,
      show μ.real univ = 1 by simp [μ, Measure.real, Real.volume_Icc]]
    simp
  refine ⟨fun h ↦ not_sFinite_count_restrict_Icc inferInstance, hu,
    ac_count_no_density_of_null_singletons ν (fun h ↦ ?_) (fun x ↦ ?_)⟩
  · simp [h] at hu
  · rw [show ν = _ from rfl, withDensityᵥ_apply hi (measurableSet_singleton _), integral_singleton]
    simp [μ, Measure.real]

end MeasureTheory
