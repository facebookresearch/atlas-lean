/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChainSConductance

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathlibExtTest.Probability.MarkovChainSConductance

variable {X : Type*} [MeasurableSpace X]

/-- For the kernel that redraws the state from `π` at every step, the flow from `A` to `B` is
`π A * π B`, for all sets `A` and `B`. -/
example (π : Measure X) (A B : Set X) :
    (Kernel.const X π).ergodicFlow π A B = π A * π B := by
  simp [Kernel.ergodicFlow, mul_comm]

/-- Redrawing from a probability measure `π` leaves `π` invariant. On a set of mass in
`(0, 1/2]` the flow out divided by the mass is `π Aᶜ ≥ 1/2`, so the `0`-conductance is at
least `1/2`. -/
example (π : Measure X) [IsProbabilityMeasure π] :
    2⁻¹ ≤ (Kernel.const X π).sConductance π 0 := by
  have hπ : (Kernel.const X π).Invariant π := by
    simp [Kernel.Invariant]
  rw [Kernel.sConductance_zero hπ]
  refine le_iInf₂ fun A ⟨hA, hA0, hA2⟩ => ?_
  have hflow : (Kernel.const X π).ergodicFlow π A Aᶜ = π Aᶜ * π A := by
    simp [Kernel.ergodicFlow]
  rw [hflow, ENNReal.mul_div_cancel_right hA0.ne' (measure_ne_top _ _),
    prob_compl_eq_one_sub hA, ← ENNReal.one_sub_inv_two]
  exact tsub_le_tsub_left hA2 1

/-- Under a point mass every measurable set has mass `0` or `1`, so no set has mass strictly
between `s` and `1 - s`: the infimum is over the empty family and the `s`-conductance is `∞`,
for every kernel and every cutoff. -/
example (P : Kernel X X) (x : X) (s : ℝ≥0∞) : P.sConductance (Measure.dirac x) s = ∞ := by
  simp only [Kernel.sConductance, iInf_eq_top]
  rintro A ⟨hA, hs, h1⟩
  rw [Measure.dirac_apply' x hA] at hs h1
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx, Pi.one_apply] at h1
    exact absurd (h1.trans_le tsub_le_self) (lt_irrefl 1)
  · simp [indicator_of_notMem hx] at hs

/-- Restricting to sets of mass at most `1/2` keeps the value of the `s`-conductance, for every
cutoff `s` (here `s = 1/4`). -/
example (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    (hπ : P.Invariant π) :
    P.sConductance π 4⁻¹ =
      ⨅ (A : Set X) (_ : MeasurableSet A ∧ 4⁻¹ < π A ∧ π A ≤ 2⁻¹),
        P.ergodicFlow π A Aᶜ / (π A - 4⁻¹) :=
  Kernel.sConductance_eq_iInf_le_half hπ 4⁻¹

/-- The flow out of a measurable set equals the flow into it, for a Markov kernel with an
invariant probability measure. -/
example (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {A : Set X} (hA : MeasurableSet A) :
    P.ergodicFlow π A Aᶜ = P.ergodicFlow π Aᶜ A :=
  (Kernel.ergodicFlow_compl_eq_measure_sub_and_measure_sub_eq hπ hA (measure_ne_top π A)).1.trans
    (Kernel.ergodicFlow_compl_eq_measure_sub_and_measure_sub_eq hπ hA (measure_ne_top π A)).2

/-- Every measure is `1`-warm with respect to itself. -/
example (π : Measure X) : π.IsWarm π 1 := fun A _ => by simp

/-- A density bounded by `M` gives an `M`-warm law. -/
example (π : Measure X) (f : X → ℝ≥0∞) (M : ℝ≥0∞) (hf : ∀ x, f x ≤ M) :
    (π.withDensity f).IsWarm π M := fun A hA => by
  rw [withDensity_apply _ hA, ← setLIntegral_const]
  exact lintegral_mono hf

/-- With `M = ∞`, warmness is absolute continuity. -/
example (μ₀ π : Measure X) [SigmaFinite μ₀] [SigmaFinite π] :
    μ₀.IsWarm π ∞ ↔ μ₀ ≪ π := by
  simp [Measure.isWarm_iff_absolutelyContinuous_and_eLpNorm_le]

/-- An `M`-warm law between probability measures is absolutely continuous, its Radon–Nikodym
derivative is essentially bounded by `M`, and `M ≥ 1`. -/
example (μ₀ π : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure π] (M : ℝ≥0∞)
    (h : μ₀.IsWarm π M) : μ₀ ≪ π ∧ eLpNorm (μ₀.rnDeriv π) ∞ π ≤ M ∧ 1 ≤ M :=
  ⟨(Measure.isWarm_iff_absolutelyContinuous_and_eLpNorm_le.mp h).1,
    (Measure.isWarm_iff_absolutelyContinuous_and_eLpNorm_le.mp h).2, h.one_le⟩

/-- On the two-point space `Bool`, whose singletons are measurable, the `0`-conductance is the
infimum of the set conductances of the sets of mass in `(0, 1/2]`. -/
example (P : Kernel Bool Bool) [IsMarkovKernel P] (π : Measure Bool) [IsProbabilityMeasure π]
    (hπ : P.Invariant π) :
    P.sConductance π 0 =
      ⨅ (S : Finset Bool) (_ : 0 < π S ∧ π S ≤ 2⁻¹),
        ENNReal.ofReal (MathlibExt.Probability.MarkovChainConductance.conductance
          (fun x y => (P x {y}).toReal) (fun x => (π {x}).toReal) S) :=
  Kernel.sConductance_zero_eq_iInf_conductance P π hπ

end MathlibExtTest.Probability.MarkovChainSConductance
