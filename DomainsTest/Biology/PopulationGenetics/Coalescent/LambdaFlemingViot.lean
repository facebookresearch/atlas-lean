/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot

/-!
# Tests for the Λ-Fleming–Viot setting

The generator on constants and on the coordinate functions (where only the mutation drift
survives on the simplex), the type counts, the one-time case of the time-series likelihood,
the prior condition and the weak-topology distance at the truth, the subbasic open sets of the
weak topology, and the support of a measure with a density on `[η, 1]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial unitInterval
open scoped ENNReal

namespace MathlibExtTest.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot

open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot

variable {d : ℕ}

/-- The generator kills constants. -/
example (θ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (Λ : Measure I) (a : ℝ) (x : Fin d → ℝ) :
    generator θ M Λ (C a) x = 0 := by
  simp [generator]

/-- On the simplex, the generator of the coordinate `xᵢ` is the mutation drift
`θ (∑ⱼ xⱼ Mⱼᵢ - xᵢ)`: the diffusion has no second derivative to act on, and the jumps move
`xᵢ` to `(1 - r) xᵢ + r δₖᵢ`, which averages to `xᵢ` over the type `k` of the reproducing
individual. -/
example (θ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (Λ : Measure I) (i : Fin d) {x : Fin d → ℝ}
    (hx : x ∈ freqSimplex d) :
    generator θ M Λ (X i) x = θ * (∑ j, x j * M j i - x i) := by
  classical
  have hjump : ∀ r : I, (∑ k, x k * (eval ((1 - (r : ℝ)) • x + (r : ℝ) • Pi.single k 1) (X i) -
      eval x (X i))) / (r : ℝ) ^ 2 = 0 := by
    intro r
    have hs : ∑ k, x k * (eval ((1 - (r : ℝ)) • x + (r : ℝ) • Pi.single k 1) (X i) -
        eval x (X i)) = (r : ℝ) * (x i - x i * ∑ k, x k) := by
      simp only [eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hk : ∀ k, x k * ((1 - (r : ℝ)) * x i + (r : ℝ) * (Pi.single k (1 : ℝ) : Fin d → ℝ) i
          - x i) = (r : ℝ) * (x k * (Pi.single k (1 : ℝ) : Fin d → ℝ) i) -
            (r : ℝ) * x i * x k := fun k => by ring
      rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_eq_single i (fun k _ hki => by simp [hki]) (by simp)]
      simp only [Pi.single_eq_same, mul_one]
      ring
    rw [hs, hx.2, mul_one, sub_self, mul_zero, zero_div]
  rw [generator, integral_congr_ae (Filter.Eventually.of_forall hjump), integral_zero, add_zero]
  have hz : ∀ a b : Fin d,
      pderiv a (pderiv b (X i : MvPolynomial (Fin d) ℝ)) = 0 := by
    intro a b
    rw [pderiv_X]
    by_cases hb : b = i
    · subst hb; simp
    · simp [Ne.symm hb]
  have he : ∀ a : Fin d, eval x (pderiv a (X i : MvPolynomial (Fin d) ℝ)) =
      if i = a then 1 else 0 := by
    intro a
    rw [pderiv_X]
    by_cases ha : a = i
    · subst ha; simp
    · simp [Ne.symm ha]
  simp only [hz, he, map_zero, mul_zero, Finset.sum_const_zero, zero_add]
  congr 1
  simp only [mul_ite, mul_one, mul_zero, mul_sub]
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
  simp [Finset.sum_sub_distrib]

/-- The type counts of `n` individuals add up to `n`. -/
example (ξ : ℕ → Fin d) (n : ℕ) : ∑ i, sampleCounts ξ n i = n := by
  classical
  simp only [sampleCounts]
  rw [← Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_filter.2 fun k _ h1 h2 =>
    hij (h1.symm.trans h2))]
  convert Finset.card_range n
  ext k
  simp

/-- At one time, the time-series likelihood is the likelihood of one sample. -/
example (μ : Measure (freqSimplex d)) (κ : Kernel (freqSimplex d) (freqSimplex d))
    (c : ℕ → Fin d → ℕ) :
    seriesLikelihood μ κ (∑ i, c 0 i) c 0 = sampleLikelihood μ (c 0) := by
  simp [seriesLikelihood, sampleLikelihood, chainWeight]

/-- One more time step multiplies by the sampling probability and integrates against the
kernel. -/
example (κ : Kernel (freqSimplex d) (freqSimplex d)) (g : ℕ → freqSimplex d → ℝ≥0∞) (j k : ℕ)
    (x : freqSimplex d) :
    chainWeight κ g (j + 1) k x = g k x * ∫⁻ y, chainWeight κ g j (k + 1) y ∂(κ x) := rfl

/-- The prior condition holds at the truth: the functional vanishes at `Λ = Λ₀`. -/
example (Λ₀ : Measure I) [SigmaFinite Λ₀] : klPriorFunctional Λ₀ Λ₀ = 0 := by
  rw [klPriorFunctional, lintegral_eq_zero_iff']
  · filter_upwards [Measure.rnDeriv_self Λ₀] with r hr
    simp [hr]
  · exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable

/-- The weak-topology distance of a measure to itself is `0`. -/
example (κ : Measure I → Kernel (freqSimplex d) (freqSimplex d)) (ν : Measure (freqSimplex d))
    (f : C(freqSimplex d, ℝ)) (Λ : Measure I) : semigroupDist κ ν f Λ Λ = 0 := by
  simp [semigroupDist]

/-- The sets `U^φ_{f,ε}` are open in the weak topology, and contain `φ`. -/
example (κ : Measure I → Kernel (freqSimplex d) (freqSimplex d)) (ν : Measure (freqSimplex d))
    (D : Set (Measure I)) (φ : D) (f : C(freqSimplex d, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    @IsOpen D (weakTopology κ ν D) {φ' | semigroupDist κ ν f φ φ' < ENNReal.ofReal ε} ∧
      φ ∈ {φ' : D | semigroupDist κ ν f φ φ' < ENNReal.ofReal ε} := by
  refine ⟨TopologicalSpace.GenerateOpen.basic _ ⟨φ, f, ε, hε, rfl⟩, ?_⟩
  simp [semigroupDist, hε]

/-- A measure with a density on `[η, 1]` charges nothing below `η`. -/
example {η : ℝ} {Λ : Measure I} (h : IsBoundedDensityOn η Λ) :
    Λ {r | (r : ℝ) < η} = 0 := by
  obtain ⟨-, φ, -, -, rfl⟩ := h
  have hm : MeasurableSet {r : I | (r : ℝ) < η} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have he : {r : I | (r : ℝ) < η} ∩ {r : I | η ≤ (r : ℝ)} = ∅ := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_le]
    exact id
  rw [withDensity_apply _ hm, Measure.restrict_restrict hm, he, Measure.restrict_empty,
    lintegral_zero_measure]

end MathlibExtTest.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot
