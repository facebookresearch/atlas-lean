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
survives on the simplex), the type counts, the posterior of the empty set and of everything,
and a witness that the characterization of the transition semigroup is satisfiable (one type).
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

/-- The posterior of the empty set is `0`. -/
example (Q : Measure (Measure I)) (μ : Measure I → Measure (freqSimplex d)) (c : Fin d → ℕ) :
    samplePosterior Q μ c ∅ = 0 := by
  simp [samplePosterior]

/-- When the evidence is positive and finite, the posterior of every measure is `1`. -/
example (Q : Measure (Measure I)) (μ : Measure I → Measure (freqSimplex d)) (c : Fin d → ℕ)
    (h0 : ∫⁻ Λ, sampleLikelihood (μ Λ) c ∂Q ≠ 0) (htop : ∫⁻ Λ, sampleLikelihood (μ Λ) c ∂Q ≠ ∞) :
    samplePosterior Q μ c Set.univ = 1 := by
  simp [samplePosterior, ENNReal.div_self h0 htop]

/-- **Non-vacuity of the characterization of the transition semigroup** (one type). With a
single type the simplex is a point, the generator vanishes there, and the constant kernel
`δₓ` is the transition semigroup, for every `θ`, `Λ` and stochastic `1 × 1` matrix `M`. -/
example (θ : ℝ) (Λ : Measure I) (M : Matrix (Fin 1) (Fin 1) ℝ) (hM : ∑ j, M 0 j = 1) :
    IsTransitionSemigroup (d := 1) θ M Λ (fun _ => Kernel.id) where
  isMarkovKernel _ _ := inferInstance
  apply_zero x := Kernel.id_apply x
  hasDerivWithinAt p x t _ := by
    have hx : (x : Fin 1 → ℝ) = Pi.single 0 1 := by
      funext i
      fin_cases i
      simpa using x.2.2
    have hpt : ∀ r : ℝ,
        (1 - r) • (Pi.single 0 1 : Fin 1 → ℝ) + r • Pi.single 0 1 = Pi.single 0 1 := by
      intro r
      funext i
      fin_cases i
      simp
    have hM0 : M 0 0 = 1 := by simpa using hM
    have hG : generator θ M Λ p x = 0 := by
      simp only [generator, hx, hpt, sub_self, mul_zero, zero_div,
        integral_zero, add_zero, Fin.sum_univ_one, Pi.single_eq_same, hM0]
      simp
    simp only [Kernel.id_apply, integral_dirac, hG]
    exact hasDerivWithinAt_const _ _ _

end MathlibExtTest.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot
