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
survives on the simplex), the type counts, the Lebesgue measure of the one-point simplex, the
sampling model (a witness for every number of types), the likelihood of a population with
known frequencies, the posterior of the empty set and of the set of all measures, and a
witness that the characterization of the transition semigroup is satisfiable (one type).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial unitInterval
open scoped ENNReal

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot

open Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot

variable {d : ℕ}

/-- The generator kills constants. -/
example (θ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (Λ : Measure I) (a : ℝ) (x : Fin d → ℝ) :
    generator θ M Λ (C a) x = 0 := by
  simp [generator]

/-- On the simplex, the generator of the coordinate `xᵢ` is the mutation drift
`θ / 2 · (∑ⱼ xⱼ Mⱼᵢ - xᵢ)` (mutations at rate `θ / 2` per lineage): the diffusion has no second
derivative to act on, and the jumps move `xᵢ` to `(1 - r) xᵢ + r δₖᵢ`, which averages to `xᵢ`
over the type `k` of the reproducing individual. -/
example (θ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (Λ : Measure I) (i : Fin d) {x : Fin d → ℝ}
    (hx : x ∈ freqSimplex d) :
    generator θ M Λ (X i) x = θ / 2 * (∑ j, x j * M j i - x i) := by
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

/-- The simplex of type frequencies is closed, so measurable. -/
lemma measurableSet_freqSimplex : MeasurableSet (freqSimplex d) := by
  have h : freqSimplex d = (⋂ i, {x : Fin d → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
    ext x
    simp [freqSimplex]
  have : IsClosed (freqSimplex d) := by
    rw [h]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact this.measurableSet

/-- The vertex `eᵢ` of the simplex: a population of type `i` only. -/
def vertex (i : Fin d) : freqSimplex d :=
  ⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h], by simp⟩

/-- **The Lebesgue measure of the one-point simplex** (one type) is the point mass of its point:
the `0`-dimensional Hausdorff measure counts points. -/
example : simplexVolume 1 = Measure.dirac (vertex 0) := by
  have hsub : ∀ y : freqSimplex 1, y = vertex 0 := by
    intro y
    apply Subtype.ext
    funext i
    fin_cases i
    simpa [vertex] using y.2.2
  ext s hs
  rw [simplexVolume, (MeasurableEmbedding.subtype_coe measurableSet_freqSimplex).comap_apply,
    Measure.dirac_apply' _ hs]
  have h0 : ((1 : ℕ) : ℝ) - 1 = 0 := by norm_num
  rw [h0]
  by_cases hv : vertex 0 ∈ s
  · have : s = Set.univ := Set.eq_univ_of_forall fun y => hsub y ▸ hv
    subst this
    rw [Set.image_univ, Subtype.range_coe, Set.indicator_of_mem (Set.mem_univ _)]
    have : freqSimplex 1 = {((vertex 0 : freqSimplex 1) : Fin 1 → ℝ)} := by
      ext y
      refine ⟨fun hy => ?_, fun hy => ?_⟩
      · exact congrArg Subtype.val (hsub ⟨y, hy⟩)
      · rw [Set.mem_singleton_iff.1 hy]
        exact (vertex 0).2
    rw [Pi.one_apply, this, Measure.hausdorffMeasure_zero_singleton]
  · have : s = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hv (hsub y ▸ hy)
    subst this
    simp

/-- **The sampling model is satisfiable**, for every number of types: a population made of type
`i` only, every sampled individual of type `i`, on a one-point probability space. -/
example (i : Fin d) :
    IsTypeSample (Measure.dirac (vertex i)) (fun _ : Unit => vertex i) (fun _ _ => i)
      (Measure.dirac ()) := by
  classical
  refine ⟨measurable_const, fun _ => measurable_const, fun n t B hB => ?_⟩
  rw [setLIntegral_dirac]
  by_cases hiB : vertex i ∈ B
  · by_cases ht : ∀ j < n, i = t j
    · have hset : (fun _ : Unit => vertex i) ⁻¹' B ∩ {_ω | ∀ j < n, i = t j} = Set.univ :=
        Set.eq_univ_of_forall fun _ => ⟨hiB, ht⟩
      rw [hset, measure_univ]
      simp only [hiB, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun j hj => ?_
      rw [← ht j (Finset.mem_range.1 hj)]
      simp [vertex]
    · simp only [not_forall] at ht
      obtain ⟨j, hj, hij⟩ := ht
      have hset : (fun _ : Unit => vertex i) ⁻¹' B ∩ {_ω | ∀ j < n, i = t j} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h => hij (h.2 j hj)
      rw [hset, measure_empty]
      simp only [hiB, ↓reduceIte]
      symm
      refine Finset.prod_eq_zero (Finset.mem_range.2 hj) ?_
      simp [vertex, Ne.symm hij]
  · have hset : (fun _ : Unit => vertex i) ⁻¹' B ∩ {_ω | ∀ j < n, i = t j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => hiB h.1
    rw [hset, measure_empty]
    simp only [hiB, ↓reduceIte]

/-- **The likelihood of a population with known frequencies** `x` is the multinomial
probability `q(c | x)` of the type counts `c`. -/
example (x : freqSimplex d) (c : Fin d → ℕ) :
    sampleLikelihood (Measure.dirac x) c =
      ENNReal.ofReal (multinomialReal (∑ i, c i) (x : Fin d → ℝ) c) := by
  rw [sampleLikelihood, lintegral_dirac]

/-- The posterior of the empty set is `0`. -/
example (Q : Measure (Measure I)) (μ : Measure I → Measure (freqSimplex d)) (c : Fin d → ℕ) :
    samplePosterior Q μ c ∅ = 0 := by
  simp [samplePosterior]

/-- When the evidence is positive and finite, the posterior of the set of all measures is
`1`. -/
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

end DomainsTest.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot
