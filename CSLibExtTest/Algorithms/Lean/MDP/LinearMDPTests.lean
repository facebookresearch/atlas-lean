/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearMDP
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Tests for linear Markov decision processes

* The integral against a signed measure in `IntegratedNormalization` is the usual one: for a
  bounded measurable function it is the difference of the integrals against the two parts of the
  Jordan decomposition. The indicator of `{false}` has integral `3` against
  `3 δ_false - 2 δ_true`.
* Every episodic MDP on two states and two actions, with Markov kernels, is a linear MDP with the
  tabular features, in dimension `4`; its features have inner product `1` with the vector of total
  masses, and its signed measures satisfy the integrated normalization. On these countable spaces
  every family of probability measures is a Markov kernel (`Kernel.ofFunOfCountable`) and every
  reward is measurable.
* Features in the simplex with Dirac measures: by `isLinearMDP_of_simplex`, the process whose
  transitions are all the uniform law on `Bool` is a linear MDP with the feature `(1/2, 1/2)`,
  and its signed measures, the Dirac measures, satisfy the integrated normalization, so the
  condition is not vacuous. A vector in the box `[0, 1]^2` meets the conditions of
  `isLinearMDP_of_simplex` on the rewards and the norm. On the state space `ℝ`, the measurable
  features `e_1` on `(-∞, 0]` and `e_2` elsewhere give kernels.
* The signed measures `3 δ_false - 2 δ_true` and `3 δ_true - 2 δ_false` of
  `exists_isLinearMDP_not_integratedNormalization` have total masses `(1, 1)` and fail the
  integrated normalization at the indicator of `{false}`.
* Kernels given by probability mass functions on two states, with the tabular features, are
  linear in the sense of `CSLibExt.Algorithms.Lean.MDP.LinearBellmanClosure` too
  (`exists_pmf_linear_of_transition_eq`).
* The witness of `exists_optimal_qValue_linear_not_isLinearMDP` has linear optimal action values
  and is not a linear MDP with three stages.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision.LinearMDPTests

/-! ### The integral against a signed measure -/

-- For a bounded measurable function, the integral against a signed measure is the difference of
-- the integrals against the positive and the negative part of its Jordan decomposition.
theorem integral_signedMeasure_eq_sub {S : Type*} [MeasurableSpace S] (μ : SignedMeasure S)
    {g : S → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∫ᵛ x, g x ∂<•μ = ∫ x, g x ∂μ.toJordanDecomposition.posPart -
      ∫ x, g x ∂μ.toJordanDecomposition.negPart := by
  have hint : ∀ ν : Measure S, IsFiniteMeasure ν → Integrable g ν := fun ν _ =>
    Integrable.of_bound hg.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hint _ inferInstance
  · simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hint _ inferInstance

-- Against `3 δ_false - 2 δ_true`, the indicator of `{false}` has integral `3`.
example : ∫ᵛ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x ∂<•
    ((3 : ℝ) • (Measure.dirac false).toSignedMeasure -
      (2 : ℝ) • (Measure.dirac true).toSignedMeasure) = 3 := by
  rw [VectorMeasure.integral_indicator (measurableSet_singleton false),
    VectorMeasure.setIntegral_const]
  simp [sub_apply, smul_apply]

/-! ### Tabular MDPs -/

-- Every episodic MDP on two states and two actions is a linear MDP with the tabular features.
example (P : Fin 3 → Kernel (Bool × Bool) Bool) [∀ h, IsMarkovKernel (P h)]
    (r : Fin 3 → Bool × Bool → ℝ) (hr : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1) :
    IsLinearMDP P r (fun xa => EuclideanSpace.single xa 1) :=
  (isLinearMDP_tabular P r (fun _ => measurable_of_countable _) hr).2.1

-- On a countable space with measurable singletons every family of probability measures is a
-- Markov kernel, so every tabular process given by such a family is a linear MDP.
example (P : Fin 3 → Bool × Bool → Measure Bool) [∀ h xa, IsProbabilityMeasure (P h xa)]
    (r : Fin 3 → Bool × Bool → ℝ) (hr : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1) :
    IsLinearMDP (fun h => Kernel.ofFunOfCountable (P h)) r
      (fun xa => EuclideanSpace.single xa 1) := by
  have : ∀ h, IsMarkovKernel (Kernel.ofFunOfCountable (P h)) := fun h =>
    ⟨fun xa => inferInstanceAs (IsProbabilityMeasure (P h xa))⟩
  exact (isLinearMDP_tabular _ r (fun _ => measurable_of_countable _) hr).2.1

-- The dimension is `|S| |A| = 4`.
example (P : Fin 3 → Kernel (Bool × Bool) Bool) [∀ h, IsMarkovKernel (P h)]
    (r : Fin 3 → Bool × Bool → ℝ) (hr : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1) :
    Fintype.card (Bool × Bool) = 4 := by
  rw [(isLinearMDP_tabular P r (fun _ => measurable_of_countable _) hr).1]
  rfl

-- The tabular signed measures are probability measures, so they satisfy the integrated
-- normalization.
example (P : Fin 3 → Kernel (Bool × Bool) Bool) [∀ h, IsMarkovKernel (P h)] (h : Fin 3) :
    IntegratedNormalization fun xa => (P h xa).toSignedMeasure :=
  integratedNormalization_of_isProbabilityMeasure _

-- At a tabular stage, the features have inner product `1` with the vector of total masses.
example (P : Fin 3 → Kernel (Bool × Bool) Bool) [∀ h, IsMarkovKernel (P h)]
    (r : Fin 3 → Bool × Bool → ℝ) (hr : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1) (h : Fin 3)
    (xa : Bool × Bool) :
    ∑ i, (EuclideanSpace.single xa (1 : ℝ) : EuclideanSpace ℝ (Bool × Bool)) i *
      (P h i).toSignedMeasure univ = 1 :=
  (linear_transition_feature_constraints (P h) (fun xa => EuclideanSpace.single xa 1)
    (fun xa => (P h xa).toSignedMeasure)
    ((isLinearMDP_tabular P r (fun _ => measurable_of_countable _) hr).2.2 h).transition_eq).1 xa

/-! ### Features in the probability simplex -/

-- The feature of state `b` puts weight `1/2` on each coordinate and the probability measures are
-- the Dirac measures, so every transition is the uniform law on `Bool`. The signed measures, the
-- Dirac measures, satisfy the integrated normalization.
example : ∃ P : Fin 2 → Kernel (Bool × Unit) Bool,
      (∀ h xa, P h xa = ∑ i : Bool, ENNReal.ofReal (1 / 2) • Measure.dirac i) ∧
      IsLinearMDP P (fun _ _ => 0)
        (fun _ => (WithLp.toLp 2 fun _ => 1 / 2 : EuclideanSpace ℝ Bool)) ∧
    IntegratedNormalization fun i : Bool => (Measure.dirac i).toSignedMeasure := by
  obtain ⟨P, hP, hL, -⟩ := isLinearMDP_of_simplex (S := Bool) (A := Unit) (H := 2)
    (fun _ => (WithLp.toLp 2 fun _ => (1 / 2 : ℝ) : EuclideanSpace ℝ Bool)) measurable_const
    (fun _ => ⟨fun _ => by norm_num, by simp⟩)
    (fun _ i => Measure.dirac i) (fun _ => 0) (fun _ => by simp) (fun _ _ => by simp)
  exact ⟨P, hP, by simpa using hL, integratedNormalization_of_isProbabilityMeasure _⟩

-- A vector in the box `[0, 1]^2`, here `θ = (1, 1/2)`, gives rewards in `[0, 1]` for features in
-- the simplex (`simplex_reward_mem_Icc`) and has norm at most `√2`, so `isLinearMDP_of_simplex`
-- applies to it, for any measurable features in the simplex.
example (φ : Bool × Unit → EuclideanSpace ℝ (Fin 2))
    (hφ : ∀ xa, (∀ i, 0 ≤ φ xa i) ∧ ∑ i, φ xa i = 1) :
    ∃ (P : Fin 1 → Kernel (Bool × Unit) Bool) (r : Fin 1 → Bool × Unit → ℝ),
      IsLinearMDP P r φ := by
  have hθ : ‖(WithLp.toLp 2 ![1, 1 / 2] : EuclideanSpace ℝ (Fin 2))‖ ≤
      √(Fintype.card (Fin 2)) := by
    rw [EuclideanSpace.norm_eq, Fintype.card_fin]
    apply Real.sqrt_le_sqrt
    simp [Fin.sum_univ_two]
    norm_num
  obtain ⟨P, -, hL, -⟩ := isLinearMDP_of_simplex φ (measurable_of_countable φ) hφ
    (fun _ _ => Measure.dirac true) (fun _ => WithLp.toLp 2 ![1, 1 / 2]) (fun _ => hθ)
    fun _ xa => (simplex_reward_mem_Icc φ hφ).2.1 _ (fun i => by fin_cases i <;> norm_num) xa
  exact ⟨P, _, hL⟩

-- On the uncountable state space `ℝ`, a measurable feature map gives kernels: the feature `e_1` on
-- `(-∞, 0]` and `e_2` elsewhere, with the probability measures `δ_0` and `δ_1`.
example : ∃ P : Fin 1 → Kernel (ℝ × Unit) ℝ, IsLinearMDP P (fun _ _ => 0)
    (fun xa => if xa.1 ≤ 0 then (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
      else WithLp.toLp 2 ![0, 1]) := by
  have hm : Measurable fun xa : ℝ × Unit => if xa.1 ≤ 0 then
      (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) else WithLp.toLp 2 ![0, 1] :=
    Measurable.ite (measurable_fst measurableSet_Iic) measurable_const measurable_const
  obtain ⟨P, -, hL, -⟩ := isLinearMDP_of_simplex (H := 1) _ hm (fun xa => by
      split_ifs <;> exact ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩)
    (fun _ i => Measure.dirac (i : ℝ)) (fun _ => 0) (fun _ => by simp) (fun _ _ => by simp)
  exact ⟨P, by simpa using hL⟩

/-! ### The counterexample to the integrated normalization -/

-- The signed measures of the counterexample.
noncomputable def μbad : Fin 2 → SignedMeasure Bool :=
  ![(3 : ℝ) • (Measure.dirac false).toSignedMeasure -
      (2 : ℝ) • (Measure.dirac true).toSignedMeasure,
    (3 : ℝ) • (Measure.dirac true).toSignedMeasure -
      (2 : ℝ) • (Measure.dirac false).toSignedMeasure]

theorem dirac_toSignedMeasure_univ (b : Bool) : (Measure.dirac b).toSignedMeasure univ = 1 := by
  rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ]

-- Each has total mass `1`, so their vector of total masses `(1, 1)` has norm `√2 = √d`.
example : μbad 0 univ = 1 := by
  norm_num [μbad, sub_apply, smul_apply, dirac_toSignedMeasure_univ]

example : μbad 1 univ = 1 := by
  norm_num [μbad, sub_apply, smul_apply, dirac_toSignedMeasure_univ]

example : ‖(WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = √2 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  norm_num

-- They fail the integrated normalization.
example : ¬ IntegratedNormalization μbad := by
  intro hμ
  have := hμ (({false} : Set Bool).indicator fun _ => 1)
    (measurable_const.indicator (measurableSet_singleton false)) fun x => by
      by_cases hx : x ∈ ({false} : Set Bool) <;> simp [hx]
  have hint : ∀ μ : SignedMeasure Bool,
      ∫ᵛ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x ∂<•μ = μ {false} := fun μ => by
    rw [VectorMeasure.integral_indicator (measurableSet_singleton false),
      VectorMeasure.setIntegral_const]
    simp
  simp only [hint, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fintype.card_fin] at this
  simp [μbad, sub_apply, smul_apply] at this
  norm_num at this

/-! ### Linear realizability of the optimal action values -/

-- Kernels given by probability mass functions on two states, with the tabular features, are
-- linear in the sense of `LinearBellmanClosure` too: the signed measures of `isLinearMDP_tabular`
-- give the vectors.
example (P : Bool → Bool → PMF Bool) :
    ∃ ν : Bool → Bool × Bool → ℝ, ∀ x x' a, (P x a x').toReal =
      (fun i => (EuclideanSpace.single (x, a) (1 : ℝ) : EuclideanSpace ℝ (Bool × Bool)) i) ⬝ᵥ
        ν x' :=
  exists_pmf_linear_of_transition_eq P
    (fun x a i => (EuclideanSpace.single (x, a) (1 : ℝ) : EuclideanSpace ℝ (Bool × Bool)) i)
    (fun xa => (P xa.1 xa.2).toMeasure.toSignedMeasure)
    fun x a B hB => by
      have : IsMarkovKernel (Kernel.ofFunOfCountable fun xa : Bool × Bool =>
          (P xa.1 xa.2).toMeasure) :=
        ⟨fun xa => inferInstanceAs (IsProbabilityMeasure (P xa.1 xa.2).toMeasure)⟩
      exact ((isLinearMDP_tabular (H := 1)
        (fun _ => Kernel.ofFunOfCountable fun xa : Bool × Bool => (P xa.1 xa.2).toMeasure)
        (fun _ _ => 0) (fun _ => measurable_const) fun _ _ => ⟨le_rfl, zero_le_one⟩).2.2
          0).transition_eq (x, a) B hB

-- The witness of `exists_optimal_qValue_linear_not_isLinearMDP` has linear optimal action values
-- at every horizon and is not a linear MDP with three stages.
example : ∃ (r : Unit → Bool → ℝ) (P : Unit → Bool → PMF Unit) (φ : Unit → Bool → Fin 1 → ℝ),
    (∀ k : ℕ, (fun x a => qValue (MDP.ofPMF r P) 1
        (FiniteHorizon.finiteHorizonValue (MDP.ofPMF r P) 1 k) x a) ∈ linearQClass φ) ∧
      ¬ IsLinearMDP (H := 3)
        (fun _ => Kernel.ofFunOfCountable fun xa : Unit × Bool => (P xa.1 xa.2).toMeasure)
        (fun _ xa => r xa.1 xa.2)
        (fun xa => (WithLp.toLp 2 (φ xa.1 xa.2) : EuclideanSpace ℝ (Fin 1))) := by
  obtain ⟨r, P, φ, -, hreal, -, hnot⟩ := exists_optimal_qValue_linear_not_isLinearMDP
  exact ⟨r, P, φ, hreal, hnot 3 (by norm_num)⟩

end Cslib.Algorithms.Lean.MarkovDecision.LinearMDPTests
