/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyTendstoInfDistEquivClass
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

/-!
# Tests for consistency up to equivalence of maximum likelihood for hidden Markov models

The examples use the coin family: one hidden state and two symbols, emitted with probabilities
`θ 0` and `1 - θ 0` for a parameter `θ ∈ ℝ¹` with `θ 0 ∈ [1/4, 3/4]` and `‖θ‖ ≤ 1`. The family is
regular, and its observation law at `θ*` is the infinite product of coin flips with bias `θ* 0`,
so the hypotheses of `tendsto_infDist_equivClass` are met by a concrete probability measure. Two
parameters of the family are equivalent only when they are equal, so the theorem gives strong
consistency of every maximum likelihood estimator.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyTendstoInfDistEquivClass

open MeasureTheory Filter Topology
open Cslib.MachineLearning.Sequence.HiddenMarkov (likelihood pathProb_eq_prod)
open WantedExt.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyWanted

/-- The coin family: one hidden state, two symbols, emission probabilities `θ 0` and `1 - θ 0`. -/
noncomputable def coin : HMMFamily 1 1 2 where
  Θ := Metric.closedBall 0 1 ∩ {θ | θ 0 ∈ Set.Icc (1 / 4) (3 / 4)}
  P := fun _ _ _ => 1
  e := fun θ _ y => if y = 0 then θ 0 else 1 - θ 0
  π := fun _ _ => 1

private theorem coin_bounds {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ coin.Θ) :
    1 / 4 ≤ θ 0 ∧ θ 0 ≤ 3 / 4 :=
  hθ.2

private theorem continuous_coord : Continuous fun θ : EuclideanSpace ℝ (Fin 1) => θ 0 :=
  (EuclideanSpace.proj (0 : Fin 1)).continuous

/-- The coin family satisfies the standing assumptions. -/
theorem coin_regular : coin.Regular where
  nonempty := ⟨EuclideanSpace.single 0 (1 / 2), by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, PiLp.norm_single]
      norm_num
    · simp only [Set.mem_ofPred_eq, PiLp.single_apply]
      norm_num⟩
  compact := (isCompact_closedBall 0 1).inter_right (isClosed_Icc.preimage continuous_coord)
  contP := fun _ _ => continuousOn_const
  conte := fun x y => by
    fin_cases y
    · exact continuous_coord.continuousOn.congr fun θ _ => by simp [coin]
    · exact ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ)).sub
        continuous_coord).continuousOn.congr fun θ _ => by simp [coin]
  contπ := fun _ => continuousOn_const
  P_pos := fun _ _ _ _ => one_pos
  e_pos := fun θ hθ x y => by
    obtain ⟨h1, h2⟩ := coin_bounds hθ
    change 0 < if y = 0 then θ 0 else 1 - θ 0
    split_ifs <;> linarith
  P_sum := fun _ _ _ => by simp [coin]
  e_sum := fun θ _ x => by simp [coin, Fin.sum_univ_two]
  π_nonneg := fun _ _ _ => zero_le_one
  π_sum := fun _ _ => by simp [coin]
  π_stationary := fun _ _ _ => by simp [coin]

/-- The likelihood of the coin family is the product of the emission probabilities. -/
theorem coin_likelihood (θ : EuclideanSpace ℝ (Fin 1)) (y : ℕ → Fin 2) (n : ℕ) :
    likelihood (coin.toHMM θ) y n = ∏ i ∈ Finset.range (n + 1), coin.e θ 0 (y i) := by
  rw [likelihood, Fintype.sum_unique, pathProb_eq_prod,
    ← Fin.prod_univ_eq_prod_range (fun i => coin.e θ 0 (y i))]
  simp [HMMFamily.toHMM, coin, Subsingleton.elim _ (0 : Fin 1)]

/-- Equivalent parameters of the coin family are equal. -/
theorem coin_eq_of_equiv {θ θ' : EuclideanSpace ℝ (Fin 1)} (h : coin.Equiv θ θ') : θ = θ' := by
  have h0 := h 0 fun _ => 0
  simp only [coin_likelihood] at h0
  ext i
  fin_cases i
  simpa [coin] using h0

/-- The coin law on `Fin 2` with bias `θ 0`. -/
noncomputable def coinPMF {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ coin.Θ) : PMF (Fin 2) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (coin.e θ 0 y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => (coin_regular.e_pos θ hθ 0 y).le,
      coin_regular.e_sum θ hθ 0, ENNReal.ofReal_one])

/-- The observation law of the coin family: independent coin flips with bias `θ 0`. -/
noncomputable def coinLaw {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ coin.Θ) :
    Measure (ℕ → Fin 2) :=
  Measure.infinitePi fun _ : ℕ => (coinPMF hθ).toMeasure

instance {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ coin.Θ) : IsProbabilityMeasure (coinLaw hθ) := by
  unfold coinLaw
  infer_instance

/-- The product of coin flips is the stationary observation law of the coin family. -/
theorem coin_isObsLaw {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ coin.Θ) :
    coin.IsObsLaw θ (coinLaw hθ) := by
  intro n y
  have hset : {ω : ℕ → Fin 2 | ∀ i : Fin (n + 1), ω i = y i} =
      Set.pi (↑(Finset.range (n + 1))) fun i => {y i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
      Set.mem_singleton_iff]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩
  rw [measureReal_def, hset, coinLaw,
    Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _, coin_likelihood,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), coinPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (coin_regular.e_pos θ hθ 0 (y i)).le]

/-- **The theorem on the coin family**: for independent coin flips with bias `θ* 0`, every
maximum likelihood estimator approaches the equivalence class of `θ*` almost surely. -/
theorem coin_tendsto_infDist {θstar : EuclideanSpace ℝ (Fin 1)} (hθ : θstar ∈ coin.Θ)
    (θhat : ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 1)) (hθhat : coin.IsMLE θhat) :
    ∀ᵐ ω ∂coinLaw hθ, Tendsto (fun n => Metric.infDist (θhat n ω)
      {θ ∈ coin.Θ | coin.Equiv θ θstar}) atTop (𝓝 0) :=
  tendsto_infDist_equivClass coin coin_regular θstar hθ (coinLaw hθ) (coin_isObsLaw hθ) θhat
    hθhat

/-- **Strong consistency for the coin family**: the equivalence classes are singletons, so every
maximum likelihood estimator converges to `θ*` almost surely, for every observation law of `θ*`
(in particular for `coinLaw`). -/
theorem coin_tendsto_mle {θstar : EuclideanSpace ℝ (Fin 1)} (hθ : θstar ∈ coin.Θ)
    (Q : Measure (ℕ → Fin 2)) [IsProbabilityMeasure Q] (hQ : coin.IsObsLaw θstar Q)
    (θhat : ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 1)) (hθhat : coin.IsMLE θhat) :
    ∀ᵐ ω ∂Q, Tendsto (fun n => θhat n ω) atTop (𝓝 θstar) := by
  have hE : {θ ∈ coin.Θ | coin.Equiv θ θstar} = {θstar} := by
    ext θ
    constructor
    · rintro ⟨-, h⟩
      exact coin_eq_of_equiv h
    · rintro rfl
      exact ⟨hθ, fun _ _ => rfl⟩
  filter_upwards [tendsto_infDist_equivClass coin coin_regular θstar hθ Q hQ θhat hθhat]
    with ω hω
  rw [hE] at hω
  simp only [Metric.infDist_singleton] at hω
  exact tendsto_iff_dist_tendsto_zero.2 hω

/-- Strong consistency for independent coin flips. -/
example {θstar : EuclideanSpace ℝ (Fin 1)} (hθ : θstar ∈ coin.Θ)
    (θhat : ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 1)) (hθhat : coin.IsMLE θhat) :
    ∀ᵐ ω ∂coinLaw hθ, Tendsto (fun n => θhat n ω) atTop (𝓝 θstar) :=
  coin_tendsto_mle hθ _ (coin_isObsLaw hθ) θhat hθhat

end DomainsTest.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyTendstoInfDistEquivClass
