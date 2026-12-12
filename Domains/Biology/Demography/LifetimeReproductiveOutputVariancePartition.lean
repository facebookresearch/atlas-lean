/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Demography.LifetimeReproductiveOutput
public import MathlibExt.Probability.MarkovChain.RewardConditionalMean
public import Mathlib.Probability.CondVar
public import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Within- and between-trajectory variance of lifetime reproductive output

For the Markov chain with rewards of `Domains.Biology.Demography.LifetimeReproductiveOutput`, the
lifetime reproductive output `L` of an individual varies for two reasons: individuals follow
different trajectories `X` of stages, and along a given trajectory the rewards are random.
`lifetime_reproductive_output_variance_partition` states the law of total variance
`Var(L) = E[Var(L | X)] + Var(E[L | X])` for this model and identifies both terms: given the
trajectory, the conditional mean of `L` is the lifetime output of the path whose rewards are
replaced by the mean rewards of their transitions, so the between-trajectory variance
`Var(E[L | X])` is the variance under the fixed reward model, `R₂ = R₁ ∘ R₁`, computed by the
moment formula; and the within-trajectory variance `E[Var(L | X)]` is
`Nᵀ Z (P ∘ (R₂ - R₁ ∘ R₁))ᵀ 1 ≥ 0`, with its Bernoulli and Poisson forms.

## Implementation notes

* The conditional expectation. Over a finite horizon, the reward of each transition and the mean
  reward of that transition have the same integral against every function of the states
  (`RewardConditionalMean.integral_mul_reward_pathLaw`). Dominated convergence passes this to the
  lifetime outputs, and the π-λ theorem extends it from the events of the first states to the
  σ-algebra of the whole trajectory.
* The fixed reward model. Replacing each reward by the mean reward of its transition maps the
  process to a reward process with the same transition matrix and point-mass rewards, to which
  `lifetime_reproductive_output_moments` applies.
* The law of total variance is Mathlib's `ProbabilityTheory.integral_condVar_add_variance_condExp`.
-/

@[expose] public section

namespace Domains.Biology.Demography.LifetimeReproductiveOutputVariancePartition

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Demography.LifetimeReproductiveOutput
open scoped ENNReal Matrix
open MathlibExt.Probability.MarkovChain.RewardPathLaw
open MathlibExt.Probability.MarkovChain.RewardConditionalMean

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {τ α : ℕ} {U : Matrix (Fin τ) (Fin τ) ℝ} {M : Matrix (Fin α) (Fin τ) ℝ}
  {q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ)} {μ : Fin τ → Measure (RewardPath τ α)}

-- The path with each reward replaced by the mean reward of its transition.
private noncomputable def meanPath (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (ω : RewardPath τ α) : RewardPath τ α :=
  fun t => ((ω t).1, rewardMoments q 1 (ω (t + 1)).1 (ω t).1)

-- `1` at a living state, `0` at a dead one.
private def livingInd : Fin τ ⊕ Fin α → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

private theorem collectedReward_eq (ω : RewardPath τ α) (t : ℕ) :
    collectedReward ω t = livingInd (ω t).1 * (ω t).2 := by
  unfold collectedReward
  rcases (ω t).1 with i | a <;> simp [livingInd]

private theorem collectedReward_meanPath (ω : RewardPath τ α) (t : ℕ) :
    collectedReward (meanPath q ω) t =
      livingInd (ω t).1 * rewardMoments q 1 (ω (t + 1)).1 (ω t).1 := by
  rw [collectedReward_eq]
  rfl

private theorem measurable_collectedReward (t : ℕ) :
    Measurable fun ω : RewardPath τ α => collectedReward ω t := by
  simp_rw [collectedReward_eq]
  exact ((measurable_of_countable livingInd).comp (measurable_pi_apply t).fst).mul
    (measurable_pi_apply t).snd

private theorem measurable_meanPath : Measurable (meanPath (τ := τ) (α := α) q) := by
  refine measurable_pi_iff.2 fun t => ?_
  refine (measurable_pi_apply t).fst.prodMk ?_
  exact (measurable_of_countable fun p : (Fin τ ⊕ Fin α) × (Fin τ ⊕ Fin α) =>
    rewardMoments q 1 p.1 p.2).comp ((measurable_pi_apply (t + 1)).fst.prodMk
      (measurable_pi_apply t).fst)

private theorem measurableSet_cylinder {n : ℕ} (x : Fin (n + 1) → Fin τ ⊕ Fin α)
    (B : Fin n → Set ℝ) (hB : ∀ t, MeasurableSet (B t)) :
    MeasurableSet {ω : RewardPath τ α | (∀ t : Fin (n + 1), (ω t.val).1 = x t) ∧
      (∀ t : Fin n, (ω t.val).2 ∈ B t)} := by
  have h1 : {ω : RewardPath τ α | ∀ t : Fin (n + 1), (ω t.val).1 = x t} =
      ⋂ t : Fin (n + 1), (fun ω : RewardPath τ α => (ω t.val).1) ⁻¹' {x t} := by
    ext ω
    simp
  have h2 : {ω : RewardPath τ α | ∀ t : Fin n, (ω t.val).2 ∈ B t} =
      ⋂ t : Fin n, (fun ω : RewardPath τ α => (ω t.val).2) ⁻¹' B t := by
    ext ω
    simp
  rw [Set.ofPred_and, h1, h2]
  exact (MeasurableSet.iInter fun t => (measurableSet_singleton _).preimage
    (measurable_pi_apply _).fst).inter
      (MeasurableSet.iInter fun t => (hB t).preimage (measurable_pi_apply _).snd)

-- Replacing each reward by the mean reward of its transition gives a reward process with the same
-- transition matrix and point-mass rewards.
private theorem isRewardProcess_map_meanPath
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) :
    IsRewardProcess (Matrix.fromBlocks U 0 M 1)
      (fun i s => Measure.dirac (rewardMoments q 1 i s))
      (fun j => (μ j).map (meanPath q)) := by
  obtain ⟨hq, hμ, hdead, -, hcyl⟩ := hprocess
  refine ⟨fun i s => inferInstance, fun j => ?_, fun i a => ?_, fun k _ i s =>
    integrable_dirac (by simp), fun j n x B hB => ?_⟩
  · have := hμ j
    exact ⟨by rw [Measure.map_apply measurable_meanPath MeasurableSet.univ]; simp⟩
  · simp [rewardMoments, hdead]
  · rw [Measure.map_apply measurable_meanPath (measurableSet_cylinder x B hB)]
    have hstates := hcyl j n x (fun _ => Set.univ) fun _ => MeasurableSet.univ
    simp only [Set.mem_univ, implies_true, and_true, measure_univ, mul_one] at hstates
    by_cases hall : ∀ t : Fin n, rewardMoments q 1 (x t.succ) (x t.castSucc) ∈ B t
    · have hset : meanPath q ⁻¹' {ω : RewardPath τ α | (∀ t : Fin (n + 1), (ω t.val).1 = x t) ∧
          (∀ t : Fin n, (ω t.val).2 ∈ B t)} =
          {ω : RewardPath τ α | ∀ t : Fin (n + 1), (ω t.val).1 = x t} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, meanPath]
        refine ⟨fun h => h.1, fun h => ⟨h, fun t => ?_⟩⟩
        have h1 := h t.succ
        have h2 := h t.castSucc
        simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
        rw [h1, h2]
        exact hall t
      rw [hset, hstates]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [Measure.dirac_apply' _ (hB t), Set.indicator_of_mem (hall t)]
      simp
    · obtain ⟨t₀, ht₀⟩ := not_forall.1 hall
      have hset : meanPath q ⁻¹' {ω : RewardPath τ α | (∀ t : Fin (n + 1), (ω t.val).1 = x t) ∧
          (∀ t : Fin n, (ω t.val).2 ∈ B t)} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, meanPath, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h hB'
        have h1 := h t₀.succ
        have h2 := h t₀.castSucc
        simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
        have := hB' t₀
        rw [h1, h2] at this
        exact ht₀ this
      rw [hset, measure_empty]
      refine (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t₀) ?_)).symm
      rw [Measure.dirac_apply' _ (hB t₀), Set.indicator_of_notMem ht₀]
      simp

-- The rewards are integrable under every reward law of the process.
private theorem integrable_id_q (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (i s : Fin τ ⊕ Fin α) : Integrable (fun r : ℝ => r) (q i s) := by
  cases s with
  | inl j => simpa using hprocess.2.2.2.1 1 le_rfl i j
  | inr a =>
    rw [hprocess.2.2.1 i a]
    exact integrable_dirac (by simp)

-- The events of the first `N + 1` states.
private theorem measurableSet_states {N : ℕ} (B : Set (Fin (N + 1) → Fin τ ⊕ Fin α)) :
    MeasurableSet {ω : RewardPath τ α | (fun i : Fin (N + 1) => (ω i.val).1) ∈ B} :=
  (Set.to_countable B).measurableSet.preimage
    (measurable_pi_iff.2 fun i => (measurable_pi_apply i.val).fst)

-- Functions of finitely many states are bounded.
private theorem exists_bound' {X : Type*} [Finite X] (f : X → ℝ) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  cases nonempty_fintype X
  exact ⟨∑ x, ‖f x‖, fun x => Finset.single_le_sum (fun y _ => norm_nonneg (f y))
    (Finset.mem_univ x)⟩

-- Over a finite horizon, the collected rewards and the mean rewards of their transitions have the
-- same integral over every event of the first states.
private theorem setIntegral_partialSum_meanPath
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (j : Fin τ) {N n : ℕ} (hNn : N ≤ n) (B : Set (Fin (N + 1) → Fin τ ⊕ Fin α)) :
    ∫ ω in {ω : RewardPath τ α | (fun i : Fin (N + 1) => (ω i.val).1) ∈ B},
        ∑ t ∈ Finset.range n, collectedReward ω t ∂μ j =
      ∫ ω in {ω : RewardPath τ α | (fun i : Fin (N + 1) => (ω i.val).1) ∈ B},
        ∑ t ∈ Finset.range n, collectedReward (meanPath q ω) t ∂μ j := by
  have hq : ∀ i s, IsProbabilityMeasure (q i s) := hprocess.1
  have hqf : ∀ i s, IsFiniteMeasure (q i s) := fun i s => inferInstance
  have hμ := hprocess.2.1 j
  have hP0 : ∀ i s, 0 ≤ Matrix.fromBlocks U 0 M 1 i s := hP.1
  -- the states up to time `N`, read off the states up to time `n`
  let rs : (Fin (n + 1) → Fin τ ⊕ Fin α) → (Fin (N + 1) → Fin τ ⊕ Fin α) :=
    fun x i => x (Fin.castLE (by omega) i)
  let f : Fin n → (Fin (n + 1) → Fin τ ⊕ Fin α) → ℝ := fun t x =>
    B.indicator 1 (rs x) * livingInd (x t.castSucc)
  let A := {ω : RewardPath τ α | (fun i : Fin (N + 1) => (ω i.val).1) ∈ B}
  have hA : MeasurableSet A := measurableSet_states B
  have hrs : ∀ ω : RewardPath τ α, rs (pathPrefix n ω).1 = fun i : Fin (N + 1) => (ω i.val).1 :=
    fun ω => rfl
  have h1 : (fun ω : RewardPath τ α => A.indicator
      (fun ω => ∑ t ∈ Finset.range n, collectedReward ω t) ω) =
      fun ω => (fun z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ) =>
        ∑ t : Fin n, f t z.1 * z.2 t) (pathPrefix n ω) := by
    funext ω
    simp only [f, hrs]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Set.indicator_of_mem (show (fun i : Fin (N + 1) => (ω i.val).1) ∈ B from hω),
        collectedReward_eq]
      simp [pathPrefix]
    · rw [Set.indicator_of_notMem hω]
      refine (Finset.sum_eq_zero fun t _ => ?_).symm
      rw [Set.indicator_of_notMem (show (fun i : Fin (N + 1) => (ω i.val).1) ∉ B from hω)]
      simp
  have h2 : (fun ω : RewardPath τ α => A.indicator
      (fun ω => ∑ t ∈ Finset.range n, collectedReward (meanPath q ω) t) ω) =
      fun ω => (fun z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ) =>
        ∑ t : Fin n, f t z.1 * ∫ r, r ∂q (z.1 t.succ) (z.1 t.castSucc)) (pathPrefix n ω) := by
    funext ω
    simp only [f, hrs]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Set.indicator_of_mem (show (fun i : Fin (N + 1) => (ω i.val).1) ∈ B from hω),
        collectedReward_meanPath]
      simp [pathPrefix, rewardMoments]
    · rw [Set.indicator_of_notMem hω]
      refine (Finset.sum_eq_zero fun t _ => ?_).symm
      rw [Set.indicator_of_notMem (show (fun i : Fin (N + 1) => (ω i.val).1) ∉ B from hω)]
      simp
  have hmeasf : ∀ t, Measurable (f t) := fun t => measurable_of_countable _
  have hm1 : Measurable fun z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ) =>
      ∑ t : Fin n, f t z.1 * z.2 t :=
    Finset.measurable_sum _ fun t _ =>
      ((hmeasf t).comp measurable_fst).mul ((measurable_pi_apply t).comp measurable_snd)
  have hm2 : Measurable fun z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ) =>
      ∑ t : Fin n, f t z.1 * ∫ r, r ∂q (z.1 t.succ) (z.1 t.castSucc) :=
    Finset.measurable_sum _ fun t _ => (measurable_of_countable
      (fun x : Fin (n + 1) → Fin τ ⊕ Fin α => f t x * ∫ r, r ∂q (x t.succ) (x t.castSucc))).comp
        measurable_fst
  have hmap := map_pathPrefix_eq_pathLaw (μ j) (Sum.inl j) (hprocess.2.2.2.2 j) n
  rw [← integral_indicator hA, ← integral_indicator hA]
  change ∫ ω, (fun ω : RewardPath τ α => A.indicator
      (fun ω => ∑ t ∈ Finset.range n, collectedReward ω t) ω) ω ∂μ j =
    ∫ ω, (fun ω : RewardPath τ α => A.indicator
      (fun ω => ∑ t ∈ Finset.range n, collectedReward (meanPath q ω) t) ω) ω ∂μ j
  rw [h1, h2, ← integral_map (measurable_pathPrefix n).aemeasurable hm1.aestronglyMeasurable,
    ← integral_map (measurable_pathPrefix n).aemeasurable hm2.aestronglyMeasurable, hmap]
  have hint1 : ∀ t : Fin n, Integrable
      (fun z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ) => f t z.1 * z.2 t)
      (pathLaw (Matrix.fromBlocks U 0 M 1) q n (Sum.inl j)) := fun t => by
    obtain ⟨C, hC⟩ := exists_bound' (f t)
    exact (integrable_reward_pathLaw (integrable_id_q hprocess) n _ t).bdd_mul
      ((hmeasf t).comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hC z.1)
  have hfin : IsFiniteMeasure (pathLaw (Matrix.fromBlocks U 0 M 1) q n (Sum.inl j)) :=
    isFiniteMeasure_pathLaw n _
  have hint2 : ∀ t : Fin n, Integrable
      (fun z : (Fin (n + 1) → Fin τ ⊕ Fin α) × (Fin n → ℝ) =>
        f t z.1 * ∫ r, r ∂q (z.1 t.succ) (z.1 t.castSucc))
      (pathLaw (Matrix.fromBlocks U 0 M 1) q n (Sum.inl j)) := fun t => by
    obtain ⟨C, hC⟩ := exists_bound'
      (fun x : Fin (n + 1) → Fin τ ⊕ Fin α => f t x * ∫ r, r ∂q (x t.succ) (x t.castSucc))
    exact Integrable.of_bound ((measurable_of_countable
      (fun x : Fin (n + 1) → Fin τ ⊕ Fin α => f t x * ∫ r, r ∂q (x t.succ) (x t.castSucc))).comp
        measurable_fst).aestronglyMeasurable C (Filter.Eventually.of_forall fun z => hC z.1)
  rw [integral_finsetSum _ fun t _ => hint1 t, integral_finsetSum _ fun t _ => hint2 t]
  exact Finset.sum_congr rfl fun t _ =>
    integral_mul_reward_pathLaw hP0 (integrable_id_q hprocess) n (Sum.inl j) t (f t)

-- The lifetime output and the lifetime output of the mean rewards have the same integral over
-- every event of the first states.
private theorem setIntegral_lifetimeOutput_meanPath
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1) (j : Fin τ) (N : ℕ)
    (B : Set (Fin (N + 1) → Fin τ ⊕ Fin α)) :
    ∫ ω in {ω : RewardPath τ α | (fun i : Fin (N + 1) => (ω i.val).1) ∈ B},
        lifetimeOutput ω ∂μ j =
      ∫ ω in {ω : RewardPath τ α | (fun i : Fin (N + 1) => (ω i.val).1) ∈ B},
        lifetimeOutput (meanPath q ω) ∂μ j := by
  obtain ⟨D, hD, hDae⟩ := exists_dominating_partialSum_collectedReward hprocess hP hU j
  obtain ⟨D', hD', hD'ae⟩ :=
    exists_dominating_partialSum_collectedReward (isRewardProcess_map_meanPath hprocess) hP hU j
  have hD1 : Integrable D (μ j) := by simpa using hD 1
  have hD'1 : Integrable (fun ω => D' (meanPath q ω)) (μ j) := by
    have h := hD' 1
    simp only [pow_one] at h
    exact (integrable_map_measure h.aestronglyMeasurable measurable_meanPath.aemeasurable).1 h
  have hD'ae' := ae_of_ae_map measurable_meanPath.aemeasurable hD'ae
  have hlim1 : Tendsto (fun n => ∫ ω in {ω : RewardPath τ α |
        (fun i : Fin (N + 1) => (ω i.val).1) ∈ B}, ∑ t ∈ Finset.range n, collectedReward ω t ∂μ j)
      atTop (𝓝 (∫ ω in {ω : RewardPath τ α | (fun i : Fin (N + 1) => (ω i.val).1) ∈ B},
        lifetimeOutput ω ∂μ j)) :=
    tendsto_integral_of_dominated_convergence D
      (fun n => (Finset.measurable_sum _ fun t _ =>
        measurable_collectedReward t).aestronglyMeasurable) hD1.restrict
      (fun n => ae_restrict_of_ae (hDae.mono fun ω h => h.1 n))
      (ae_restrict_of_ae (hDae.mono fun ω h => h.2))
  have hlim2 : Tendsto (fun n => ∫ ω in {ω : RewardPath τ α |
        (fun i : Fin (N + 1) => (ω i.val).1) ∈ B},
          ∑ t ∈ Finset.range n, collectedReward (meanPath q ω) t ∂μ j)
      atTop (𝓝 (∫ ω in {ω : RewardPath τ α | (fun i : Fin (N + 1) => (ω i.val).1) ∈ B},
        lifetimeOutput (meanPath q ω) ∂μ j)) :=
    tendsto_integral_of_dominated_convergence (fun ω => D' (meanPath q ω))
      (fun n => (Finset.measurable_sum _ fun t _ =>
        (measurable_collectedReward t).comp measurable_meanPath).aestronglyMeasurable)
      hD'1.restrict
      (fun n => ae_restrict_of_ae (hD'ae'.mono fun ω h => h.1 n))
      (ae_restrict_of_ae (hD'ae'.mono fun ω h => h.2))
  refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (setIntegral_partialSum_meanPath hprocess hP j hn B).symm

-- The trajectory of states.
private def states (ω : RewardPath τ α) : ℕ → Fin τ ⊕ Fin α := fun t => (ω t).1

private theorem measurable_states : Measurable (states (τ := τ) (α := α)) :=
  measurable_pi_iff.2 fun t => (measurable_pi_apply t).fst

-- The two lifetime outputs have the same integral over every event of the trajectory of states.
private theorem setIntegral_lifetimeOutput_meanPath_of_measurableSet (hτ : 0 < τ) (hα : 0 < α)
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1) (j : Fin τ) (A : Set (RewardPath τ α))
    (hA : MeasurableSet[MeasurableSpace.comap states MeasurableSpace.pi] A) :
    ∫ ω in A, lifetimeOutput ω ∂μ j = ∫ ω in A, lifetimeOutput (meanPath q ω) ∂μ j := by
  have hmX := (measurable_states (τ := τ) (α := α)).comap_le
  have hL : Integrable lifetimeOutput (μ j) := by
    simpa using (lifetime_reproductive_output_moments τ α hτ hα U M hP hU q μ hprocess).2.1 1
      le_rfl j
  have hg : Integrable (fun ω => lifetimeOutput (meanPath q ω)) (μ j) := by
    have h := (lifetime_reproductive_output_moments τ α hτ hα U M hP hU _ _
      (isRewardProcess_map_meanPath hprocess)).2.1 1 le_rfl j
    simp only [pow_one] at h
    exact (integrable_map_measure h.aestronglyMeasurable measurable_meanPath.aemeasurable).1 h
  have hwhole : ∫ ω, lifetimeOutput ω ∂μ j = ∫ ω, lifetimeOutput (meanPath q ω) ∂μ j := by
    have h := setIntegral_lifetimeOutput_meanPath hprocess hP hU j 0 Set.univ
    simpa using h
  have h_eq : MeasurableSpace.comap (states (τ := τ) (α := α)) MeasurableSpace.pi =
      MeasurableSpace.generateFrom
        (Set.preimage states '' measurableCylinders fun _ : ℕ => Fin τ ⊕ Fin α) := by
    rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.induction_on_inter (m := MeasurableSpace.comap states MeasurableSpace.pi)
    (C := fun A _ => ∫ ω in A, lifetimeOutput ω ∂μ j =
      ∫ ω in A, lifetimeOutput (meanPath q ω) ∂μ j) h_eq
    (isPiSystem_measurableCylinders.comap states) (by simp) ?_ ?_ ?_ A hA
  · rintro t ⟨c, hc, rfl⟩
    obtain ⟨I, T, -, rfl⟩ := (mem_measurableCylinders c).1 hc
    let N := I.sup id
    have hI : ∀ i ∈ I, i < N + 1 := fun i hi =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    let B : Set (Fin (N + 1) → Fin τ ⊕ Fin α) :=
      {x | (fun i : I => x ⟨i.1, hI i.1 i.2⟩) ∈ T}
    have hset : states ⁻¹' cylinder I T =
        {ω : RewardPath τ α | (fun i : Fin (N + 1) => (ω i.val).1) ∈ B} := by
      ext ω
      rfl
    rw [hset]
    exact setIntegral_lifetimeOutput_meanPath hprocess hP hU j N B
  · intro t htm ht
    rw [setIntegral_compl (hmX _ htm) hL, setIntegral_compl (hmX _ htm) hg, ht, hwhole]
  · intro f hdisj hfm hf
    rw [integral_iUnion (fun i => hmX _ (hfm i)) hdisj hL.integrableOn,
      integral_iUnion (fun i => hmX _ (hfm i)) hdisj hg.integrableOn]
    exact tsum_congr hf

-- Given the trajectory of states, the conditional mean of the lifetime output is the lifetime
-- output of the mean rewards.
private theorem condExp_lifetimeOutput (hτ : 0 < τ) (hα : 0 < α)
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1) (j : Fin τ) :
    (μ j)[lifetimeOutput | MeasurableSpace.comap states MeasurableSpace.pi] =ᵐ[μ j]
      fun ω => lifetimeOutput (meanPath q ω) := by
  have hμ := hprocess.2.1 j
  have hmX := (measurable_states (τ := τ) (α := α)).comap_le
  have hL : Integrable lifetimeOutput (μ j) := by
    simpa using (lifetime_reproductive_output_moments τ α hτ hα U M hP hU q μ hprocess).2.1 1
      le_rfl j
  have hg : Integrable (fun ω => lifetimeOutput (meanPath q ω)) (μ j) := by
    have h := (lifetime_reproductive_output_moments τ α hτ hα U M hP hU _ _
      (isRewardProcess_map_meanPath hprocess)).2.1 1 le_rfl j
    simp only [pow_one] at h
    exact (integrable_map_measure h.aestronglyMeasurable measurable_meanPath.aemeasurable).1 h
  obtain ⟨D', -, hD'ae⟩ :=
    exists_dominating_partialSum_collectedReward (isRewardProcess_map_meanPath hprocess) hP hU j
  have hD'ae' := ae_of_ae_map measurable_meanPath.aemeasurable hD'ae
  -- the partial sums of the mean rewards, as functions of the trajectory of states
  let G : ℕ → (ℕ → Fin τ ⊕ Fin α) → ℝ := fun n y =>
    ∑ t ∈ Finset.range n, livingInd (y t) * rewardMoments q 1 (y (t + 1)) (y t)
  have hpair : ∀ t, Measurable fun y : ℕ → Fin τ ⊕ Fin α => (y (t + 1), y t) :=
    fun t => (measurable_pi_apply (t + 1)).prodMk (measurable_pi_apply t)
  have hR1m : Measurable fun p : (Fin τ ⊕ Fin α) × (Fin τ ⊕ Fin α) =>
      rewardMoments q 1 p.1 p.2 := measurable_of_countable _
  have hG : ∀ n, Measurable (G n) := fun n => Finset.measurable_sum _ fun t _ =>
    ((measurable_of_countable livingInd).comp (measurable_pi_apply t)).mul (hR1m.comp (hpair t))
  have hGs : ∀ n ω, G n (states ω) = ∑ t ∈ Finset.range n, collectedReward (meanPath q ω) t :=
    fun n ω => Finset.sum_congr rfl fun t _ => (collectedReward_meanPath ω t).symm
  have hgm : AEStronglyMeasurable[MeasurableSpace.comap states MeasurableSpace.pi]
      (fun ω => lifetimeOutput (meanPath q ω)) (μ j) := by
    refine ⟨fun ω => limUnder atTop fun n => G n (states ω),
      @StronglyMeasurable.limUnder _ _ _ (MeasurableSpace.comap states MeasurableSpace.pi) _ _
        _ _ _ _ _ fun n => ((hG n).comp (comap_measurable states)).stronglyMeasurable, ?_⟩
    filter_upwards [hD'ae'] with ω hω
    simp only [hGs]
    exact hω.2.limUnder_eq.symm
  exact (ae_eq_condExp_of_forall_setIntegral_eq hmX hL (fun s _ _ => hg.integrableOn)
    (fun s hs _ => (setIntegral_lifetimeOutput_meanPath_of_measurableSet hτ hα hprocess hP hU j
      s hs).symm) hgm).symm

-- The entrywise product distributes over differences.
private theorem hadamard_sub' {m n : Type*} (A B C : Matrix m n ℝ) :
    A ⊙ (B - C) = A ⊙ B - A ⊙ C := by
  ext i j
  simp [Matrix.hadamard_apply, mul_sub]

-- The difference of two moment formulas that differ only in their second-moment matrices.
private theorem mulVec_formula_sub {m n p : Type*} [Fintype n] [Fintype p] (N : Matrix m n ℝ)
    (Z : Matrix n p ℝ) (P A B : Matrix p p ℝ) (w : n → ℝ) :
    N.mulVec (Z.mulVec ((P ⊙ A).transpose.mulVec 1) + w) -
        N.mulVec (Z.mulVec ((P ⊙ B).transpose.mulVec 1) + w) =
      N.mulVec (Z.mulVec ((P ⊙ (A - B)).transpose.mulVec 1)) := by
  rw [hadamard_sub', Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.mulVec_sub,
    ← Matrix.mulVec_sub]
  congr 1
  abel

/-- **Within- and between-trajectory variance of lifetime reproductive output.** An individual
moves among $\tau \ge 1$ living and $\alpha \ge 1$ dead states as a Markov chain with the
column-stochastic transition matrix $P = \begin{pmatrix} U & 0 \\ M & I \end{pmatrix}$, where the
spectral radius of the living block $U$ is below $1$ and $P_{ij}$ is the probability of moving from
$j$ to $i$. On each transition from $j$ to $i$ it collects a random reward with law $q_{ij}$; the
reward laws out of living states have finite moments of every positive order, and those out of dead
states are the point mass at $0$. For a living state $j$, let $\mu_j$ be the law of the path of
states and rewards started at $j$, under which the states move by $P$ and each reward is drawn from
the law of its transition, independently. Let $L$ be the lifetime output, the total of the rewards
collected out of living states, $\rho_k(j) = \int L^k \, d\mu_j$ its $k$-th moment, $R_k$ the
matrix of the $k$-th moments $(R_k)_{ij} = \int r^k \, dq_{ij}(r)$, $N = (I - U)^{-1}$,
$Z = \begin{pmatrix} I & 0 \end{pmatrix}$ the restriction to the living states,
$\tilde R_1 = Z R_1 Z^\top$ the living block of $R_1$, $\circ$ the entrywise product,
$\mathbf 1$ the vector of ones, $W(A) = N^\top Z (P \circ A)^\top \mathbf 1$ for a matrix $A$
indexed by the states, and $X$ the trajectory of states, with the σ-algebra it generates. Put
$V = \rho_2 - \rho_1 \circ \rho_1$, let

$$\rho^{\mathrm{fix}}_2 = W(R_1 \circ R_1) + 2\, N^\top (U \circ \tilde R_1)^\top \rho_1$$

be the second moment that the moment formula gives for the fixed reward model
$R_2 = R_1 \circ R_1$, and put $V_{\mathrm{between}} = \rho^{\mathrm{fix}}_2 - \rho_1 \circ \rho_1$
and $V_{\mathrm{within}} = V - V_{\mathrm{between}}$. Then for every living state $j$, under
$\mu_j$:

- the conditional expectation $\mathbb E[L \mid X]$ is almost surely the lifetime output of the
  path whose rewards are replaced by the mean rewards of their transitions;
- $\mathrm{Var}(L) = V(j)$;
- $\mathrm{Var}(\mathbb E[L \mid X]) = V_{\mathrm{between}}(j)$, which is also the variance of
  the lifetime output from $j$ of every such process with the transition matrix $P$ whose reward
  on each transition is fixed at the mean of its law;
- $\mathbb E[\mathrm{Var}(L \mid X)] = V_{\mathrm{within}}(j)$, and
  $\mathrm{Var}(L) = \mathbb E[\mathrm{Var}(L \mid X)] + \mathrm{Var}(\mathbb E[L \mid X])$;
- $V_{\mathrm{within}}(j) = W(R_2 - R_1 \circ R_1)(j) \ge 0$, which is
  $W(R_1 - R_1 \circ R_1)(j)$ under the Bernoulli model $R_2 = R_1$ and $W(R_1)(j)$ under the
  Poisson model $R_2 = R_1 + R_1 \circ R_1$.

Source's version: the source decomposes the variance of lifetime reproductive output into within-
and between-trajectory components by the law of conditional variance (equation (25)), computes the
between-trajectory variance as the variance under the fixed reward model (equation (8)) and the
within-trajectory variance by subtraction, with the variances $\rho_2 - \rho_1 \circ \rho_1$
(equation (21)); its reward models are equations (5)–(9). The conditional expectation given the
trajectory, the reading of the between-trajectory variance as the variance of a process with
rewards fixed at their means, the formula for the within-trajectory variance, its nonnegativity,
and its Bernoulli and Poisson forms are derived here.

Source: S. F. van Daalen and H. Caswell, "Lifetime reproductive output: individual stochasticity,
variance, and sensitivity analysis", Theoretical Ecology 10 (2017), 355–374, read in the version on
PubMed Central (PMC6979506), section "Markov chains with rewards as a model for LRO", subsection
"Reproductive rewards", equations (5)–(9), and section "The statistics of LRO", equation (21) and
subsection "Partitioning variance: within and between pathways", equation (25), which are stated
there for a finite-state, discrete-time absorbing Markov chain with a column-stochastic transition
matrix whose living block has spectral radius below $1$, and rewards on its transitions whose
moments form the matrices $R_k$. -/
theorem lifetime_reproductive_output_variance_partition
    (τ α : ℕ) (hτ : 0 < τ) (hα : 0 < α)
    (U : Matrix (Fin τ) (Fin τ) ℝ) (M : Matrix (Fin α) (Fin τ) ℝ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α))
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) :
    let P := Matrix.fromBlocks U 0 M 1
    let Z : Matrix (Fin τ) (Fin τ ⊕ Fin α) ℝ :=
      fun i s => match s with
      | Sum.inl j => if i = j then 1 else 0
      | Sum.inr _ => 0
    let R := rewardMoments q
    let livingR := fun k => Z * R k * Z.transpose
    let N := (1 - U)⁻¹
    let ρ := lifetimeMoments μ
    let X : RewardPath τ α → ℕ → Fin τ ⊕ Fin α := fun ω t => (ω t).1
    let meanPath : RewardPath τ α → RewardPath τ α :=
      fun ω t => ((ω t).1, R 1 (ω (t + 1)).1 (ω t).1)
    let ρfix₂ := N.transpose.mulVec (Z.mulVec ((P ⊙ (R 1 ⊙ R 1)).transpose.mulVec 1) +
      (2 : ℝ) • (U ⊙ livingR 1).transpose.mulVec (ρ 1))
    let V : Fin τ → ℝ := fun j => ρ 2 j - ρ 1 j ^ 2
    let Vbetween : Fin τ → ℝ := fun j => ρfix₂ j - ρ 1 j ^ 2
    let Vwithin : Fin τ → ℝ := fun j => V j - Vbetween j
    ∀ j,
      (μ j)[lifetimeOutput | MeasurableSpace.comap X MeasurableSpace.pi] =ᵐ[μ j]
        (fun ω => lifetimeOutput (meanPath ω)) ∧
      Var[lifetimeOutput; μ j] = V j ∧
      Var[(μ j)[lifetimeOutput | MeasurableSpace.comap X MeasurableSpace.pi]; μ j] =
        Vbetween j ∧
      (∀ μ' : Fin τ → Measure (RewardPath τ α),
        IsRewardProcess P (fun i s => Measure.dirac (R 1 i s)) μ' →
          Var[lifetimeOutput; μ' j] = Vbetween j) ∧
      ∫ ω, Var[lifetimeOutput; μ j | MeasurableSpace.comap X MeasurableSpace.pi] ω ∂μ j =
        Vwithin j ∧
      Var[lifetimeOutput; μ j] =
        ∫ ω, Var[lifetimeOutput; μ j | MeasurableSpace.comap X MeasurableSpace.pi] ω ∂μ j +
          Var[(μ j)[lifetimeOutput | MeasurableSpace.comap X MeasurableSpace.pi]; μ j] ∧
      Vwithin j = N.transpose.mulVec (Z.mulVec ((P ⊙ (R 2 - R 1 ⊙ R 1)).transpose.mulVec 1)) j ∧
      0 ≤ Vwithin j ∧
      (R 2 = R 1 → Vwithin j =
        N.transpose.mulVec (Z.mulVec ((P ⊙ (R 1 - R 1 ⊙ R 1)).transpose.mulVec 1)) j) ∧
      (R 2 = R 1 + R 1 ⊙ R 1 → Vwithin j =
        N.transpose.mulVec (Z.mulVec ((P ⊙ R 1).transpose.mulVec 1)) j) := by
  intro P Z R livingR N ρ X meanPath' ρfix₂ V Vbetween Vwithin j
  have h := lifetime_reproductive_output_moments τ α hτ hα U M hP hU q μ hprocess
  have hμ := hprocess.2.1 j
  have hmX := (measurable_states (τ := τ) (α := α)).comap_le
  have hL1 : Integrable lifetimeOutput (μ j) := by simpa using h.2.1 1 le_rfl j
  have hmem : MemLp lifetimeOutput 2 (μ j) :=
    (memLp_two_iff_integrable_sq hL1.aestronglyMeasurable).2 (h.2.1 2 (by norm_num) j)
  -- the variance from the first two moments
  have hvar : ∀ ν : Measure (RewardPath τ α), IsProbabilityMeasure ν →
      Integrable lifetimeOutput ν → Integrable (fun ω => lifetimeOutput ω ^ 2) ν →
        Var[lifetimeOutput; ν] =
          (∫ ω, lifetimeOutput ω ^ 2 ∂ν) - (∫ ω, lifetimeOutput ω ∂ν) ^ 2 := by
    intro ν hν h1 h2
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).2 h2)]
    rfl
  -- the moments of every process with fixed rewards
  have hfix : ∀ μ' : Fin τ → Measure (RewardPath τ α),
      IsRewardProcess P (fun i s => Measure.dirac (R 1 i s)) μ' →
        lifetimeMoments μ' 1 = ρ 1 ∧ lifetimeMoments μ' 2 = ρfix₂ ∧
          ∀ k : ℕ, 1 ≤ k → ∀ j, Integrable (fun ω => lifetimeOutput ω ^ k) (μ' j) := by
    intro μ' h'
    have h'' := lifetime_reproductive_output_moments τ α hτ hα U M hP hU _ μ' h'
    have hR1 : rewardMoments (fun i s => Measure.dirac (R 1 i s)) 1 = R 1 := by
      ext i s
      simp [rewardMoments]
    have hR2 : rewardMoments (fun i s => Measure.dirac (R 1 i s)) 2 = R 1 ⊙ R 1 := by
      ext i s
      simp [rewardMoments, Matrix.hadamard_apply, sq]
    have hm1 : lifetimeMoments μ' 1 = ρ 1 := by
      have e1 := h''.2.2.2.1
      have e2 := h.2.2.2.1
      simp only [hR1] at e1
      exact e1.trans e2.symm
    refine ⟨hm1, ?_, h''.2.1⟩
    have e := h''.2.2.2.2 2 (by norm_num)
    have hIcc : Finset.Icc 1 (2 - 1) = {1} := rfl
    simp only [hIcc, Finset.sum_singleton, Nat.reduceSub, hR1, hR2, hm1, Nat.choose_one_right,
      Nat.cast_ofNat] at e
    exact e
  have hfixμ := isRewardProcess_map_meanPath hprocess
  obtain ⟨hf1, hf2, hfint⟩ := hfix _ hfixμ
  have hce : (μ j)[lifetimeOutput | MeasurableSpace.comap X MeasurableSpace.pi] =ᵐ[μ j]
      fun ω => lifetimeOutput (meanPath q ω) := condExp_lifetimeOutput hτ hα hprocess hP hU j
  -- the first two moments of the lifetime output of the mean rewards
  have hgk : ∀ k : ℕ, 1 ≤ k → Integrable (fun ω => lifetimeOutput (meanPath q ω) ^ k) (μ j) ∧
      ∫ ω, lifetimeOutput (meanPath q ω) ^ k ∂μ j =
        lifetimeMoments (fun j => (μ j).map (meanPath q)) k j := by
    intro k hk
    have hk' := hfint k hk j
    refine ⟨(integrable_map_measure hk'.aestronglyMeasurable
      measurable_meanPath.aemeasurable).1 hk', ?_⟩
    rw [lifetimeMoments, integral_map measurable_meanPath.aemeasurable hk'.aestronglyMeasurable]
  have hg1 : Integrable (fun ω => lifetimeOutput (meanPath q ω)) (μ j) := by
    simpa using (hgk 1 le_rfl).1
  have hVg : Var[fun ω => lifetimeOutput (meanPath q ω); μ j] = Vbetween j := by
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq hg1.aestronglyMeasurable).2
      (hgk 2 (by norm_num)).1)]
    have e1 := (hgk 1 le_rfl).2
    have e2 := (hgk 2 (by norm_num)).2
    simp only [pow_one] at e1
    simp only [Pi.pow_apply]
    rw [e1, e2, hf1, hf2]
  have hlaw := integral_condVar_add_variance_condExp
    (m := MeasurableSpace.comap X MeasurableSpace.pi) hmX hmem
  have hVL : Var[lifetimeOutput; μ j] = V j := by
    rw [hvar (μ j) hμ hL1 (h.2.1 2 (by norm_num) j)]
    simp only [V, ρ, lifetimeMoments, pow_one]
  have hVce : Var[(μ j)[lifetimeOutput | MeasurableSpace.comap X MeasurableSpace.pi]; μ j] =
      Vbetween j := (variance_congr hce).trans hVg
  have hwithin : ∫ ω, Var[lifetimeOutput; μ j | MeasurableSpace.comap X MeasurableSpace.pi] ω ∂μ j =
      Vwithin j := by
    have := hlaw
    rw [hVce, hVL] at this
    simp only [Vwithin]
    linarith
  -- the within-trajectory variance from the moment formula
  have hρ2 := h.2.2.2.2 2 (by norm_num)
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := rfl
  simp only [hIcc, Finset.sum_singleton, Nat.reduceSub, Nat.choose_one_right,
    Nat.cast_ofNat] at hρ2
  have h7 : Vwithin j =
      N.transpose.mulVec (Z.mulVec ((P ⊙ (R 2 - R 1 ⊙ R 1)).transpose.mulVec 1)) j := by
    have e : ρ 2 j - ρfix₂ j =
        N.transpose.mulVec (Z.mulVec ((P ⊙ (R 2 - R 1 ⊙ R 1)).transpose.mulVec 1)) j := by
      have hρ2' : ρ 2 = N.transpose.mulVec (Z.mulVec ((P ⊙ R 2).transpose.mulVec 1) +
          (2 : ℝ) • (U ⊙ livingR 1).transpose.mulVec (ρ 1)) := hρ2
      rw [hρ2']
      exact congrFun (mulVec_formula_sub N.transpose Z P (R 2) (R 1 ⊙ R 1)
        ((2 : ℝ) • (U ⊙ livingR 1).transpose.mulVec (ρ 1))) j
    simp only [Vwithin, V, Vbetween]
    linarith
  have hnonneg : 0 ≤ Vwithin j := by
    rw [← hwithin]
    refine integral_nonneg_of_ae ?_
    exact condExp_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
  refine ⟨hce, hVL, hVce, fun μ' h' => ?_, hwithin, ?_, h7, hnonneg, fun hB => ?_, fun hPo => ?_⟩
  · obtain ⟨h1', h2', hint'⟩ := hfix μ' h'
    have hμ' := h'.2.1 j
    rw [hvar (μ' j) hμ' (by simpa using hint' 1 le_rfl j) (hint' 2 (by norm_num) j)]
    have e1 := congrFun h1' j
    have e2 := congrFun h2' j
    simp only [lifetimeMoments, pow_one] at e1 e2
    rw [e1, e2]
  · exact hlaw.symm
  · rw [h7, hB]
  · rw [h7, hPo, add_sub_cancel_right]

end Domains.Biology.Demography.LifetimeReproductiveOutputVariancePartition
