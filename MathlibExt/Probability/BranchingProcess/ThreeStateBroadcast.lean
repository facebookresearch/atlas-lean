/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The channel, observation, Bayes and total-variation formulas and the offspring models
adapt definitions from https://github.com/openai/math (project author: OpenAI), licensed
under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The cited source files carry no separate copyright notice:
* `lean/ComparatorChallenges/ThreeStateTreeClauses.lean`, lines 11–61 and 66–83;
* `lean/ComparatorChallenges/ThreeStateSupercritical.lean`, lines 7–85.
Pinned revision: 3344da59991ed94f9ba711217b29c1d760badfa6.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-state broadcast with multiset observations

The root has a uniform spin in `Fin 3`. Conditional on a vertex's spin, the offspring count
has a state-independent law. Given the count, the children's spins are sampled independently
from the same row of the channel; their observations are then sampled independently given
those spins. The depth-zero observation is the observed spin, and at positive depth it is
the multiset of children's observations. Multiplicities are retained, but ordering and
internal spins are not observed.

The joint and marginal laws and the posterior are probability mass functions. The posterior
is uniform off the support of the marginal, where its value does not affect `expectedTV`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory.ThreeStateBroadcast

/-- A spin takes one of three values. -/
abbrev Spin := Fin 3

/-- The correlation range for which the three-state channel has nonnegative entries. -/
def Admissible (lam : ℝ) : Prop := -(1 / 2 : ℝ) ≤ lam ∧ lam ≤ 1

lemma admissible_iff {lam : ℝ} : Admissible lam ↔ -(1 / 2 : ℝ) ≤ lam ∧ lam ≤ 1 := by
  simp only [Admissible]

/-- The real transition weight from spin `i` to spin `j`. -/
def channelWeight (lam : ℝ) (i j : Spin) : ℝ :=
  if i = j then (1 + 2 * lam) / 3 else (1 - lam) / 3

lemma channelWeight_eq (lam : ℝ) (i j : Spin) :
    channelWeight lam i j = if i = j then (1 + 2 * lam) / 3 else (1 - lam) / 3 := by
  simp only [channelWeight]

lemma channelWeight_nonneg {lam : ℝ} (hlam : Admissible lam) (i j : Spin) :
    0 ≤ channelWeight lam i j := by
  rcases admissible_iff.mp hlam with ⟨hl, hu⟩
  rw [channelWeight_eq]
  split_ifs <;> linarith

lemma sum_channelWeight (lam : ℝ) (i : Spin) : ∑ j, channelWeight lam i j = 1 := by
  fin_cases i <;> simp [channelWeight_eq, Fin.sum_univ_three] <;> ring

/-- The normalized row of the three-state channel for a parent of spin `i`. -/
def channel (lam : ℝ) (hlam : Admissible lam) (i : Spin) : PMF Spin :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (channelWeight lam i j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ channelWeight_nonneg hlam i j),
      sum_channelWeight, ENNReal.ofReal_one])

lemma channel_apply (lam : ℝ) (hlam : Admissible lam) (i j : Spin) :
    channel lam hlam i j = ENNReal.ofReal (channelWeight lam i j) := by
  simp [channel]

/-- The root spin assigns mass `1/3` to each spin. -/
def uniformSpin : PMF Spin :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 3)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by norm_num : ∀ i ∈ Finset.univ,
      0 ≤ (1 / 3 : ℝ))]
    norm_num [Fin.sum_univ_three])

@[simp] lemma uniformSpin_apply (i : Spin) : uniformSpin i = ENNReal.ofReal (1 / 3) := by
  simp [uniformSpin]

lemma channel_zero (h : Admissible 0) (i : Spin) : channel 0 h i = uniformSpin := by
  ext j
  rw [channel_apply, uniformSpin_apply, channelWeight_eq]
  split_ifs <;> norm_num

lemma channel_one (h : Admissible 1) (i : Spin) : channel 1 h i = PMF.pure i := by
  ext j
  rw [channel_apply, channelWeight_eq, PMF.pure_apply]
  by_cases e : i = j
  · subst j
    norm_num
  · simp [e, Ne.symm e]

/-- The type of observations at a prescribed depth. Use `Observation.leaf` and
`Observation.node` to identify its values at depth zero and successor depths. -/
def Observation : ℕ → Type
  | 0 => Spin
  | h + 1 => Multiset (Observation h)

/-- At depth zero, the observation is exactly the spin. -/
def Observation.leaf : Spin ≃ Observation 0 := Equiv.refl _

/-- At successor depth, the observation is the multiset of observations one depth lower. -/
def Observation.node (h : ℕ) : Multiset (Observation h) ≃ Observation (h + 1) := Equiv.refl _

instance (h : ℕ) : Countable (Observation h) := by
  induction h with
  | zero => change Countable Spin; infer_instance
  | succ h ih => change Countable (Multiset (Observation h)); infer_instance

/-- The multiset of `n` independent draws from `p`. In the successor case the new draw
and the multiset of remaining draws are sampled separately before insertion. -/
def iidMultiset {α : Type*} (p : PMF α) : ℕ → PMF (Multiset α)
  | 0 => PMF.pure 0
  | n + 1 => p.bind fun a ↦ (iidMultiset p n).map (Multiset.cons a)

@[simp] lemma iidMultiset_zero {α : Type*} (p : PMF α) : iidMultiset p 0 = PMF.pure 0 := by
  simp only [iidMultiset]

lemma iidMultiset_succ {α : Type*} (p : PMF α) (n : ℕ) :
    iidMultiset p (n + 1) = p.bind fun a ↦ (iidMultiset p n).map (Multiset.cons a) := by
  simp only [iidMultiset]

@[simp] lemma iidMultiset_map_card {α : Type*} (p : PMF α) (n : ℕ) :
    (iidMultiset p n).map Multiset.card = PMF.pure n := by
  induction n with
  | zero => simp [PMF.pure_map]
  | succ n ih =>
    rw [iidMultiset_succ, PMF.map_bind]
    have h (a : α) : ((iidMultiset p n).map (Multiset.cons a)).map Multiset.card =
        PMF.pure (n + 1) := by
      rw [PMF.map_comp]
      change (iidMultiset p n).map (fun m ↦ (a ::ₘ m).card) = _
      simp only [Multiset.card_cons]
      change (iidMultiset p n).map (Nat.succ ∘ Multiset.card) = _
      rw [← PMF.map_comp, ih, PMF.pure_map]
    simp only [h, PMF.bind_const]

lemma iidMultiset_apply_eq_zero_of_card_ne {α : Type*} (p : PMF α) {n : ℕ} {m : Multiset α}
    (hm : m.card ≠ n) : iidMultiset p n m = 0 := by
  by_contra hp
  have hs : m ∈ (iidMultiset p n).support := by simpa using hp
  have hc : m.card ∈ ((iidMultiset p n).map Multiset.card).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨m, hs, rfl⟩
  simp [hm] at hc

/-- The Poisson offspring law for any nonnegative rate. -/
def poissonOffspring (d : ℝ≥0) : PMF ℕ := (poissonMeasure d).toPMF

lemma poissonOffspring_apply (d : ℝ≥0) (n : ℕ) :
    poissonOffspring d n = ENNReal.ofReal (Real.exp (-(d : ℝ)) * (d : ℝ) ^ n / n.factorial) := by
  rw [poissonOffspring, MeasureTheory.Measure.toPMF_apply, poissonMeasure_singleton]

@[simp] lemma poissonOffspring_zero : poissonOffspring 0 = PMF.pure 0 := by
  ext n
  cases n <;> simp [poissonOffspring_apply, PMF.pure_apply]

/-- Conditional observation law given the spin of the root. An offspring law `PMF.pure b`
gives fixed branching, and `poissonOffspring d` gives Poisson branching. -/
def observationLaw (lam : ℝ) (hlam : Admissible lam) (offspring : PMF ℕ) :
    (h : ℕ) → Spin → PMF (Observation h)
  | 0, i => PMF.pure (Observation.leaf i)
  | h + 1, i => offspring.bind fun n ↦
      (iidMultiset ((channel lam hlam i).bind (observationLaw lam hlam offspring h)) n).map
        (Observation.node h)

@[simp] lemma observationLaw_zero (lam : ℝ) (hlam : Admissible lam) (offspring : PMF ℕ) (i : Spin) :
    observationLaw lam hlam offspring 0 i = PMF.pure (Observation.leaf i) := by
  simp only [observationLaw]

/-- The conditional observation law first mixes over the offspring count. For each count,
the distribution of one child's observation mixes over its spin before taking independent draws. -/
lemma observationLaw_succ (lam : ℝ) (hlam : Admissible lam) (offspring : PMF ℕ)
    (h : ℕ) (i : Spin) :
    observationLaw lam hlam offspring (h + 1) i =
      offspring.bind fun n ↦
        (iidMultiset ((channel lam hlam i).bind (observationLaw lam hlam offspring h)) n).map
          (Observation.node h) := by
  simp only [observationLaw]

/-- The observed number of children has exactly the specified offspring law, for every root spin. -/
lemma observationLaw_map_card (lam : ℝ) (hlam : Admissible lam) (offspring : PMF ℕ)
    (h : ℕ) (i : Spin) :
    (observationLaw lam hlam offspring (h + 1) i).map
      (fun o ↦ ((Observation.node h).symm o).card) = offspring := by
  rw [observationLaw_succ, PMF.map_bind]
  have hmap (n : ℕ) : (((iidMultiset ((channel lam hlam i).bind
      (observationLaw lam hlam offspring h)) n).map (Observation.node h)).map
      (fun o ↦ ((Observation.node h).symm o).card)) = PMF.pure n := by
    rw [PMF.map_comp]
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using
      iidMultiset_map_card ((channel lam hlam i).bind (observationLaw lam hlam offspring h)) n
  simp only [hmap, PMF.bind_pure]

/-- A given multiset can arise only from its own cardinality in the offspring mixture. -/
lemma observationLaw_node_apply (lam : ℝ) (hlam : Admissible lam) (offspring : PMF ℕ) (h : ℕ)
    (i : Spin) (m : Multiset (Observation h)) :
    observationLaw lam hlam offspring (h + 1) i (Observation.node h m) = offspring m.card *
      iidMultiset ((channel lam hlam i).bind (observationLaw lam hlam offspring h)) m.card m := by
  classical
  have hmap (n : ℕ) :
      ((iidMultiset ((channel lam hlam i).bind (observationLaw lam hlam offspring h)) n).map
        (Observation.node h)) (Observation.node h m) =
      iidMultiset ((channel lam hlam i).bind (observationLaw lam hlam offspring h)) n m := by
    rw [PMF.map_apply, tsum_eq_single m]
    · simp
    · intro x hx
      simp [Ne.symm hx]
  rw [observationLaw_succ, PMF.bind_apply, tsum_eq_single m.card]
  · rw [hmap]
  · intro n hn
    rw [hmap, iidMultiset_apply_eq_zero_of_card_ne _ (Ne.symm hn), mul_zero]

/-- With no offspring, every positive-depth observation is the empty multiset. -/
lemma observationLaw_no_offspring (lam : ℝ) (hlam : Admissible lam) (h : ℕ) (i : Spin) :
    observationLaw lam hlam (PMF.pure 0) (h + 1) i = PMF.pure (Observation.node h 0) := by
  rw [observationLaw_succ, PMF.pure_bind, iidMultiset_zero, PMF.pure_map]

/-- At zero correlation the conditional laws at every positive depth are independent of the
root spin. -/
lemma observationLaw_zeroCorrelation (hlam : Admissible 0) (offspring : PMF ℕ) (h : ℕ)
    (i j : Spin) : observationLaw 0 hlam offspring (h + 1) i =
      observationLaw 0 hlam offspring (h + 1) j := by
  simp only [observationLaw_succ, channel_zero]

section Bayes

variable {α : Type*}

/-- Sample a uniform root spin and then an observation conditional on that spin. -/
def joint (law : Spin → PMF α) : PMF (Spin × α) :=
  uniformSpin.bind fun i ↦ (law i).map (fun o ↦ (i, o))

/-- The observation marginal, obtained by forgetting the root spin. -/
def marginal (law : Spin → PMF α) : PMF α := uniformSpin.bind law

lemma joint_apply (law : Spin → PMF α) (i : Spin) (o : α) :
    joint law (i, o) = uniformSpin i * law i o := by
  classical
  rw [joint, PMF.bind_apply, tsum_eq_single i]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single o]
    · simp
    · intro x hx
      simp [Ne.symm hx]
  · intro j hj
    simp [PMF.map_apply, Ne.symm hj]

lemma marginal_apply (law : Spin → PMF α) (o : α) :
    marginal law o = ∑ i, uniformSpin i * law i o := by
  rw [marginal, PMF.bind_apply, tsum_fintype]

@[simp] lemma joint_map_fst (law : Spin → PMF α) : (joint law).map Prod.fst = uniformSpin := by
  rw [joint, PMF.map_bind]
  simp only [PMF.map_comp]
  change (uniformSpin.bind fun i ↦ (law i).map (Function.const α i)) = _
  simp only [PMF.map_const, PMF.bind_pure]

@[simp] lemma joint_map_snd (law : Spin → PMF α) : (joint law).map Prod.snd = marginal law := by
  rw [joint, marginal, PMF.map_bind]
  simp only [PMF.map_comp]
  change (uniformSpin.bind fun i ↦ (law i).map id) = _
  simp only [PMF.map_id]

lemma sum_joint_apply (law : Spin → PMF α) (o : α) :
    ∑ i, joint law (i, o) = marginal law o := by
  simp only [joint_apply, marginal_apply]

/-- The conditional law of the root. At a zero-mass observation take the uniform prior. -/
def posterior (law : Spin → PMF α) (o : α) : PMF Spin :=
  if h : marginal law o = 0 then uniformSpin else
    PMF.normalize (fun i ↦ joint law (i, o))
      (by simpa only [tsum_fintype, sum_joint_apply] using h)
      (by simpa only [tsum_fintype, sum_joint_apply] using (marginal law).apply_ne_top o)

lemma posterior_of_marginal_eq_zero (law : Spin → PMF α) {o : α} (h : marginal law o = 0) :
    posterior law o = uniformSpin := by
  simp only [posterior, dite_eq_left h]

/-- Bayes' formula on the support of the observation marginal. -/
lemma posterior_apply_of_marginal_ne_zero (law : Spin → PMF α) {o : α}
    (h : marginal law o ≠ 0) (i : Spin) :
    posterior law o i = joint law (i, o) / marginal law o := by
  rw [posterior, dite_eq_right h, PMF.normalize_apply, tsum_fintype, sum_joint_apply,
    div_eq_mul_inv]

/-- The joint mass factors as posterior mass times observation mass, even off the support. -/
lemma posterior_mul_marginal (law : Spin → PMF α) (o : α) (i : Spin) :
    posterior law o i * marginal law o = joint law (i, o) := by
  by_cases h : marginal law o = 0
  · have hj : joint law (i, o) ≤ marginal law o := by
      rw [← sum_joint_apply]
      exact Finset.single_le_sum (f := fun j ↦ joint law (j, o))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    rw [h, mul_zero]
    exact (nonpos_iff_eq_zero.mp (h ▸ hj)).symm
  · rw [posterior_apply_of_marginal_ne_zero law h, div_eq_mul_inv, mul_assoc,
      ENNReal.inv_mul_cancel h ((marginal law).apply_ne_top o), mul_one]

/-- The marginal-weighted half-L1 distance from the uniform prior at one observation. -/
def tvContribution (law : Spin → PMF α) (o : α) : ℝ :=
  (marginal law o).toReal * ((∑ i, |(posterior law o i).toReal - (uniformSpin i).toReal|) / 2)

lemma tvContribution_eq (law : Spin → PMF α) (o : α) :
    tvContribution law o = (marginal law o).toReal *
      ((∑ i, |(posterior law o i).toReal - (uniformSpin i).toReal|) / 2) := by
  simp only [tvContribution]

lemma tvContribution_of_marginal_eq_zero (law : Spin → PMF α) {o : α} (h : marginal law o = 0) :
    tvContribution law o = 0 := by
  simp [tvContribution_eq, h]

lemma tvContribution_nonneg (law : Spin → PMF α) (o : α) : 0 ≤ tvContribution law o := by
  rw [tvContribution_eq]
  positivity

private lemma sum_pmf_toReal (p : PMF Spin) : ∑ i, (p i).toReal = 1 := by
  have hs : ∑ i, p i = 1 := by
    rw [← p.tsum_coe, tsum_fintype]
  rw [← ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top i), hs, ENNReal.toReal_one]

lemma tvContribution_le_marginal (law : Spin → PMF α) (o : α) :
    tvContribution law o ≤ (marginal law o).toReal := by
  rw [tvContribution_eq]
  apply mul_le_of_le_one_right ENNReal.toReal_nonneg
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ ∑ i, ((posterior law o i).toReal + (uniformSpin i).toReal) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_le]
      have hp : 0 ≤ (posterior law o i).toReal := ENNReal.toReal_nonneg
      have hu : 0 ≤ (uniformSpin i).toReal := ENNReal.toReal_nonneg
      constructor <;> linarith
    _ = 1 * 2 := by rw [Finset.sum_add_distrib, sum_pmf_toReal, sum_pmf_toReal]; norm_num

/-- The weighted total variations are summable, including for Poisson branching. -/
lemma summable_tvContribution (law : Spin → PMF α) : Summable (tvContribution law) := by
  apply Summable.of_nonneg_of_le (tvContribution_nonneg law) (tvContribution_le_marginal law)
  apply ENNReal.summable_toReal
  rw [(marginal law).tsum_coe]
  exact ENNReal.one_ne_top

/-- Expected half-L1 total variation of the root posterior from its uniform prior. -/
def expectedTV (law : Spin → PMF α) : ℝ := ∑' o, tvContribution law o

lemma expectedTV_eq_tsum (law : Spin → PMF α) : expectedTV law = ∑' o, tvContribution law o := by
  simp only [expectedTV]

/-- A law that does not depend on the root spin gives no advantage. -/
lemma expectedTV_const (law : PMF α) : expectedTV (fun _ : Spin ↦ law) = 0 := by
  have hm : marginal (fun _ : Spin ↦ law) = law := by
    rw [marginal, PMF.bind_const]
  have hp (o : α) : posterior (fun _ : Spin ↦ law) o = uniformSpin := by
    by_cases ho : law o = 0
    · apply posterior_of_marginal_eq_zero
      rw [hm, ho]
    · ext i
      rw [posterior_apply_of_marginal_ne_zero _ (by rwa [hm]), hm, joint_apply,
        div_eq_mul_inv, mul_assoc, mul_comm (law o) (law o)⁻¹,
        ENNReal.inv_mul_cancel ho (law.apply_ne_top o), mul_one]
  simp [expectedTV_eq_tsum, tvContribution_eq, hp]

end Bayes

/-- Reconstruction advantage for the finite-depth three-state tree broadcast. The root is
uniform and the channel has stay probability `(1 + 2 * lam) / 3` and probability
`(1 - lam) / 3` of each other spin. At each vertex the number of children follows the given
state-independent offspring law (in particular, fixed or Poisson), and conditional on the
parent and count their spins are drawn independently. The depth-zero observation is the
spin; at successor depth it is the multiset of child observations. The advantage averages
the half-L1 distance between the Bayes posterior and the uniform prior, weighting each
observation by its marginal mass. Observations of zero mass contribute zero. -/
def advantage (lam : ℝ) (hlam : Admissible lam) (offspring : PMF ℕ) (h : ℕ) : ℝ :=
  expectedTV (observationLaw lam hlam offspring h)

lemma advantage_eq_expectedTV (lam : ℝ) (hlam : Admissible lam) (offspring : PMF ℕ) (h : ℕ) :
    advantage lam hlam offspring h = expectedTV (observationLaw lam hlam offspring h) := by
  simp only [advantage]

end ProbabilityTheory.ThreeStateBroadcast
