/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.MonteCarloRate

/-!
# Sampling binary co-purification matrices from spectral counts

Tucker, Loh and Berger, *A sampling framework for incorporating quantitative mass spectrometry
data in protein interaction analysis* (2013), <https://doi.org/10.1186/1471-2105-14-299>.
In “Sampling framework” and Figure 4, a count of `n` provides `n` independent chances to retain a
prey–experiment observation. This models confidence in the observation, not the probability of a
direct physical interaction. Matrices are indexed by `(prey, purification experiment)`.

Each binary realization is scored separately. Under the product law of the trials, every
positive-size ensemble mean is unbiased for the single-matrix expectation of a fixed pair's
real-valued score, and the prefix means converge almost surely to that expectation.
The optional statistic in `Hart` uses the strict Poisson tail from the Discussion (“Low rank plus
sparse matrix framework”); neither the sampling law nor the averaging results depend on it.
-/

@[expose] public section

namespace Domains.Biology.Omics.CopurificationSampling

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped unitInterval Topology

/-- Probability that at least one of `n` independent spectra is genuine when each is genuine
with probability `p`. The endpoint parameters `0` and `1` are allowed as deterministic cases. -/
noncomputable def observationProb (p : I) (n : ℕ) : I :=
  ⟨1 - (1 - (p : ℝ)) ^ n, sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2)
    (sub_le_self _ p.2.1)), sub_le_self _ (pow_nonneg (sub_nonneg.mpr p.2.2) _)⟩

@[simp] theorem observationProb_zero (p : I) : observationProb p 0 = 0 := by
  ext
  simp [observationProb]

/-- The count-one case recovers the user-specified per-spectrum probability. -/
@[simp] theorem observationProb_one (p : I) : observationProb p 1 = p := by
  ext
  simp [observationProb]

/-- For `n` independent spectra, each genuine with probability `p`, the probability that at
least one is genuine equals `observationProb p n`, including when `n = 0`. -/
theorem prob_any_genuine (p : I) (n : ℕ) :
    (randomSubsetLaw (fun _ : Fin n => p)).real {b | ∃ i, b i = true} = observationProb p n := by
  have hevent : {b : Fin n → Bool | ∃ i, b i = true} = (avoidEvent Finset.univ)ᶜ := by
    ext b
    simp [avoidEvent]
  rw [hevent, measureReal_compl (Set.toFinite _).measurableSet,
    randomSubsetLaw_real_avoidEvent]
  simp [observationProb]

/-- For fixed `0 < p < 1`, the independent-spectrum retention probability `observationProb p n`
is strictly increasing in the count `n`. -/
theorem observationProb_strictMono {p : I} (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    StrictMono (observationProb p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change 1 - (1 - (p : ℝ)) ^ n < 1 - (1 - (p : ℝ)) ^ (n + 1)
  rw [pow_succ]
  exact sub_lt_sub_left (mul_lt_of_lt_one_right (pow_pos (sub_pos.mpr hp') n)
    (sub_lt_self _ hp)) _

/-- For fixed `0 < p ≤ 1`, the independent-spectrum retention probability `observationProb p n`
tends to one as the count `n` tends to infinity. -/
theorem tendsto_observationProb {p : I} (hp : 0 < (p : ℝ)) :
    Tendsto (fun n => (observationProb p n : ℝ)) atTop (𝓝 1) := by
  simpa [observationProb] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr p.2.2) (sub_lt_self 1 hp))

/-- A binary AP-MS data set has one retention flag per prey row and experiment column. -/
abbrev BinaryMatrix (Prey Experiment : Type*) := Prey × Experiment → Bool

/-- Product law on a finite prey-by-experiment matrix: each cell `c` is sampled independently
with retention probability `observationProb p (counts c)`. -/
noncomputable def matrixLaw {R E : Type*} [Fintype R] [Fintype E]
    (p : I) (counts : R × E → ℕ) : Measure (BinaryMatrix R E) :=
  randomSubsetLaw fun c => observationProb p (counts c)

instance {R E : Type*} [Fintype R] [Fintype E] (p : I) (counts : R × E → ℕ) :
    IsProbabilityMeasure (matrixLaw p counts) := by unfold matrixLaw; infer_instance

/-- Under `matrixLaw p counts`, the probability of a specified finite binary matrix is a
product over cells. A dropped cell of count `n` contributes `(1 - p)^n`; a retained cell
contributes `1 - (1 - p)^n`. -/
theorem matrixLaw_singleton {R E : Type*} [Fintype R] [Fintype E] (p : I)
    (counts : R × E → ℕ) (B : BinaryMatrix R E) :
    (matrixLaw p counts).real {B} =
      ∏ c, if B c then 1 - (1 - (p : ℝ)) ^ counts c else (1 - (p : ℝ)) ^ counts c := by
  simpa [matrixLaw, observationProb] using
    randomSubsetLaw_real_singleton (fun c => observationProb p (counts c)) B

/-- Under `matrixLaw p counts`, the flag at cell `c` is Bernoulli with probability
`observationProb p (counts c)` of being true. -/
theorem cell_hasLaw {R E : Type*} [Fintype R] [Fintype E] (p : I) (counts : R × E → ℕ)
    (c : R × E) : HasLaw (fun B : BinaryMatrix R E => B c)
      (bernoulliMeasure true false (observationProb p (counts c))) (matrixLaw p counts) :=
  (measurePreserving_eval (fun j => bernoulliMeasure true false (observationProb p (counts j)))
    c).hasLaw

/-- Under `matrixLaw p counts`, the retention flags of all cells are mutually independent. -/
theorem cells_independent {R E : Type*} [Fintype R] [Fintype E] (p : I) (counts : R × E → ℕ) :
    iIndepFun (fun c (B : BinaryMatrix R E) => B c) (matrixLaw p counts) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)

/-- Infinite product of the same finite-matrix law `matrixLaw p counts` over trials indexed
by `ℕ`, with the spectral counts and per-spectrum probability held fixed. -/
noncomputable def trialLaw {R E : Type*} [Fintype R] [Fintype E] (p : I) (counts : R × E → ℕ) :
    Measure (ℕ → BinaryMatrix R E) :=
  Measure.infinitePi fun _ : ℕ => matrixLaw p counts

instance {R E : Type*} [Fintype R] [Fintype E] (p : I) (counts : R × E → ℕ) :
    IsProbabilityMeasure (trialLaw p counts) := by unfold trialLaw; infer_instance

/-- Under `trialLaw p counts`, the matrix at each trial `t` has law `matrixLaw p counts`. -/
theorem trial_hasLaw {R E : Type*} [Fintype R] [Fintype E] (p : I) (counts : R × E → ℕ)
    (t : ℕ) : HasLaw (fun B : ℕ → BinaryMatrix R E => B t) (matrixLaw p counts)
      (trialLaw p counts) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => matrixLaw p counts) t).hasLaw

/-- Under `trialLaw p counts`, the whole matrices at different trials are mutually independent. -/
theorem trials_independent {R E : Type*} [Fintype R] [Fintype E] (p : I) (counts : R × E → ℕ) :
    iIndepFun (fun t (B : ℕ → BinaryMatrix R E) => B t) (trialLaw p counts) :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

/-- Reported score for a fixed protein pair: average the chosen binary-data score over the first
`T` realizations. A score transformation, if desired, is included in `score` *before* averaging.
Only positive `T` is an ensemble mean; the empty prefix is totalized to zero. -/
noncomputable def ensembleScore {R E : Type*} (score : BinaryMatrix R E → ℝ)
    (B : ℕ → BinaryMatrix R E) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, score (B t)) / T

/-- For any real-valued score on a finite binary matrix and `T > 0`, the expected mean of the
first `T` scores under `trialLaw p counts` equals the expected score under `matrixLaw p counts`. -/
theorem integral_ensembleScore {R E : Type*} [Fintype R] [Fintype E] (p : I)
    (counts : R × E → ℕ) (score : BinaryMatrix R E → ℝ) {T : ℕ} (hT : 0 < T) :
    ∫ B, ensembleScore score B T ∂trialLaw p counts = ∫ b, score b ∂matrixLaw p counts := by
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hs : Integrable score (matrixLaw p counts) := .of_finite
  simp only [ensembleScore, ← Fin.sum_univ_eq_sum_range]
  simpa only [Fintype.card_fin] using
    (MathlibExt.Probability.integral_sample_mean
      (X := fun (t : Fin T) (B : ℕ → BinaryMatrix R E) => score (B t))
      (fun t => (trial_hasLaw p counts t).integrable_comp hs)
      (fun t => (trial_hasLaw p counts t).integral_comp hs.aestronglyMeasurable))

/-- For any fixed real-valued score on a finite binary matrix, the prefix means of independent
trials drawn from `matrixLaw p counts` converge, almost surely under `trialLaw p counts`, to the
expected score of one draw from `matrixLaw p counts`. -/
theorem ae_tendsto_ensembleScore {R E : Type*} [Fintype R] [Fintype E] (p : I)
    (counts : R × E → ℕ) (score : BinaryMatrix R E → ℝ) :
    ∀ᵐ B ∂trialLaw p counts, Tendsto (ensembleScore score B) atTop
      (𝓝 (∫ b, score b ∂matrixLaw p counts)) := by
  have hs : Integrable score (matrixLaw p counts) := .of_finite
  have hm : Measurable score := .of_discrete
  have hi := (trials_independent p counts).comp (fun _ => score) (fun _ => hm)
  have h := strong_law_ae_real (fun t (B : ℕ → BinaryMatrix R E) => score (B t))
    ((trial_hasLaw p counts 0).integrable_comp hs) (fun _ _ hne => hi.indepFun hne)
    (fun t => ((trial_hasLaw p counts t).identDistrib (trial_hasLaw p counts 0)).comp hm)
  exact (trial_hasLaw p counts 0).integral_comp hs.aestronglyMeasurable ▸ h

namespace Hart

/-- Hart's optional Poisson approximation, evaluated on one realization's sufficient counts:
`x` experiments contain both proteins, `nA` and `nB` count pair occurrences involving each,
and `total` counts all co-purifying pairs. The score is `none` if `nA`, `nB`, or `total` is zero.
Otherwise it is the negative logarithm of the probability of more than `x` under a Poisson law
with mean `nA * nB / total`, not an exact score for the original hypergeometric null. -/
noncomputable def poissonScore (x nA nB total : ℕ) : Option ℝ :=
  if total = 0 ∨ nA = 0 ∨ nB = 0 then none
  else some (-Real.log (1 - (poissonMeasure ((nA : NNReal) * nB / total)).real (Set.Iic x)))

/-- For positive `nA`, `nB`, and `total`, exponentiating the negative score gives the strict
upper-tail probability `P(Y > x)` for a Poisson variable `Y` with mean `nA * nB / total`. -/
theorem exp_neg_poissonScore {nA nB total : ℕ} (ha : 0 < nA) (hb : 0 < nB) (ht : 0 < total)
    (x : ℕ) : (poissonScore x nA nB total).map (fun s => Real.exp (-s)) =
      some ((poissonMeasure ((nA : NNReal) * nB / total)).real (Set.Ioi x)) := by
  let rate : NNReal := (nA : NNReal) * nB / total
  have hr : 0 < rate := by dsimp [rate]; positivity
  have hpos : 0 < (poissonMeasure rate).real (Set.Ioi x) :=
    (poissonMeasure_real_singleton_pos (x + 1) hr).trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr (Nat.lt_succ_self x)))
  have htail : (poissonMeasure rate).real (Set.Ioi x) =
      1 - (poissonMeasure rate).real (Set.Iic x) := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic]
    simp
  simp only [poissonScore, ht.ne', ha.ne', hb.ne', or_self, ite_false, Option.map_some, neg_neg]
  change some (Real.exp (Real.log (1 - (poissonMeasure rate).real (Set.Iic x)))) = _
  rw [← htail, Real.exp_log hpos]

end Hart

end Domains.Biology.Omics.CopurificationSampling
