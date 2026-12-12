/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.Probability.Distributions.Multinomial

/-!
# Mutation-additive multinomial logistic model of lineage growth

Pathogen genomes are clustered into lineages `c`, and `X c k` records whether lineage `c`
carries the amino-acid substitution `k`. In region `r` at time `t`, the counts of sequenced
genomes per lineage are multinomial with total `n r t` and lineage shares

`p r t c = exp (a r c + b r c * t) / ∑ c', exp (a r c' + b r c' * t)`,

with region-specific intercepts `a r c` (introduction times and initial prevalence) and
region-specific growth rates `b r c`. The growth rates are shrunk hierarchically toward the
lineage-level growth rate `b c = ∑ k, X c k * β k`, where `β k` is the additive effect of
substitution `k` on the exponential growth rate. The relative fitness of lineage `c` against
`c'` is the growth-rate difference `b c - b c'`. The page fixes the hierarchical structure and
calls the prior regularizing, without giving its form. The posterior below therefore keeps the
structure: the log-prior adds a shrinkage penalty `ρ (b r c - ∑ k, X c k * β k)` for every
region and lineage, where `ρ` is any penalty strictly largest at zero deviation
(`ShrinkagePenalty`), to a remaining log-prior on the intercepts and the substitution effects.
The source's supplement places a Normal prior around the lineage-level rate on the region
slopes (its model without substitution features is `b r c ~ Normal (b' c, σ₄)`, with `b' c` a
free lineage-level rate there) and a Laplace prior with a fixed scale on the substitution
effects; `ShrinkagePenalty.gaussian`, `ShrinkagePenalty.laplace` and `laplaceEffectLogPrior` are
these penalties for fixed scales, up to additive constants. The scales `σ` and `s` are fixed
numbers here: the source's latent scales `σ₁`, `σ₂`, `σ₄` and their weak priors are not modelled.
Stochastic variational inference is an algorithm for this posterior and is not modelled here.

## Main definitions

* `mutationGrowth`, `lineageGrowth`, `relativeFitness`: the additive growth rate of a
  mutation content, of a lineage, and the growth-rate difference of two lineages.
* `Params`, `Params.share`: region intercepts and growth rates, substitution effects, and the
  multinomial lineage shares.
* `predictedGrowth`: the predicted growth rate of a not yet observed mutation content.
* `Params.observationLaw`, `logLikelihood`, `ShrinkagePenalty`, `hierarchicalLogPrior`,
  `logPosterior`: the
  multinomial observation law, the log-likelihood of a family of observed region/time count
  vectors, the shrinkage of the region-specific growth rates toward the additive lineage-level
  rates, and the log-posterior.

## Main results

* `Params.log_share_div_share`: the log prevalence ratio of two lineages in one region is
  affine in time.
* `Params.share_div_add_share`: the model reduces pairwise to logistic replacement.
* `Params.softmax_score_add`, `Params.share_mul_factor`, `Params.share_add_trend`,
  `logLikelihood_add_trend`: a trend shared by all lineages of a region cancels from the shares
  and from the likelihood.
* `hierarchicalLogPrior_le`, `hierarchicalLogPrior_eq_iff`: the shrinkage term is at most its
  value `#Reg * (#Lin * ρ.penalty 0)` at zero deviation, and attains it exactly when every
  region-specific growth rate equals the additive lineage-level rate.
* `mutationGrowth_update_true`: the growth effects of substitutions add.

## References

* F. Obermeyer, M. Jankowiak, N. Barkas, S. F. Schaffner et al., "Analysis of 6.4 million
  SARS-CoV-2 genomes identifies mutations associated with fitness", Science 376 (2022),
  main text (model description and fig. S1) and Supplementary Materials (model specification),
  https://doi.org/10.1126/science.abm1208
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.LineageGrowth

open Finset ProbabilityTheory

/-- The additive growth rate of a mutation content `x : Sub → Bool` (`x k = true` if the
substitution `k` is present) under substitution effects `β`: the sum of `β k` over the
present substitutions. A lineage not yet observed with mutation content `x` has predicted growth
rate `mutationGrowth x βhat`. There is no interaction between substitutions. -/
def mutationGrowth {Sub : Type*} [Fintype Sub] (x : Sub → Bool) (β : Sub → ℝ) : ℝ :=
  ∑ k, if x k then β k else 0

/-- The lineage-level growth rate `b c = ∑ k, X c k * β k` of lineage `c`, where `X c k` records
whether the lineage carries substitution `k`. -/
def lineageGrowth {Lin Sub : Type*} [Fintype Sub] (X : Lin → Sub → Bool) (β : Sub → ℝ)
    (c : Lin) : ℝ :=
  mutationGrowth (X c) β

/-- The predicted growth rate of a lineage not yet observed, with mutation content `x`, from
estimated substitution effects `βhat`: `∑ k, x k * βhat k`. For an observed lineage with content
`X c` and the model's effects this is `lineageGrowth X β c`. -/
def predictedGrowth {Sub : Type*} [Fintype Sub] (x : Sub → Bool) (βhat : Sub → ℝ) : ℝ :=
  mutationGrowth x βhat

/-- The predicted growth rate of an observed lineage is its lineage-level growth rate. -/
theorem predictedGrowth_X {Lin Sub : Type*} [Fintype Sub] (X : Lin → Sub → Bool) (β : Sub → ℝ)
    (c : Lin) : predictedGrowth (X c) β = lineageGrowth X β c :=
  rfl

/-- The relative fitness of lineage `c` against lineage `c'` is the difference of their
lineage-level growth rates. -/
def relativeFitness {Lin Sub : Type*} [Fintype Sub] (X : Lin → Sub → Bool) (β : Sub → ℝ)
    (c c' : Lin) : ℝ :=
  lineageGrowth X β c - lineageGrowth X β c'

/-- Adding a substitution `k` absent from `x` raises the growth rate by its effect `β k`: the
effects of substitutions are additive, with no epistasis. -/
theorem mutationGrowth_update_true {Sub : Type*} [Fintype Sub] [DecidableEq Sub]
    (x : Sub → Bool) (β : Sub → ℝ) (k : Sub) (hk : x k = false) :
    mutationGrowth (Function.update x k true) β = mutationGrowth x β + β k := by
  unfold mutationGrowth
  rw [← Finset.add_sum_erase _ _ (mem_univ k),
    ← Finset.add_sum_erase _ (fun j => if x j then β j else 0) (mem_univ k)]
  have h : ∑ j ∈ univ.erase k, (if Function.update x k true j then β j else 0) =
      ∑ j ∈ univ.erase k, (if x j then β j else 0) :=
    Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h]
  simp [hk]
  ring

/-- The relative fitness of two lineages is the sum of the effects of the substitutions on which
they differ, counted with sign: `∑ k, (X c k - X c' k) * β k`. -/
theorem relativeFitness_eq_sum {Lin Sub : Type*} [Fintype Sub] (X : Lin → Sub → Bool)
    (β : Sub → ℝ) (c c' : Lin) :
    relativeFitness X β c c' =
      ∑ k, ((if X c k then (1 : ℝ) else 0) - if X c' k then 1 else 0) * β k := by
  unfold relativeFitness lineageGrowth mutationGrowth
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

variable {Reg Lin Sub : Type*}

/-- The parameters of the model: for every region `r` and lineage `c` an intercept `a r c` and a
growth rate `b r c`, and for every substitution `k` its additive effect `β k` on the growth
rate. -/
structure Params (Reg Lin Sub : Type*) where
  /-- Region-specific intercept `a r c`, encoding the introduction time and initial prevalence
  of lineage `c` in region `r`. -/
  intercept : Reg → Lin → ℝ
  /-- Region-specific growth rate `b r c` of lineage `c` in region `r`. -/
  growth : Reg → Lin → ℝ
  /-- Additive effect `β k` of substitution `k` on the exponential growth rate. -/
  effect : Sub → ℝ

namespace Params

/-- The score `a r c + b r c * t` of lineage `c` in region `r` at time `t`: the logarithm of its
incidence up to a factor that is common to all lineages. -/
def score (θ : Params Reg Lin Sub) (r : Reg) (t : ℝ) (c : Lin) : ℝ :=
  θ.intercept r c + θ.growth r c * t

/-- The share `p r t c = exp (a r c + b r c * t) / ∑ c', exp (a r c' + b r c' * t)` of lineage `c`
among the genomes sampled in region `r` at time `t`: the softmax of the scores. -/
def share [Fintype Lin] (θ : Params Reg Lin Sub) (r : Reg) (t : ℝ) (c : Lin) : ℝ :=
  Real.softmax (θ.score r t) c

section Fintype

variable [Fintype Lin] [Nonempty Lin] (θ : Params Reg Lin Sub) (r : Reg) (t : ℝ)

/-- Every lineage has a positive share. -/
theorem share_pos (c : Lin) : 0 < θ.share r t c :=
  Real.softmax_pos _ c

/-- The shares of all lineages in a region at a time sum to one. -/
theorem sum_share : ∑ c, θ.share r t c = 1 :=
  Real.sum_softmax _

/-- The log prevalence ratio of two lineages in one region is affine in time:
`log (p c / p c') = (a c - a c') + (b c - b c') * t`. -/
theorem log_share_div_share (c c' : Lin) :
    Real.log (θ.share r t c / θ.share r t c') =
      (θ.intercept r c - θ.intercept r c') + (θ.growth r c - θ.growth r c') * t := by
  rw [Real.log_div (θ.share_pos r t c).ne' (θ.share_pos r t c').ne']
  unfold share
  rw [Real.log_softmax, Real.log_softmax]
  simp only [score]
  ring

/-- The difference of log shares of two lineages, in the form
`(a c - a c') + (b c - b c') * t`. -/
theorem log_share_sub_log_share (c c' : Lin) :
    Real.log (θ.share r t c) - Real.log (θ.share r t c') =
      (θ.intercept r c - θ.intercept r c') + (θ.growth r c - θ.growth r c') * t := by
  rw [← θ.log_share_div_share r t c c',
    Real.log_div (θ.share_pos r t c).ne' (θ.share_pos r t c').ne']

/-- **Pairwise reduction to logistic replacement.** The share of lineage `c` among the two
lineages `c` and `c'` is the logistic function of the log prevalence ratio:
`p c / (p c + p c') = sigmoid ((a c - a c') + (b c - b c') * t)`. -/
theorem share_div_add_share (c c' : Lin) :
    θ.share r t c / (θ.share r t c + θ.share r t c') =
      Real.sigmoid ((θ.intercept r c - θ.intercept r c') +
        (θ.growth r c - θ.growth r c') * t) := by
  have hS := Real.sum_exp_pos (θ.score r t)
  have h1 : θ.share r t c / (θ.share r t c + θ.share r t c') =
      Real.exp (θ.score r t c) / (Real.exp (θ.score r t c) + Real.exp (θ.score r t c')) := by
    unfold share Real.softmax
    have h2 := (Real.exp_pos (θ.score r t c))
    have h3 := (Real.exp_pos (θ.score r t c'))
    field_simp
  rw [h1, Real.sigmoid_def]
  have hz : (θ.intercept r c - θ.intercept r c') + (θ.growth r c - θ.growth r c') * t =
      θ.score r t c - θ.score r t c' := by
    simp only [score]
    ring
  rw [hz, neg_sub, Real.exp_sub]
  have h2 := (Real.exp_pos (θ.score r t c))
  have h3 := (Real.exp_pos (θ.score r t c'))
  field_simp

omit [Nonempty Lin] in
/-- A common additive term in the scores of all lineages of a region, such as the log of a
trend shared by all lineages, cancels from the shares, whatever its value. -/
theorem softmax_score_add (g : ℝ) (c : Lin) :
    Real.softmax (fun c' => θ.score r t c' + g) c = θ.share r t c :=
  Real.softmax_add_const _ _ _

omit [Nonempty Lin] in
/-- A positive factor shared by all lineages, such as an arbitrary positive epidemic trend
`T`, cancels from the normalized exponentials: the lineage incidences `exp (a + b * t) * T` have
the same shares. -/
theorem share_mul_factor {T : ℝ} (hT : 0 < T) (c : Lin) :
    Real.exp (θ.score r t c) * T / ∑ c', Real.exp (θ.score r t c') * T = θ.share r t c := by
  rw [← Finset.sum_mul]
  exact mul_div_mul_right _ _ hT.ne'

omit [Nonempty Lin] in
/-- A log-affine growth trend shared by all lineages of a region cancels from the shares:
adding the same `α r` to every intercept and the same `γ r` to every growth rate of region `r`
leaves the shares unchanged. The shared trend `exp (α r + γ r * t)` is the log-affine case of
`softmax_score_add` and `share_mul_factor`, and it keeps the form of the model. -/
theorem share_add_trend (α γ : Reg → ℝ) (c : Lin) :
    ({ θ with
        intercept := fun r' c' => θ.intercept r' c' + α r',
        growth := fun r' c' => θ.growth r' c' + γ r' } : Params Reg Lin Sub).share r t c =
      θ.share r t c := by
  unfold share
  rw [← Real.softmax_add_const (θ.score r t) (α r + γ r * t) c]
  congr 1
  funext c'
  simp only [score]
  ring

/-- For every region and time, the observation law of the counts of the lineages is the
multinomial law with total `N` and cell probabilities the lineage shares. -/
def observationLaw [DecidableEq Lin] (N : ℕ) : PMF (Lin → ℕ) :=
  multinomial N (θ.share r t) (fun c => (θ.share_pos r t c).le) (θ.sum_share r t)

/-- The mass of the observation law at `y` is the real multinomial mass of `y`. -/
theorem observationLaw_apply [DecidableEq Lin] (N : ℕ) (y : Lin → ℕ) :
    (θ.observationLaw r t N) y = ENNReal.ofReal (multinomialReal N (θ.share r t) y) :=
  multinomial_apply _ _ _

/-- The probability that `N` sequenced genomes of region `r` at time `t` have lineage counts `y`
with `∑ c, y c = N` is `N! / ∏ c, y c ! * ∏ c, p c ^ y c`. -/
theorem observationLaw_apply_of_sum_eq [DecidableEq Lin] {N : ℕ} {y : Lin → ℕ}
    (h : ∑ c, y c = N) :
    (θ.observationLaw r t N) y = ENNReal.ofReal
      ((N.factorial : ℝ) / (∏ c, ((y c).factorial : ℝ)) * ∏ c, θ.share r t c ^ y c) := by
  rw [observationLaw_apply, multinomialReal_eq_factorial_div h]

/-- Counts whose total is not `N` have probability zero. -/
theorem observationLaw_apply_of_sum_ne [DecidableEq Lin] {N : ℕ} {y : Lin → ℕ}
    (h : ∑ c, y c ≠ N) : (θ.observationLaw r t N) y = 0 := by
  rw [observationLaw_apply, multinomialReal_of_sum_ne h, ENNReal.ofReal_zero]

end Fintype

end Params

/-- Counts of sequenced genomes per lineage in a family of observations: observation `i` was
made in region `region i` at time `time i`, with lineage counts `counts i c`. Its total is
`n r t = ∑ c, counts i c`. -/
structure Data (ι Reg Lin : Type*) where
  /-- The region of an observation. -/
  region : ι → Reg
  /-- The sampling time of an observation. -/
  time : ι → ℝ
  /-- The counts `y` of sequenced genomes per lineage of an observation. -/
  counts : ι → Lin → ℕ

variable {ι : Type*}

/-- The log-likelihood of a finite family of observations, each multinomial with its own total
`n = ∑ c, y c` and the lineage shares of its region and time, the observations being
independent given the parameters. -/
def logLikelihood [Fintype ι] [Fintype Lin] (D : Data ι Reg Lin)
    (θ : Params Reg Lin Sub) : ℝ :=
  ∑ i, Real.log (multinomialReal (∑ c, D.counts i c) (θ.share (D.region i) (D.time i))
    (D.counts i))

/-- The deviation `b r c - ∑ k, X c k * β k` of the region-specific growth rate from the
lineage-level growth rate, the quantity that the hierarchical prior shrinks toward zero. -/
def Params.growthDeviation [Fintype Sub] (θ : Params Reg Lin Sub) (X : Lin → Sub → Bool)
    (r : Reg) (c : Lin) : ℝ :=
  θ.growth r c - lineageGrowth X θ.effect c

/-- The Normal log-density penalty `-x ^ 2 / (2 * σ ^ 2)` for a deviation `x` with fixed
scale `σ`, up to an additive constant that depends only on `σ`. -/
def gaussianLogPenalty (σ x : ℝ) : ℝ :=
  -(x ^ 2) / (2 * σ ^ 2)

/-- The Laplace log-density penalty `-|x| / s` for a value `x` with fixed scale `s`, up to an
additive constant that depends only on `s`. -/
def laplaceLogPenalty (s x : ℝ) : ℝ :=
  -|x| / s

/-- A Laplace prior with scale `s` on the substitution effects, as the sparse regression prior
of the source, up to an additive constant that depends only on `s`. -/
def laplaceEffectLogPrior {Sub : Type*} [Fintype Sub] (s : ℝ) (β : Sub → ℝ) : ℝ :=
  ∑ k, laplaceLogPenalty s (β k)

/-- A Normal penalty with nonzero scale is strictly largest at zero deviation. -/
theorem gaussianLogPenalty_lt {σ x : ℝ} (hσ : σ ≠ 0) (hx : x ≠ 0) :
    gaussianLogPenalty σ x < gaussianLogPenalty σ 0 := by
  unfold gaussianLogPenalty
  have h1 : 0 < x ^ 2 := by positivity
  have h2 : 0 < 2 * σ ^ 2 := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div]
  exact div_neg_of_neg_of_pos (by linarith) h2

/-- A Laplace penalty with positive scale is strictly largest at zero. -/
theorem laplaceLogPenalty_lt {s x : ℝ} (hs : 0 < s) (hx : x ≠ 0) :
    laplaceLogPenalty s x < laplaceLogPenalty s 0 := by
  unfold laplaceLogPenalty
  simp only [abs_zero, neg_zero, zero_div]
  exact div_neg_of_neg_of_pos (by simpa using abs_pos.2 hx) hs

/-- A regularizing penalty on the deviation of a region-specific growth rate from its additive
lineage-level rate: a function that is strictly largest at zero deviation. A constant function is
excluded, since it would not shrink anything. -/
structure ShrinkagePenalty where
  /-- The log-prior penalty of a deviation. -/
  penalty : ℝ → ℝ
  /-- The penalty is strictly largest at zero deviation. -/
  lt_zero : ∀ x, x ≠ 0 → penalty x < penalty 0

/-- The Normal shrinkage penalty with a nonzero scale. -/
def ShrinkagePenalty.gaussian (σ : ℝ) (hσ : σ ≠ 0) : ShrinkagePenalty where
  penalty := gaussianLogPenalty σ
  lt_zero _ hx := gaussianLogPenalty_lt hσ hx

/-- The Laplace shrinkage penalty with a positive scale. -/
def ShrinkagePenalty.laplace (s : ℝ) (hs : 0 < s) : ShrinkagePenalty where
  penalty := laplaceLogPenalty s
  lt_zero _ hx := laplaceLogPenalty_lt hs hx

/-- The log-prior term of the hierarchy: each region-specific growth rate is shrunk toward the
additive lineage-level rate `∑ k, X c k * β k` by the penalty `ρ` of its deviation. -/
def hierarchicalLogPrior [Fintype Reg] [Fintype Lin] [Fintype Sub] (X : Lin → Sub → Bool)
    (ρ : ShrinkagePenalty) (θ : Params Reg Lin Sub) : ℝ :=
  ∑ r, ∑ c, ρ.penalty (θ.growthDeviation X r c)

/-- The log-posterior: the log-likelihood, the hierarchical shrinkage of the region-specific
growth rates toward the additive lineage-level rates, and a remaining log-prior on the
intercepts and the substitution effects, which cannot see the region-specific growth rates.
The substitution effects `β` enter the posterior through the shrinkage term, whose penalty is
strictly largest at zero deviation. -/
def logPosterior [Fintype ι] [Fintype Reg] [Fintype Lin] [Fintype Sub] (X : Lin → Sub → Bool)
    (ρ : ShrinkagePenalty) (logPriorRest : (Reg → Lin → ℝ) → (Sub → ℝ) → ℝ)
    (D : Data ι Reg Lin) (θ : Params Reg Lin Sub) : ℝ :=
  logLikelihood D θ + hierarchicalLogPrior X ρ θ + logPriorRest θ.intercept θ.effect

/-- The shrinkage term is at most `#Reg * (#Lin * ρ.penalty 0)`. -/
theorem hierarchicalLogPrior_le [Fintype Reg] [Fintype Lin] [Fintype Sub]
    (X : Lin → Sub → Bool) (ρ : ShrinkagePenalty) (θ : Params Reg Lin Sub) :
    hierarchicalLogPrior X ρ θ ≤ Fintype.card Reg * (Fintype.card Lin * ρ.penalty 0) := by
  have hle : ∀ x, ρ.penalty x ≤ ρ.penalty 0 := fun x => by
    by_cases hx : x = 0
    · rw [hx]
    · exact (ρ.lt_zero x hx).le
  have hconst : (Fintype.card Reg : ℝ) * (Fintype.card Lin * ρ.penalty 0) =
      ∑ r : Reg, ∑ c : Lin, ρ.penalty 0 := by
    simp
  rw [hconst]
  exact Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => hle _

/-- The shrinkage term attains its largest value `#Reg * (#Lin * ρ.penalty 0)` exactly when every
region-specific growth rate equals the additive lineage-level rate `∑ k, X c k * β k`. -/
theorem hierarchicalLogPrior_eq_iff [Fintype Reg] [Fintype Lin] [Fintype Sub]
    (X : Lin → Sub → Bool) (ρ : ShrinkagePenalty) (θ : Params Reg Lin Sub) :
    hierarchicalLogPrior X ρ θ = Fintype.card Reg * (Fintype.card Lin * ρ.penalty 0) ↔
      ∀ r c, θ.growth r c = lineageGrowth X θ.effect c := by
  have hle : ∀ x, ρ.penalty x ≤ ρ.penalty 0 := fun x => by
    by_cases hx : x = 0
    · rw [hx]
    · exact (ρ.lt_zero x hx).le
  have hconst : (Fintype.card Reg : ℝ) * (Fintype.card Lin * ρ.penalty 0) =
      ∑ r : Reg, ∑ c : Lin, ρ.penalty 0 := by
    simp
  unfold hierarchicalLogPrior
  rw [hconst, Finset.sum_eq_sum_iff_of_le fun r _ =>
    Finset.sum_le_sum fun c _ => hle _]
  constructor
  · intro h r c
    have hr := h r (mem_univ r)
    rw [Finset.sum_eq_sum_iff_of_le fun c _ => hle _] at hr
    have hc := hr c (mem_univ c)
    by_contra hne
    have hne' : θ.growthDeviation X r c ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
    exact (ρ.lt_zero _ hne').ne hc
  · intro h r _
    rw [Finset.sum_eq_sum_iff_of_le fun c _ => hle _]
    intro c _
    have : θ.growthDeviation X r c = 0 := by
      unfold Params.growthDeviation
      rw [h r c, sub_self]
    rw [this]

/-- When the region-specific growth rates equal the lineage-level ones, the slope of the log
prevalence ratio of two lineages in time is their relative fitness. -/
theorem Params.log_share_div_share_of_growthDeviation_eq_zero [Fintype Lin] [Nonempty Lin]
    [Fintype Sub] (θ : Params Reg Lin Sub) (X : Lin → Sub → Bool) (r : Reg) (t : ℝ) (c c' : Lin)
    (hc : θ.growthDeviation X r c = 0) (hc' : θ.growthDeviation X r c' = 0) :
    Real.log (θ.share r t c / θ.share r t c') =
      (θ.intercept r c - θ.intercept r c') + relativeFitness X θ.effect c c' * t := by
  rw [θ.log_share_div_share r t c c']
  have h1 : θ.growth r c = lineageGrowth X θ.effect c := sub_eq_zero.mp hc
  have h2 : θ.growth r c' = lineageGrowth X θ.effect c' := sub_eq_zero.mp hc'
  rw [h1, h2]
  rfl

/-- A trend shared by all lineages of a region cancels from the likelihood: shifting every
intercept of a region by `α r` and every growth rate by `γ r` does not change the
log-likelihood, so only differences between lineages are identified. -/
theorem logLikelihood_add_trend [Fintype ι] [Fintype Lin] (D : Data ι Reg Lin)
    (θ : Params Reg Lin Sub) (α γ : Reg → ℝ) :
    logLikelihood D
      ({ θ with
          intercept := fun r c => θ.intercept r c + α r,
          growth := fun r c => θ.growth r c + γ r } : Params Reg Lin Sub) =
      logLikelihood D θ := by
  unfold logLikelihood
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (({ θ with
          intercept := fun r c => θ.intercept r c + α r,
          growth := fun r c => θ.growth r c + γ r } : Params Reg Lin Sub).share
            (D.region i) (D.time i)) = θ.share (D.region i) (D.time i) :=
    funext fun c => θ.share_add_trend (D.region i) (D.time i) α γ c
  rw [h]

end Domains.Biology.Epidemiology.LineageGrowth
