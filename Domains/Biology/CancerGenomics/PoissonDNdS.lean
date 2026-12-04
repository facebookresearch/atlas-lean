/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GLM.Canonical
public import MathlibExt.Probability.Statistics.PoissonLikelihood
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson dN/dS model of somatic point mutations

Martincorena et al. (2017, STAR Methods, "Poisson framework", "Substitution models" and
"Likelihood ratio tests for the inference of selection") quantify selection on somatic coding
point mutations with a Poisson model. A mutation is classified by its substitution class `i` and
its functional impact `k ∈ {s, m, n, e}` (synonymous, missense, nonsense, essential splice). For
a set of genes in a cohort, with `L (i, k)` the number of sites at which a class-`i`
substitution has impact `k` and `n (i, k)` the number of observed mutations of class `i` and
impact `k`, the counts are independent with

  `n (i, s) ~ Poisson (t r_i L (i, s))`, `n (i, k) ~ Poisson (t r_i L (i, k) ω_k)` (`k ≠ s`),

where `t > 0` is the density of substitutions per site, `r_i > 0` are relative rates with
`r_{i₀} = 1` for a reference class `i₀`, and `ω_k > 0` are the dN/dS ratios. In the full
trinucleotide model the classes are the `192` trinucleotide substitutions
(`TrinucleotideClass`, `card_trinucleotideClass`): the source keeps the transcribed and the
non-transcribed strands apart, rather than using the `96` classes that ignore the strand, so
that the model can fit a strand asymmetry of the mutation rate, such as one from
transcription-coupled repair. The joint likelihood is a Poisson log-linear model with offsets
`log L (i, k)`, and selection is tested by likelihood ratio tests between hypotheses on `ω`.

## Conventions

* The substitution classes form a finite type `ι` with a reference class `i₀`; a cell is a pair
  `c = (i, k) : ι × Impact`. Site numbers `L c` and counts `n c` are natural numbers.
* The parameters (`Params`) carry the synonymous ratio `ω s` as a field fixed to `1`, so that
  every cell has the mean `μ c = t r_i L c ω_k` (`mean`).
* A cell with `L c = 0` has mean `0`. Data are *compatible* (`Compatible`) when every such cell
  has count `0`; incompatible data have probability `0` under every parameter
  (`countLaw_real_singleton_pos_iff`), and the likelihood results assume compatibility.
* The log-likelihood `logLik L n θ = ∑_c (n c log μ c - μ c - log (n c)!)` is the shared Poisson
  log-likelihood `PoissonLikelihood.poissonLogLik`; for compatible data it is the logarithm of
  the probability of `n` (`log_countLaw_real_singleton`), Lean's `log 0 = 0` giving a zero cell
  the contribution `0`.
* A hypothesis on the ratios is given by a grouping `g : Impact → G` of the impacts
  (`hypothesis g`): the parameters whose `ω` is constant on each fibre of `g`. The fibre of `s`
  then has `ω = 1`. `neutral` (`ω ≡ 1`), `truncating` (`ω_n = ω_e`) and `Set.univ` (all ratios
  free) are the hypotheses of the source's global tests.
* The likelihood ratio statistic `lrtStatistic L n H₀ H₁ = 2 (sup_{H₁} ℓ - sup_{H₀} ℓ)` takes
  the suprema as `sSup` of the sets of log-likelihood values; they are finite for compatible
  data (`bddAbove_logLik_image`).
* `log`, `exp` are `Real.log`, `Real.exp`.

## Main definitions

* `Impact`, `TrinucleotideClass`: the functional impacts and the `192` trinucleotide classes.
* `Params`, `mean`, `countLaw`: the model, as the joint law of the counts.
* `logLik`, `Compatible`: the log-likelihood and the compatibility of data.
* `design`, `offset`, `coef`, `ofCoef`: the model as a Poisson regression.
* `hypothesis`, `neutral`, `truncating`: hypotheses on the dN/dS ratios; `withRates`: the
  parameters with given relative rates.
* `neutralExpected`: the expected number of mutations of an impact under neutrality.
* `lrtStatistic`: the likelihood ratio statistic.

## Main results

* `card_trinucleotideClass`: there are `192` trinucleotide classes.
* `countLaw_real_singleton`, `countLaw_real_singleton_pos_iff`, `log_countLaw_real_singleton`:
  the probability of a count vector, and the log-likelihood as its logarithm.
* `eq_of_mean_eq`: identifiability of `(t, r, ω)` from the means when every class has a
  synonymous site and every impact has a site in some class.
* `log_mean`: for a cell `c = (i, k)` with a site, the log-linear form
  `log μ c = log L c + log t + log r_i + log ω_k` with offset `log L c`.
* `logLik_eq_glm_poissonLogLik`, `isMaxOn_logLik_iff_glm`, `eq_of_isMaxOn_logLik`: when every
  cell has a site, the log-likelihood is a Poisson regression log-likelihood with offsets
  `log L c`, maximum likelihood estimates are Poisson regression estimates, and there is at most
  one.
* `isMaxOn_logLik_hypothesis_iff`: under a hypothesis `g`, a parameter is a maximum likelihood
  estimate if and only if it fits each class total and each total of a group of impacts other
  than that of `s`; `isMaxOn_logLik_iff`, `isMaxOn_logLik_truncating_iff`,
  `isMaxOn_logLik_neutral_iff` specialize it.
* `sum_count_eq_mul_neutralExpected`, `omega_eq_div_neutralExpected`: at a maximum likelihood
  estimate over all parameters, the observed number of mutations of impact `k` is `ω̂_k` times
  the neutrally expected one, so `ω̂_k` is their ratio when impact `k` has a site in some class.
* `neutral_mle`, `exists_isMaxOn_logLik_neutral_iff`: under neutrality, when every class has a
  site (`Λ_i > 0`), the estimates are `t̂ = N_{i₀} / Λ_{i₀}` and
  `r̂_i = (N_i / Λ_i) / (N_{i₀} / Λ_{i₀})` (class totals `N_i` of the counts and `Λ_i` of the
  sites), which exist exactly when every class has a mutation.
* `isMaxOn_logLik_withRates_iff`, `withRates_mle`, `withRates_neutral_mle`: with the relative
  rates held fixed, the estimates are `t̂ = n_s / E_s(r)` when `E_s(r) > 0`, and then
  `ω̂_k = (n_k / E_k(r)) / (n_s / E_s(r))` for each `k` with `E_k(r) > 0`; under neutrality,
  `t̂ = N / E(r)` when `E(r) > 0`. Here `E_k(r) = ∑_i r_i L (i, k)`, `E(r) = ∑_k E_k(r)`,
  `n_k = ∑_i n (i, k)` and `N = ∑_k n_k`.
* `lrtStatistic_nonneg`, `lrtStatistic_eq_sum`: the likelihood ratio statistic of nested
  hypotheses with a nonempty null hypothesis is nonnegative, and, for hypotheses given by
  groupings, at their estimates it is `2 ∑_c n c log (μ̂₁ c / μ̂₀ c)`.

The chi-square limit of the statistic is stated in
`WantedExt.Biology.CancerGenomics.PoissonDNdSWanted`.

## References

* I. Martincorena, K. M. Raine, M. Gerstung et al., "Universal Patterns of Selection in Cancer
  and Somatic Tissues", Cell 171 (2017) 1029–1041.e21, <https://doi.org/10.1016/j.cell.2017.09.042>
  (PMC5720395), STAR Methods, "Poisson framework", "Substitution models" and "Likelihood ratio
  tests for the inference of selection".
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open MathlibExt.Probability.Statistics
open scoped Nat

namespace Domains.Biology.CancerGenomics.PoissonDNdS

/-! ### Substitution classes and functional impacts -/

/-- **Functional impact of a coding point substitution**: synonymous (`s`), missense (`m`),
nonsense (`n`) or essential splice site (`e`). Nonsense and essential splice site substitutions
together are the truncating substitutions.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
inductive Impact where
  /-- A synonymous substitution, which leaves the encoded amino acid unchanged. -/
  | synonymous
  /-- A missense substitution, which changes the encoded amino acid. -/
  | missense
  /-- A nonsense substitution, which creates a stop codon. -/
  | nonsense
  /-- A substitution at an essential splice site. -/
  | essentialSplice
  deriving DecidableEq

instance : Fintype Impact :=
  ⟨{.synonymous, .missense, .nonsense, .essentialSplice}, fun k => by cases k <;> simp⟩

/-- **The six pyrimidine-centred base substitutions** `C>A`, `C>G`, `C>T`, `T>A`, `T>C`, `T>G`.
A substitution of a base pair is named by the base change on the strand that carries the
pyrimidine (`C` or `T`) of the original pair, so each of the twelve base changes is identified
with its complement on the other strand.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Substitution models". -/
inductive PyrimidineSubstitution where
  /-- `C>A` (equivalently `G>T` on the other strand). -/
  | cToA
  /-- `C>G` (equivalently `G>C`). -/
  | cToG
  /-- `C>T` (equivalently `G>A`). -/
  | cToT
  /-- `T>A` (equivalently `A>T`). -/
  | tToA
  /-- `T>C` (equivalently `A>G`). -/
  | tToC
  /-- `T>G` (equivalently `A>C`). -/
  | tToG
  deriving DecidableEq

instance : Fintype PyrimidineSubstitution :=
  ⟨{.cToA, .cToG, .cToT, .tToA, .tToC, .tToG}, fun s => by cases s <;> simp⟩

/-- **The strand of a substitution relative to transcription**: whether the pyrimidine of the
mutated base pair lies on the transcribed (template) strand or on the non-transcribed (coding)
strand of the gene.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Substitution models". -/
inductive Strand where
  /-- The pyrimidine lies on the transcribed strand. -/
  | transcribed
  /-- The pyrimidine lies on the non-transcribed strand. -/
  | nonTranscribed
  deriving DecidableEq

instance : Fintype Strand :=
  ⟨{.transcribed, .nonTranscribed}, fun s => by cases s <;> simp⟩

/-- **Trinucleotide substitution class** of the full trinucleotide model: a pyrimidine-centred
base substitution, the `5'` and `3'` neighbouring bases of the mutated base (read on the strand
that carries its pyrimidine, numbered `0, 1, 2, 3` for `A, C, G, T`), and the strand of that
pyrimidine relative to transcription (transcribed or non-transcribed).

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Substitution models". -/
structure TrinucleotideClass where
  /-- The pyrimidine-centred base substitution. -/
  substitution : PyrimidineSubstitution
  /-- The `5'` neighbouring base. -/
  fivePrime : Fin 4
  /-- The `3'` neighbouring base. -/
  threePrime : Fin 4
  /-- The strand of the pyrimidine relative to transcription. -/
  strand : Strand
  deriving DecidableEq

instance : Fintype TrinucleotideClass :=
  Fintype.ofEquiv (PyrimidineSubstitution × Fin 4 × Fin 4 × Strand)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun c => (c.substitution, c.fivePrime, c.threePrime, c.strand)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **The full trinucleotide model has 192 substitution classes**: `6` pyrimidine-centred base
substitutions, `4 * 4 = 16` pairs of `5'` and `3'` neighbouring bases and `2` strands relative
to transcription, `6 * 16 * 2 = 192`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Substitution models". -/
theorem card_trinucleotideClass : Fintype.card TrinucleotideClass = 192 := by
  rw [Fintype.card_congr (β := PyrimidineSubstitution × Fin 4 × Fin 4 × Strand)
    ⟨fun c => (c.substitution, c.fivePrime, c.threePrime, c.strand),
      fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rfl

/-! ### The model -/

/-- **Parameters of the Poisson dN/dS model** on the substitution classes `ι` with reference
class `i₀`: the density `t > 0` of substitutions per site, the relative rates `r i > 0` of the
classes, normalized by `r i₀ = 1` for identifiability, and the dN/dS ratios `ω k > 0` of the
impacts, corrected for the mutational spectrum and the sequence composition. The synonymous
ratio is fixed, `ω s = 1`, so that `ω m`, `ω n` and `ω e` are the free selection parameters.
Neutrality is `ω ≡ 1`; `ω k > 1` indicates positive and `ω k < 1` negative selection on the
substitutions of impact `k`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
@[ext]
structure Params (ι : Type*) (i₀ : ι) where
  /-- The density of substitutions per site. -/
  t : ℝ
  /-- The relative substitution rate of each class. -/
  r : ι → ℝ
  /-- The dN/dS ratio of each impact. -/
  ω : Impact → ℝ
  /-- The density is positive. -/
  t_pos : 0 < t
  /-- The relative rates are positive. -/
  r_pos : ∀ i, 0 < r i
  /-- The reference class has relative rate `1`. -/
  r_ref : r i₀ = 1
  /-- The dN/dS ratios are positive. -/
  ω_pos : ∀ k, 0 < ω k
  /-- The synonymous ratio is `1`. -/
  ω_syn : ω .synonymous = 1

variable {ι : Type*} {i₀ : ι}

/-- **Expected number of mutations in a cell** of the Poisson dN/dS model: for the cell
`c = (i, k)` with `L c` sites, `μ c = t r_i L c ω_k`, which for the synonymous impact
(`ω s = 1`) is `t r_i L c`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
noncomputable def mean (L : ι × Impact → ℕ) (θ : Params ι i₀) (c : ι × Impact) : ℝ :=
  θ.t * θ.r c.1 * L c * θ.ω c.2

/-- **The cell means are nonnegative.**

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem mean_nonneg (L : ι × Impact → ℕ) (θ : Params ι i₀) (c : ι × Impact) :
    0 ≤ mean L θ c := by
  have := θ.t_pos
  have := θ.r_pos c.1
  have := θ.ω_pos c.2
  unfold mean
  positivity

/-- **A cell has positive mean exactly when it has a site**: `0 < μ c ↔ L c ≠ 0`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem mean_pos_iff (L : ι × Impact → ℕ) (θ : Params ι i₀) (c : ι × Impact) :
    0 < mean L θ c ↔ L c ≠ 0 := by
  have := θ.t_pos
  have := θ.r_pos c.1
  have := θ.ω_pos c.2
  unfold mean
  constructor
  · intro h hL
    simp [hL] at h
  · intro hL
    have : (0 : ℝ) < L c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    positivity

variable [Fintype ι]

/-- **Poisson dN/dS model with trinucleotide substitution rates**: the joint law of the counts
`n (i, k)` of somatic mutations of substitution class `i` and functional impact `k`, under which
they are independent with

  `n (i, s) ~ Poisson (t r_i L (i, s))`, `n (i, k) ~ Poisson (t r_i L (i, k) ω_k)`
  (`k ∈ {m, n, e}`),

where `L (i, k)` is the number of sites at which a class-`i` substitution has impact `k`, and the
parameters `θ = (t, r, ω)` are those of `Params` (`t > 0`, `r_i > 0` with `r_{i₀} = 1`,
`ω_k > 0` with `ω_s = 1`): the product over the cells `c` of the Poisson laws with means
`μ c = mean L θ c`, as a measure on the count vectors `ι × Impact → ℕ`. A cell with `L c = 0`
has mean `μ c = 0`, and its factor is the Poisson law with mean `0`. In the full trinucleotide
model `ι` is `TrinucleotideClass`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework" and "Substitution models". -/
noncomputable def countLaw (L : ι × Impact → ℕ) (θ : Params ι i₀) : Measure (ι × Impact → ℕ) :=
  Measure.pi fun c => poissonMeasure (mean L θ c).toNNReal

instance (L : ι × Impact → ℕ) (θ : Params ι i₀) : IsProbabilityMeasure (countLaw L θ) := by
  unfold countLaw
  infer_instance

/-- **Compatible data**: every cell without a site (`L c = 0`) has no mutation (`n c = 0`).

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
def Compatible (L n : ι × Impact → ℕ) : Prop :=
  ∀ c, L c = 0 → n c = 0

/-- **Log-likelihood of the Poisson dN/dS model**:
`ℓ(θ) = ∑_c (n c log μ c - μ c - log (n c)!)` with `μ c = t r_i L c ω_k`, the shared Poisson
log-likelihood `PoissonLikelihood.poissonLogLik` of the counts `n` at the means `mean L θ`. A
cell with `L c = 0` has `μ c = 0`, and by Lean's `log 0 = 0` its term is `-log (n c)!`, which is
`0` when `n c = 0`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
noncomputable def logLik (L n : ι × Impact → ℕ) (θ : Params ι i₀) : ℝ :=
  PoissonLikelihood.poissonLogLik (mean L θ) n

/-- **Probability of a count vector**: under the model, the counts `n` have probability
`∏_c e^{-μ c} μ c ^ {n c} / (n c)!` with `μ c = t r_i L c ω_k`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem countLaw_real_singleton (L n : ι × Impact → ℕ) (θ : Params ι i₀) :
    (countLaw L θ).real {n} = ∏ c, exp (-mean L θ c) * mean L θ c ^ n c / ((n c)! : ℝ) := by
  rw [countLaw, PoissonLikelihood.pi_poissonMeasure_real_singleton]
  refine prod_congr rfl fun c _ => ?_
  rw [Real.coe_toNNReal _ (mean_nonneg L θ c)]

/-- **Exactly the compatible count vectors have positive probability**: the probability of `n`
is positive if and only if every cell without a site has count `0`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem countLaw_real_singleton_pos_iff (L n : ι × Impact → ℕ) (θ : Params ι i₀) :
    0 < (countLaw L θ).real {n} ↔ Compatible L n := by
  rw [countLaw_real_singleton]
  constructor
  · intro h c hL
    by_contra hn
    have hzero : ∏ c, exp (-mean L θ c) * mean L θ c ^ n c / ((n c)! : ℝ) = 0 := by
      refine prod_eq_zero (mem_univ c) ?_
      have : mean L θ c = 0 := by simp [mean, hL]
      rw [this, zero_pow hn]
      simp
    exact absurd h (by rw [hzero]; exact lt_irrefl 0)
  · intro h
    refine prod_pos fun c _ => ?_
    have hfac : (0 : ℝ) < (n c)! := Nat.cast_pos.mpr (Nat.factorial_pos _)
    by_cases hL : L c = 0
    · have := exp_pos (-mean L θ c)
      simp [h c hL, this]
    · have := (mean_pos_iff L θ c).mpr hL
      positivity

/-- **The log-likelihood is the log-probability of compatible data**: if every cell without a
site has count `0`, then `log P_θ(N = n) = logLik L n θ`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem log_countLaw_real_singleton {L n : ι × Impact → ℕ} (hn : Compatible L n)
    (θ : Params ι i₀) : log ((countLaw L θ).real {n}) = logLik L n θ := by
  rw [countLaw_real_singleton, Real.log_prod]
  · refine sum_congr rfl fun c _ => ?_
    have hfac : ((n c)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : mean L θ c ^ n c ≠ 0 := by
      by_cases hL : L c = 0
      · simp [hn c hL]
      · exact pow_ne_zero _ ((mean_pos_iff L θ c).mpr hL).ne'
    rw [Real.log_div (mul_ne_zero (exp_pos _).ne' hpow) hfac,
      Real.log_mul (exp_pos _).ne' hpow, Real.log_exp, Real.log_pow]
    ring
  · intro c _
    have hfac : ((n c)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    refine div_ne_zero (mul_ne_zero (exp_pos _).ne' ?_) hfac
    by_cases hL : L c = 0
    · simp [hn c hL]
    · exact pow_ne_zero _ ((mean_pos_iff L θ c).mpr hL).ne'

omit [Fintype ι] in
/-- **Identifiability of the parameters**: if every class has a synonymous site and every impact
has a site in some class, two parameters with the same cell means are equal. The synonymous
cells give `t r_i`, hence `t` (by `r_{i₀} = 1`) and every `r_i`, and then each impact gives
`ω_k`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem eq_of_mean_eq {L : ι × Impact → ℕ} (hs : ∀ i, L (i, .synonymous) ≠ 0)
    (hk : ∀ k, ∃ i, L (i, k) ≠ 0) {θ θ' : Params ι i₀} (h : mean L θ = mean L θ') :
    θ = θ' := by
  have hρ : ∀ i, θ.t * θ.r i = θ'.t * θ'.r i := by
    intro i
    have h1 := congrFun h (i, .synonymous)
    have hL : (L (i, .synonymous) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hs i)
    simp only [mean, θ.ω_syn, θ'.ω_syn, mul_one] at h1
    exact mul_right_cancel₀ hL h1
  have ht : θ.t = θ'.t := by
    simpa [θ.r_ref, θ'.r_ref] using hρ i₀
  have hr : θ.r = θ'.r := by
    funext i
    have := hρ i
    rw [ht] at this
    exact mul_left_cancel₀ θ'.t_pos.ne' this
  have hω : θ.ω = θ'.ω := by
    funext k
    obtain ⟨i, hi⟩ := hk k
    have h1 := congrFun h (i, k)
    have hL : (L (i, k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
    have hne : θ'.t * θ'.r i * L (i, k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero θ'.t_pos.ne' (θ'.r_pos i).ne') hL
    simp only [mean, ht, hr] at h1
    exact mul_left_cancel₀ hne h1
  exact Params.ext ht hr hω

/-! ### The log-linear form and Poisson regression -/

omit [Fintype ι] in
/-- **Log-linear form of the cell means**: for a cell `c = (i, k)` with a site,
`log μ c = log L c + log t + log r_i + log ω_k`, so the model is a Poisson log-linear model with
offset `log L c`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem log_mean (L : ι × Impact → ℕ) (θ : Params ι i₀) {c : ι × Impact} (hc : L c ≠ 0) :
    log (mean L θ c) = log (L c) + log θ.t + log (θ.r c.1) + log (θ.ω c.2) := by
  have hL : (L c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  rw [mean, Real.log_mul (mul_ne_zero (mul_ne_zero θ.t_pos.ne' (θ.r_pos _).ne') hL)
    (θ.ω_pos _).ne', Real.log_mul (mul_ne_zero θ.t_pos.ne' (θ.r_pos _).ne') hL,
    Real.log_mul θ.t_pos.ne' (θ.r_pos _).ne']
  ring

/-- **Design matrix of the Poisson regression**: the matrix with rows indexed by the cells
`c = (i, k)` and columns indexed by the classes `j` and the non-synonymous impacts `m`, with
entries `design c (inl j) = 1` if `j = i` and `0` otherwise, and `design c (inr m) = 1` if
`m = k` and `0` otherwise; a synonymous cell has a single `1`, in the column of its class. It
does not depend on the sites: a cell with `L c = 0` keeps its row, and its offset is
`log 0 = 0` (`offset`).

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
def design [DecidableEq ι] : Matrix (ι × Impact) (ι ⊕ {k : Impact // k ≠ .synonymous}) ℝ :=
  Matrix.of fun c => Sum.elim (fun j => if c.1 = j then 1 else 0)
    (fun m => if c.2 = m.1 then 1 else 0)

/-- **Offsets of the Poisson regression**: `log L c` for each cell `c`; for a cell with
`L c = 0` it is `log 0 = 0`, by Lean's convention.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
noncomputable def offset (L : ι × Impact → ℕ) (c : ι × Impact) : ℝ :=
  log (L c)

/-- **Regression coefficients of a parameter**: `log (t r_i)` for each class `i` and `log ω_m`
for each non-synonymous impact `m`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
noncomputable def coef (θ : Params ι i₀) : ι ⊕ {k : Impact // k ≠ .synonymous} → ℝ :=
  Sum.elim (fun i => log (θ.t * θ.r i)) (fun m => log (θ.ω m.1))

/-- **Parameter of a vector of regression coefficients** `β`: `t = exp β_{i₀}`,
`r_i = exp (β_i - β_{i₀})`, `ω_m = exp β_m` for the non-synonymous impacts and `ω_s = 1`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
noncomputable def ofCoef (β : ι ⊕ {k : Impact // k ≠ .synonymous} → ℝ) : Params ι i₀ where
  t := exp (β (.inl i₀))
  r i := exp (β (.inl i) - β (.inl i₀))
  ω k := if h : k = .synonymous then 1 else exp (β (.inr ⟨k, h⟩))
  t_pos := exp_pos _
  r_pos _ := exp_pos _
  r_ref := by simp
  ω_pos k := by
    split_ifs
    · exact one_pos
    · exact exp_pos _
  ω_syn := by simp

omit [Fintype ι] in
/-- **Every coefficient vector encodes a parameter**: `coef (ofCoef β) = β`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem coef_ofCoef (β : ι ⊕ {k : Impact // k ≠ .synonymous} → ℝ) :
    coef (ofCoef (i₀ := i₀) β) = β := by
  funext j
  rcases j with i | ⟨k, hk⟩
  · simp [coef, ofCoef, ← Real.exp_add]
  · simp [coef, ofCoef, hk]

omit [Fintype ι] in
/-- **A parameter is recovered from its regression coefficients**: `ofCoef (coef θ) = θ`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem ofCoef_coef (θ : Params ι i₀) : ofCoef (coef θ) = θ := by
  have ht := θ.t_pos
  have hr := θ.r_pos
  ext
  · simp [ofCoef, coef, θ.r_ref, Real.exp_log ht]
  · simp only [ofCoef, coef, Sum.elim_inl]
    rw [Real.log_mul ht.ne' (hr _).ne', Real.log_mul ht.ne' (hr _).ne', θ.r_ref, Real.log_one,
      add_zero, add_sub_cancel_left, Real.exp_log (hr _)]
  · rename_i k
    by_cases hk : k = .synonymous
    · subst hk
      simp [ofCoef, θ.ω_syn]
    · simp [ofCoef, coef, hk, Real.exp_log (θ.ω_pos k)]

-- The linear predictor `log t + log r_i + log ω_k` of a cell, without its offset.
private noncomputable def pred (θ : Params ι i₀) (c : ι × Impact) : ℝ :=
  log θ.t + log (θ.r c.1) + log (θ.ω c.2)

omit [Fintype ι] in
private theorem mean_eq_mul_exp_pred (L : ι × Impact → ℕ) (θ : Params ι i₀) (c : ι × Impact) :
    mean L θ c = L c * exp (pred θ c) := by
  rw [pred, Real.exp_add, Real.exp_add, Real.exp_log θ.t_pos, Real.exp_log (θ.r_pos _),
    Real.exp_log (θ.ω_pos _), mean]
  ring

omit [Fintype ι] in
private theorem pred_eq_coef (θ : Params ι i₀) (c : ι × Impact) :
    pred θ c = coef θ (.inl c.1) +
      if h : c.2 = .synonymous then 0 else coef θ (.inr ⟨c.2, h⟩) := by
  rw [pred, coef, Sum.elim_inl, Real.log_mul θ.t_pos.ne' (θ.r_pos _).ne']
  split_ifs with h
  · rw [h, θ.ω_syn, Real.log_one, add_zero]
  · rfl

omit [Fintype ι] in
private theorem pred_ofCoef (β : ι ⊕ {k : Impact // k ≠ .synonymous} → ℝ) (c : ι × Impact) :
    pred (ofCoef (i₀ := i₀) β) c = β (.inl c.1) +
      if h : c.2 = .synonymous then 0 else β (.inr ⟨c.2, h⟩) := by
  simp only [pred, ofCoef, Real.log_exp]
  split_ifs <;> simp

private theorem mulVec_design [DecidableEq ι] (β : ι ⊕ {k : Impact // k ≠ .synonymous} → ℝ)
    (c : ι × Impact) :
    design.mulVec β c = β (.inl c.1) +
      if h : c.2 = .synonymous then 0 else β (.inr ⟨c.2, h⟩) := by
  simp only [Matrix.mulVec, dotProduct, design, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  congr 1
  split_ifs with h
  · refine sum_eq_zero fun m _ => ?_
    have hm : c.2 ≠ m.1 := fun hm => m.2 (hm ▸ h)
    simp [hm]
  · rw [sum_eq_single ⟨c.2, h⟩]
    · simp
    · intro m _ hm
      have hcm : c.2 ≠ m.1 := fun hcm => hm (Subtype.ext hcm.symm)
      simp [hcm]
    · simp

/-- **The model is a Poisson regression with offsets `log L`**: if every cell has a site, the
log-likelihood of `θ` is the canonical Poisson log-likelihood `GLM.poissonLogLik` of the
counts with design matrix `design`, offsets `offset L` and coefficients `coef θ`, whose linear
predictor is `log L c + log (t r_i) + log ω_k = log μ c`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem logLik_eq_glm_poissonLogLik [DecidableEq ι] {L : ι × Impact → ℕ} (hL : ∀ c, L c ≠ 0)
    (n : ι × Impact → ℕ) (θ : Params ι i₀) :
    logLik L n θ = GLM.poissonLogLik design (offset L) n (coef θ) := by
  unfold logLik GLM.poissonLogLik
  congr 1
  funext c
  have hLc : (0 : ℝ) < L c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hL c))
  rw [GLM.glmPredictor_apply, mulVec_design, ← pred_eq_coef, offset, Real.exp_add,
    Real.exp_log hLc, mean_eq_mul_exp_pred]
  ring

/-- **Maximum likelihood estimates are Poisson regression estimates**: if every cell has a site,
`θ` maximizes the log-likelihood over all parameters if and only if `coef θ` maximizes the
Poisson regression log-likelihood with design `design` and offsets `offset L` over all
coefficient vectors.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem isMaxOn_logLik_iff_glm [DecidableEq ι] {L : ι × Impact → ℕ} (hL : ∀ c, L c ≠ 0)
    (n : ι × Impact → ℕ) (θ : Params ι i₀) :
    IsMaxOn (logLik L n) Set.univ θ ↔
      IsMaxOn (GLM.poissonLogLik design (offset L) n) Set.univ (coef θ) := by
  constructor
  · intro h β _
    have := h (Set.mem_univ (ofCoef (i₀ := i₀) β))
    simp only [Set.mem_ofPred_eq, logLik_eq_glm_poissonLogLik hL, coef_ofCoef] at this
    exact this
  · intro h θ' _
    have := h (Set.mem_univ (coef θ'))
    simp only [Set.mem_ofPred_eq] at this ⊢
    rwa [logLik_eq_glm_poissonLogLik hL, logLik_eq_glm_poissonLogLik hL]

private theorem injective_mulVec_design [DecidableEq ι] (i₀ : ι) :
    Function.Injective (design (ι := ι)).mulVec := by
  intro β β' h
  have hc : ∀ c, design.mulVec β c = design.mulVec β' c := fun c => congrFun h c
  have hi : ∀ i, β (.inl i) = β' (.inl i) := by
    intro i
    simpa [mulVec_design] using hc (i, .synonymous)
  funext j
  rcases j with i | ⟨k, hk⟩
  · exact hi i
  · have := hc (i₀, k)
    simp only [mulVec_design, hk, ↓reduceDIte, hi i₀] at this
    exact add_left_cancel this

/-- **Uniqueness of the maximum likelihood estimate**: if every cell has a site, at most one
parameter maximizes the log-likelihood. The design matrix has full column rank, and the
Poisson regression log-likelihood is strictly concave along it.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem eq_of_isMaxOn_logLik {L : ι × Impact → ℕ} (hL : ∀ c, L c ≠ 0)
    {n : ι × Impact → ℕ} {θ θ' : Params ι i₀} (h : IsMaxOn (logLik L n) Set.univ θ)
    (h' : IsMaxOn (logLik L n) Set.univ θ') : θ = θ' := by
  classical
  rw [isMaxOn_logLik_iff_glm hL, GLM.isMaxOn_poissonLogLik_iff] at h h'
  have := GLM.poissonLogLikKernel_maximizer_unique design (offset L) (fun c => (n c : ℝ))
    (injective_mulVec_design i₀) h h'
  rw [← ofCoef_coef θ, ← ofCoef_coef θ', this]

/-! ### Maximum likelihood under a hypothesis on the ratios -/

private theorem logLik_eq_sum_pred {L n : ι × Impact → ℕ} (hn : Compatible L n)
    (θ : Params ι i₀) :
    logLik L n θ = ∑ c, ((n c : ℝ) * (log (L c) + pred θ c) - L c * exp (pred θ c) -
      log ((n c)! : ℝ)) := by
  unfold logLik PoissonLikelihood.poissonLogLik
  refine sum_congr rfl fun c _ => ?_
  rw [mean_eq_mul_exp_pred]
  by_cases hL : L c = 0
  · simp [hL, hn c hL]
  · have hLc : (L c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
    rw [Real.log_mul hLc (exp_pos _).ne', Real.log_exp]

-- The supporting-hyperplane inequality of the concave log-likelihood in the linear predictor.
private theorem logLik_le_add {L n : ι × Impact → ℕ} (hn : Compatible L n)
    (θ θ' : Params ι i₀) :
    logLik L n θ ≤ logLik L n θ' +
      ∑ c, ((n c : ℝ) - mean L θ' c) * (pred θ c - pred θ' c) := by
  rw [logLik_eq_sum_pred hn, logLik_eq_sum_pred hn, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  rw [mean_eq_mul_exp_pred]
  have h1 : pred θ c - pred θ' c + 1 ≤ exp (pred θ c - pred θ' c) := add_one_le_exp _
  have h2 : exp (pred θ c) = exp (pred θ' c) * exp (pred θ c - pred θ' c) := by
    rw [← Real.exp_add]
    ring_nf
  have hL : (0 : ℝ) ≤ L c * exp (pred θ' c) := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 hL
  rw [h2]
  nlinarith

-- At a maximizer over `H`, the score vanishes in every direction `δ` along which a family of
-- parameters of `H` moves the linear predictor.
private theorem sum_mul_sub_mean_eq_zero {H : Set (Params ι i₀)} {L n : ι × Impact → ℕ}
    (hn : Compatible L n) {θ : Params ι i₀} (hmax : IsMaxOn (logLik L n) H θ)
    (δ : ι × Impact → ℝ) (fam : ℝ → Params ι i₀) (hfamH : ∀ s, fam s ∈ H)
    (hfam : ∀ s c, pred (fam s) c = pred θ c + s * δ c) :
    ∑ c, δ c * ((n c : ℝ) - mean L θ c) = 0 := by
  set f : ℝ → ℝ := fun s => ∑ c, ((n c : ℝ) * (log (L c) + (pred θ c + s * δ c)) -
    L c * exp (pred θ c + s * δ c) - log ((n c)! : ℝ)) with hfdef
  have hf : ∀ s, logLik L n (fam s) = f s := fun s => by
    rw [logLik_eq_sum_pred hn, hfdef]
    simp only [hfam]
  have hf0 : logLik L n θ = f 0 := by
    rw [logLik_eq_sum_pred hn, hfdef]
    simp
  have hloc : IsLocalMax f 0 := Filter.Eventually.of_forall fun s => by
    rw [← hf, ← hf0]
    exact hmax (hfamH s)
  have hderiv : HasDerivAt f (∑ c, ((n c : ℝ) * δ c -
      L c * (exp (pred θ c + 0 * δ c) * δ c))) 0 := by
    refine HasDerivAt.fun_sum fun c _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => pred θ c + s * δ c) (δ c) 0 :=
      (hasDerivAt_mul_const (δ c)).const_add _
    exact (((h1.const_add (log (L c))).const_mul (n c : ℝ)).sub
      ((h1.exp).const_mul (L c : ℝ))).sub_const _
  have h0 := hloc.hasDerivAt_eq_zero hderiv
  rw [← h0]
  refine sum_congr rfl fun c _ => ?_
  rw [mean_eq_mul_exp_pred]
  simp only [zero_mul, add_zero]
  ring

/-- **Hypothesis on the dN/dS ratios given by a grouping of the impacts** `g : Impact → G`: the
parameters whose ratios agree on impacts in the same group, `g k = g k' → ω k = ω k'`. The group
of the synonymous impact has ratio `1`; the other groups each have one free ratio. `neutral`
(one group), `truncating` (`ω n = ω e`) and `Set.univ` (`g = id`, all ratios free) are the
hypotheses of the source's global tests for selection.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
def hypothesis {G : Type*} (g : Impact → G) : Set (Params ι i₀) :=
  {θ | ∀ k k', g k = g k' → θ.ω k = θ.ω k'}

omit [Fintype ι] in
/-- **With every impact in its own group, every parameter satisfies the hypothesis.**

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem hypothesis_id : hypothesis (ι := ι) (i₀ := i₀) (id : Impact → Impact) = Set.univ :=
  Set.eq_univ_of_forall fun θ _ _ h => congrArg θ.ω h

-- Moving the class `i` (all its cells) along the linear predictor stays in every hypothesis.
omit [Fintype ι] in
private theorem class_family [DecidableEq ι] {G : Type*} (g : Impact → G) {θ : Params ι i₀}
    (hθ : θ ∈ hypothesis g) (i : ι) :
    ∃ fam : ℝ → Params ι i₀, (∀ s, fam s ∈ hypothesis g) ∧
      ∀ s c, pred (fam s) c = pred θ c + s * (if c.1 = i then 1 else 0) := by
  set v : ι ⊕ {k : Impact // k ≠ .synonymous} → ℝ := Pi.single (Sum.inl i) 1 with hv
  refine ⟨fun s => ofCoef (coef θ + s • v), fun s => ?_, fun s c => ?_⟩
  · intro k k' hkk
    have hω : ∀ k, (ofCoef (i₀ := i₀) (coef θ + s • v)).ω k = θ.ω k := by
      intro k
      by_cases hk : k = .synonymous
      · subst hk
        simp [ofCoef, θ.ω_syn]
      · simp [ofCoef, coef, hk, hv, Real.exp_log (θ.ω_pos k)]
    rw [hω, hω]
    exact hθ k k' hkk
  · have hl : ∀ j, (coef θ + s • v) (Sum.inl j) =
        coef θ (Sum.inl j) + s * (if j = i then 1 else 0) := fun j => by
      by_cases hj : j = i
      · subst hj
        simp [hv]
      · simp [hv, hj]
    have hr : ∀ m, (coef θ + s • v) (Sum.inr m) = coef θ (Sum.inr m) := fun m => by
      simp [hv]
    rw [pred_ofCoef, pred_eq_coef, hl]
    simp only [hr]
    ring

-- Moving the cells of a group `G'` of impacts along the linear predictor, with the relative
-- rates kept, stays in the hypothesis: `t` and the ratios outside `G'` absorb the move when
-- `G'` holds the synonymous impact.
omit [Fintype ι] in
private theorem group_family {G : Type*} [DecidableEq G] (g : Impact → G) {θ : Params ι i₀}
    (hθ : θ ∈ hypothesis g) (G' : G) :
    ∃ fam : ℝ → Params ι i₀, (∀ s, fam s ∈ hypothesis g) ∧ (∀ s, (fam s).r = θ.r) ∧
      ∀ s c, pred (fam s) c = pred θ c + s * (if g c.2 = G' then 1 else 0) := by
  set a : ℝ := if g .synonymous = G' then 1 else 0 with ha
  set δ : ι ⊕ {k : Impact // k ≠ .synonymous} → ℝ :=
    Sum.elim (fun _ => a) fun m => (if g m.1 = G' then 1 else 0) - a with hδ
  refine ⟨fun s => ofCoef (coef θ + s • δ), fun s => ?_, fun s => ?_, fun s c => ?_⟩
  · have hω : ∀ k, k ≠ .synonymous → (ofCoef (i₀ := i₀) (coef θ + s • δ)).ω k =
        θ.ω k * exp (s * ((if g k = G' then 1 else 0) - a)) := by
      intro k hk
      simp only [ofCoef, hk, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, coef, hδ, Sum.elim_inr,
        smul_eq_mul, Real.exp_add, Real.exp_log (θ.ω_pos k)]
    have hsyn : ∀ k, g k = g .synonymous → (ofCoef (i₀ := i₀) (coef θ + s • δ)).ω k = 1 := by
      intro k hk
      by_cases hk' : k = .synonymous
      · rw [hk']
        exact (ofCoef _).ω_syn
      · rw [hω k hk', hθ k .synonymous hk, θ.ω_syn, ha, hk, sub_self, mul_zero, Real.exp_zero,
          mul_one]
    intro k k' hkk
    by_cases hk : g k = g .synonymous
    · rw [hsyn k hk, hsyn k' (hkk ▸ hk)]
    · have hk0 : k ≠ .synonymous := fun h => hk (h ▸ rfl)
      have hk0' : k' ≠ .synonymous := fun h => hk (hkk.trans (h ▸ rfl))
      rw [hω k hk0, hω k' hk0', hθ k k' hkk, hkk]
  · funext i
    have ht := θ.t_pos
    have hr := θ.r_pos i
    simp only [ofCoef, Pi.add_apply, Pi.smul_apply, coef, hδ, Sum.elim_inl, smul_eq_mul,
      add_sub_add_right_eq_sub, Real.log_mul ht.ne' hr.ne', θ.r_ref, mul_one,
      add_sub_cancel_left, Real.exp_log hr]
  · rw [pred_ofCoef, pred_eq_coef]
    by_cases hc : c.2 = .synonymous
    · simp only [hc, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, hδ, Sum.elim_inl, smul_eq_mul,
        add_zero, ha]
    · simp only [hc, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, hδ, Sum.elim_inl, Sum.elim_inr,
        smul_eq_mul]
      ring

-- A sum over the impacts of `f k * b k` vanishes when `b` is constant on the groups of `g` and,
-- on each group, either `b` is `0` or `f` sums to `0`.
private theorem sum_mul_eq_zero_of_fibers {G : Type*} [DecidableEq G] (g : Impact → G)
    (f b : Impact → ℝ) (hb : ∀ k k', g k = g k' → b k = b k')
    (h : ∀ k₀, b k₀ = 0 ∨ ∑ k with g k = g k₀, f k = 0) : ∑ k, f k * b k = 0 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image g)
    (fun k _ => mem_image_of_mem g (mem_univ k))]
  refine sum_eq_zero fun y hy => ?_
  obtain ⟨k₀, -, hk₀⟩ := mem_image.mp hy
  rw [sum_congr rfl fun k hk => by
    rw [hb k k₀ ((mem_filter.mp hk).2.trans hk₀.symm)], ← sum_mul]
  rcases h k₀ with h0 | h0
  · rw [h0, mul_zero]
  · rw [← hk₀, h0, zero_mul]

-- At a maximizer, the score in the direction of a group of impacts vanishes.
private theorem group_score {G : Type*} [DecidableEq G] (g : Impact → G) {H : Set (Params ι i₀)}
    {L n : ι × Impact → ℕ} (hn : Compatible L n) {θ : Params ι i₀}
    (hmax : IsMaxOn (logLik L n) H θ) (G' : G) (fam : ℝ → Params ι i₀) (hfamH : ∀ s, fam s ∈ H)
    (hfam : ∀ s c, pred (fam s) c = pred θ c + s * (if g c.2 = G' then 1 else 0)) :
    ∑ k with g k = G', ∑ i, (n (i, k) : ℝ) = ∑ k with g k = G', ∑ i, mean L θ (i, k) := by
  have h := sum_mul_sub_mean_eq_zero hn hmax _ fam hfamH hfam
  rw [Fintype.sum_prod_type, sum_comm] at h
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_filter]
  refine (sum_congr rfl fun k _ => ?_).trans h
  split_ifs <;> simp [sum_sub_distrib]

/-- **Score equations of the Poisson dN/dS model under a hypothesis on the ratios**: let the
data be compatible and let `θ` satisfy the hypothesis given by the grouping `g`. Then `θ`
maximizes the log-likelihood over that hypothesis if and only if

* the fitted total of every class equals its observed total, `∑_k n (i, k) = ∑_k μ (i, k)`, and
* for every group `G'` other than that of the synonymous impact, the fitted total of the cells
  whose impact lies in `G'` equals their observed total.

These are the stationarity conditions of the log-likelihood in `log (t r_i)` and in the
logarithms of the free ratios; the log-likelihood is concave in these coordinates, so they are
also sufficient.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem isMaxOn_logLik_hypothesis_iff {G : Type*} [DecidableEq G]
    (g : Impact → G) {L n : ι × Impact → ℕ} (hn : Compatible L n) {θ : Params ι i₀}
    (hθ : θ ∈ hypothesis g) :
    IsMaxOn (logLik L n) (hypothesis g) θ ↔
      (∀ i, ∑ k, (n (i, k) : ℝ) = ∑ k, mean L θ (i, k)) ∧
      ∀ G', G' ≠ g .synonymous →
        ∑ k with g k = G', ∑ i, (n (i, k) : ℝ) = ∑ k with g k = G', ∑ i, mean L θ (i, k) := by
  classical
  constructor
  · intro hmax
    refine ⟨fun i => ?_, fun G' _ => ?_⟩
    · obtain ⟨fam, hfamH, hfam⟩ := class_family g hθ i
      have h := sum_mul_sub_mean_eq_zero hn hmax _ fam hfamH hfam
      rw [Fintype.sum_prod_type, sum_comm] at h
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at h
      rw [← sub_eq_zero, ← sum_sub_distrib]
      exact h
    · obtain ⟨fam, hfamH, -, hfam⟩ := group_family g hθ G'
      exact group_score g hn hmax G' fam hfamH hfam
  · rintro ⟨hrow, hgrp⟩ θ' hθ'
    have hA := logLik_le_add hn θ' θ
    suffices hzero : ∑ c, ((n c : ℝ) - mean L θ c) * (pred θ' c - pred θ c) = 0 by
      simpa [hzero] using hA
    set a : ι → ℝ := fun i => log θ'.t + log (θ'.r i) - (log θ.t + log (θ.r i)) with ha
    set b : Impact → ℝ := fun k => log (θ'.ω k) - log (θ.ω k) with hb
    set e : ι × Impact → ℝ := fun c => (n c : ℝ) - mean L θ c with he
    have hpred : ∀ c, pred θ' c - pred θ c = a c.1 + b c.2 := fun c => by
      simp only [pred, ha, hb]
      ring
    simp only [hpred, mul_add, sum_add_distrib]
    have hrow' : ∀ i, ∑ k, e (i, k) = 0 := fun i => by
      simp only [he, sum_sub_distrib, hrow i, sub_self]
    have h1 : ∑ c, e c * a c.1 = 0 := by
      rw [Fintype.sum_prod_type]
      simp only [← sum_mul, hrow', zero_mul, sum_const_zero]
    have h2 : ∑ c, e c * b c.2 = 0 := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [← sum_mul]
      refine sum_mul_eq_zero_of_fibers g _ b (fun k k' h => by
        simp only [hb, hθ k k' h, hθ' k k' h]) fun k₀ => ?_
      by_cases hk₀ : g k₀ = g .synonymous
      · left
        simp only [hb, hθ k₀ _ hk₀, hθ' k₀ _ hk₀, θ.ω_syn, θ'.ω_syn, sub_self]
      · right
        have := hgrp (g k₀) hk₀
        rw [← sub_eq_zero, ← sum_sub_distrib] at this
        simpa only [he, sum_sub_distrib] using this
    rw [h1, h2, add_zero]

/-- **Score equations with all ratios free**: for compatible data, `θ` maximizes the
log-likelihood over all parameters if and only if the fitted total of every class equals its
observed total, `∑_k n (i, k) = ∑_k μ (i, k)`, and the fitted total of every non-synonymous
impact equals its observed total, `∑_i n (i, k) = ∑_i μ (i, k)`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem isMaxOn_logLik_iff {L n : ι × Impact → ℕ} (hn : Compatible L n)
    (θ : Params ι i₀) :
    IsMaxOn (logLik L n) Set.univ θ ↔
      (∀ i, ∑ k, (n (i, k) : ℝ) = ∑ k, mean L θ (i, k)) ∧
      ∀ k, k ≠ .synonymous → ∑ i, (n (i, k) : ℝ) = ∑ i, mean L θ (i, k) := by
  have h := isMaxOn_logLik_hypothesis_iff (id : Impact → Impact) hn
    (by rw [hypothesis_id]; exact Set.mem_univ θ)
  rw [hypothesis_id] at h
  rw [h]
  simp [sum_filter]

/-- **Expected number of mutations of an impact under neutrality**: `E_k = ∑_i t r_i L (i, k)`,
the mean count of impact `k` when `ω_k = 1`, at the density and relative rates of `θ`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
noncomputable def neutralExpected (L : ι × Impact → ℕ) (θ : Params ι i₀) (k : Impact) : ℝ :=
  ∑ i, θ.t * θ.r i * L (i, k)

/-- **The fitted total of an impact is its ratio times its neutral expectation**:
`∑_i μ (i, k) = ω_k E_k`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem sum_mean_eq_mul_neutralExpected (L : ι × Impact → ℕ) (θ : Params ι i₀) (k : Impact) :
    ∑ i, mean L θ (i, k) = θ.ω k * neutralExpected L θ k := by
  rw [neutralExpected, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mean]
  ring

/-- **Observed and neutrally expected counts at the maximum likelihood estimate**: for
compatible data, if `θ̂` maximizes the log-likelihood over all parameters, then for every impact
`k` the observed number of mutations is `∑_i n (i, k) = ω̂_k E_k`, where
`E_k = ∑_i t̂ r̂_i L (i, k)` is the neutrally expected number. For the synonymous impact
(`ω̂_s = 1`) the observed number equals the expected one.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem sum_count_eq_mul_neutralExpected {L n : ι × Impact → ℕ}
    (hn : Compatible L n) {θ : Params ι i₀} (hmax : IsMaxOn (logLik L n) Set.univ θ)
    (k : Impact) : ∑ i, (n (i, k) : ℝ) = θ.ω k * neutralExpected L θ k := by
  rw [← sum_mean_eq_mul_neutralExpected]
  obtain ⟨hrow, hcol⟩ := (isMaxOn_logLik_iff hn θ).mp hmax
  by_cases hk : k = .synonymous
  · subst hk
    have htot : ∑ k, (∑ i, (n (i, k) : ℝ) - ∑ i, mean L θ (i, k)) = 0 := by
      simp only [← sum_sub_distrib]
      rw [sum_comm]
      simp only [sum_sub_distrib, hrow, sub_self, sum_const_zero]
    rw [sum_eq_single Impact.synonymous (fun k _ hk => by rw [hcol k hk, sub_self])
      (fun h => absurd (mem_univ _) h)] at htot
    linarith
  · exact hcol k hk

/-- **The estimated dN/dS ratio is observed over neutrally expected mutations**: for compatible
data, if `θ̂` maximizes the log-likelihood over all parameters and impact `k` has a site in some
class, then `ω̂_k = (∑_i n (i, k)) / E_k` with `E_k = ∑_i t̂ r̂_i L (i, k)`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Poisson framework". -/
theorem omega_eq_div_neutralExpected {L n : ι × Impact → ℕ}
    (hn : Compatible L n) {θ : Params ι i₀} (hmax : IsMaxOn (logLik L n) Set.univ θ)
    {k : Impact} (hk : ∃ i, L (i, k) ≠ 0) :
    θ.ω k = (∑ i, (n (i, k) : ℝ)) / neutralExpected L θ k := by
  obtain ⟨i, hi⟩ := hk
  have hpos : 0 < neutralExpected L θ k := by
    have := θ.t_pos
    have := θ.r_pos
    refine sum_pos' (fun j _ => by have := θ.r_pos j; positivity) ⟨i, mem_univ i, ?_⟩
    have : (0 : ℝ) < L (i, k) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
    have := θ.r_pos i
    positivity
  rw [sum_count_eq_mul_neutralExpected hn hmax k, mul_div_cancel_right₀ _ hpos.ne']

/-- **The neutral hypothesis** `ω_m = ω_n = ω_e = 1`: all impacts in one group.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
def neutral : Set (Params ι i₀) :=
  hypothesis fun _ : Impact => ()

omit [Fintype ι] in
/-- **A parameter is neutral exactly when all its ratios are `1`.**

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem mem_neutral_iff (θ : Params ι i₀) : θ ∈ neutral ↔ ∀ k, θ.ω k = 1 := by
  constructor
  · intro h k
    rw [h k .synonymous rfl, θ.ω_syn]
  · intro h k k' _
    rw [h k, h k']

/-- **Grouping of the impacts with one truncating ratio**: `s ↦ 0`, `m ↦ 1`, `n, e ↦ 2`, so
that nonsense and essential splice site substitutions share one ratio.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
def truncatingGroup : Impact → Fin 3
  | .synonymous => 0
  | .missense => 1
  | .nonsense => 2
  | .essentialSplice => 2

/-- **The hypothesis of one ratio for the truncating substitutions**: `ω_m` and
`ω_n = ω_e` free. It is the alternative of the source's test for selection with `2` degrees of
freedom, against `neutral`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
def truncating : Set (Params ι i₀) :=
  hypothesis truncatingGroup

omit [Fintype ι] in
/-- **A parameter has one truncating ratio exactly when `ω_n = ω_e`.**

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem mem_truncating_iff (θ : Params ι i₀) :
    θ ∈ truncating ↔ θ.ω .nonsense = θ.ω .essentialSplice := by
  constructor
  · intro h
    exact h _ _ rfl
  · intro h k k' hkk
    cases k <;> cases k' <;> simp_all [truncatingGroup]

omit [Fintype ι] in
/-- **The neutral hypothesis is nested in the truncating one.**

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem neutral_subset_truncating : (neutral : Set (Params ι i₀)) ⊆ truncating := by
  intro θ h
  rw [mem_neutral_iff] at h
  rw [mem_truncating_iff, h, h]

/-- **Score equations under one truncating ratio**: for compatible data and `θ` with
`ω_n = ω_e`, `θ` maximizes the log-likelihood over that hypothesis if and only if it fits the
total of every class, the missense total `∑_i n (i, m) = ∑_i μ (i, m)`, and the truncating total
`∑_i (n (i, n) + n (i, e)) = ∑_i (μ (i, n) + μ (i, e))`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem isMaxOn_logLik_truncating_iff {L n : ι × Impact → ℕ}
    (hn : Compatible L n) {θ : Params ι i₀} (hθ : θ ∈ truncating) :
    IsMaxOn (logLik L n) truncating θ ↔
      (∀ i, ∑ k, (n (i, k) : ℝ) = ∑ k, mean L θ (i, k)) ∧
      ∑ i, (n (i, .missense) : ℝ) = ∑ i, mean L θ (i, .missense) ∧
      ∑ i, ((n (i, .nonsense) : ℝ) + n (i, .essentialSplice)) =
        ∑ i, (mean L θ (i, .nonsense) + mean L θ (i, .essentialSplice)) := by
  rw [truncating, isMaxOn_logLik_hypothesis_iff truncatingGroup hn hθ]
  have h1 : (univ.filter fun k => truncatingGroup k = 1) = {Impact.missense} := by
    decide
  have h2 : (univ.filter fun k => truncatingGroup k = 2) =
      {Impact.nonsense, Impact.essentialSplice} := by
    decide
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    have e1 := h 1 (by decide)
    have e2 := h 2 (by decide)
    rw [h1, sum_singleton, sum_singleton] at e1
    rw [h2, sum_pair (by decide), sum_pair (by decide)] at e2
    exact ⟨e1, by simpa [sum_add_distrib] using e2⟩
  · rintro ⟨e1, e2⟩ G' hG'
    fin_cases G'
    · exact absurd rfl hG'
    · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, h1, sum_singleton, sum_singleton]
      exact e1
    · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, h2, sum_pair (by decide),
        sum_pair (by decide)]
      simpa [sum_add_distrib] using e2

/-- **Score equations under neutrality**: for compatible data and a neutral `θ` (`ω ≡ 1`), `θ`
maximizes the log-likelihood over the neutral hypothesis if and only if, for every class `i`,
`t r_i Λ_i = N_i`, where `Λ_i = ∑_k L (i, k)` is the number of sites and `N_i = ∑_k n (i, k)`
the number of mutations of class `i`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem isMaxOn_logLik_neutral_iff {L n : ι × Impact → ℕ}
    (hn : Compatible L n) {θ : Params ι i₀} (hθ : θ ∈ neutral) :
    IsMaxOn (logLik L n) neutral θ ↔
      ∀ i, θ.t * θ.r i * ∑ k, (L (i, k) : ℝ) = ∑ k, (n (i, k) : ℝ) := by
  rw [neutral, isMaxOn_logLik_hypothesis_iff (fun _ : Impact => ()) hn hθ]
  have hω := (mem_neutral_iff θ).mp hθ
  have hmean : ∀ i, ∑ k, mean L θ (i, k) = θ.t * θ.r i * ∑ k, (L (i, k) : ℝ) := fun i => by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp [mean, hω]
  simp only [hmean, ne_eq, not_true_eq_false, IsEmpty.forall_iff, implies_true, and_true]
  exact forall_congr' fun i => eq_comm

/-- **Closed-form estimates under neutrality**: for compatible data in which every class has a
site (`Λ_i = ∑_k L (i, k) > 0`), a neutral `θ̂` that maximizes the log-likelihood over the
neutral hypothesis is

  `t̂ = N_{i₀} / Λ_{i₀}`, `r̂_i = (N_i / Λ_i) / (N_{i₀} / Λ_{i₀})`,

where `N_i = ∑_k n (i, k)` is the number of mutations of class `i`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem neutral_mle {L n : ι × Impact → ℕ} (hn : Compatible L n)
    (hΛ : ∀ i, 0 < ∑ k, (L (i, k) : ℝ)) {θ : Params ι i₀} (hθ : θ ∈ neutral)
    (hmax : IsMaxOn (logLik L n) neutral θ) :
    θ.t = (∑ k, (n (i₀, k) : ℝ)) / ∑ k, (L (i₀, k) : ℝ) ∧
      ∀ i, θ.r i = ((∑ k, (n (i, k) : ℝ)) / ∑ k, (L (i, k) : ℝ)) /
        ((∑ k, (n (i₀, k) : ℝ)) / ∑ k, (L (i₀, k) : ℝ)) := by
  have h := (isMaxOn_logLik_neutral_iff hn hθ).mp hmax
  have ht : θ.t = (∑ k, (n (i₀, k) : ℝ)) / ∑ k, (L (i₀, k) : ℝ) := by
    rw [eq_div_iff (hΛ i₀).ne', ← h i₀, θ.r_ref, mul_one]
  refine ⟨ht, fun i => ?_⟩
  rw [← ht, ← h i, mul_div_cancel_right₀ _ (hΛ i).ne', mul_div_cancel_left₀ _ θ.t_pos.ne']

/-- **Existence of the neutral estimate**: for compatible data in which every class has a
site, some neutral parameter maximizes the log-likelihood over the neutral hypothesis if and
only if every class has a mutation, `N_i = ∑_k n (i, k) > 0`. If a class has none, the
likelihood increases as its rate decreases to `0`, and no maximizer exists.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem exists_isMaxOn_logLik_neutral_iff {L n : ι × Impact → ℕ}
    (hn : Compatible L n) (hΛ : ∀ i, 0 < ∑ k, (L (i, k) : ℝ)) :
    (∃ θ ∈ (neutral : Set (Params ι i₀)), IsMaxOn (logLik L n) neutral θ) ↔
      ∀ i, 0 < ∑ k, (n (i, k) : ℝ) := by
  constructor
  · rintro ⟨θ, hθ, hmax⟩ i
    rw [← (isMaxOn_logLik_neutral_iff hn hθ).mp hmax i]
    have := θ.t_pos
    have := θ.r_pos i
    have := hΛ i
    positivity
  · intro hN
    set ρ : ι → ℝ := fun i => (∑ k, (n (i, k) : ℝ)) / ∑ k, (L (i, k) : ℝ) with hρ
    have hρpos : ∀ i, 0 < ρ i := fun i => div_pos (hN i) (hΛ i)
    let θ : Params ι i₀ :=
      { t := ρ i₀
        r := fun i => ρ i / ρ i₀
        ω := fun _ => 1
        t_pos := hρpos i₀
        r_pos := fun i => div_pos (hρpos i) (hρpos i₀)
        r_ref := div_self (hρpos i₀).ne'
        ω_pos := fun _ => one_pos
        ω_syn := rfl }
    have hθ : θ ∈ neutral := (mem_neutral_iff θ).mpr fun _ => rfl
    refine ⟨θ, hθ, (isMaxOn_logLik_neutral_iff hn hθ).mpr fun i => ?_⟩
    change ρ i₀ * (ρ i / ρ i₀) * _ = _
    rw [mul_div_cancel₀ _ (hρpos i₀).ne', hρ]
    exact div_mul_cancel₀ _ (hΛ i).ne'

/-! ### Known relative rates -/

/-- **Parameters with given relative rates** `r`: those whose relative rates are `r`, with the
density `t` and the ratios free, for example with the rates fixed at values shared across
genes.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Modeling variable mutation rates across genes: dNdScv". -/
def withRates (r : ι → ℝ) : Set (Params ι i₀) :=
  {θ | θ.r = r}

/-- **Score equations with given relative rates**: for compatible data and `θ` with relative
rates `r` satisfying the hypothesis given by the grouping `g`, `θ` maximizes the log-likelihood
over the parameters with rates `r` under that hypothesis if and only if, for every group `G'` of
impacts, the synonymous group included, the fitted total of the cells whose impact lies in `G'`
equals their observed total.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Modeling variable mutation rates across genes: dNdScv". -/
theorem isMaxOn_logLik_withRates_iff {G : Type*} [DecidableEq G] (g : Impact → G)
    {L n : ι × Impact → ℕ} (hn : Compatible L n) {r : ι → ℝ} {θ : Params ι i₀}
    (hθ : θ ∈ withRates r ∩ hypothesis g) :
    IsMaxOn (logLik L n) (withRates r ∩ hypothesis g) θ ↔
      ∀ G', ∑ k with g k = G', ∑ i, (n (i, k) : ℝ) = ∑ k with g k = G', ∑ i, mean L θ (i, k) := by
  constructor
  · intro hmax G'
    obtain ⟨fam, hfamH, hfamr, hfam⟩ := group_family g hθ.2 G'
    exact group_score g hn hmax G' fam (fun s => ⟨(hfamr s).trans hθ.1, hfamH s⟩) hfam
  · intro hgrp θ' hθ'
    have hA := logLik_le_add hn θ' θ
    suffices hzero : ∑ c, ((n c : ℝ) - mean L θ c) * (pred θ' c - pred θ c) = 0 by
      simpa [hzero] using hA
    have hr : θ'.r = θ.r := hθ'.1.trans hθ.1.symm
    set b : Impact → ℝ := fun k => log θ'.t + log (θ'.ω k) - (log θ.t + log (θ.ω k)) with hb
    have hpred : ∀ c, pred θ' c - pred θ c = b c.2 := fun c => by
      simp only [pred, hb, hr]
      ring
    simp only [hpred]
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [← sum_mul]
    refine sum_mul_eq_zero_of_fibers g _ b (fun k k' h => by
      simp only [hb, hθ.2 k k' h, hθ'.2 k k' h]) fun k₀ => Or.inr ?_
    have := hgrp (g k₀)
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    simpa only [sum_sub_distrib] using this

/-- **Closed-form estimates with given relative rates**: for compatible data, let `θ̂` with
relative rates `r` maximize the log-likelihood over all parameters with rates `r`, and let the
synonymous sites carry positive weight, `E_s(r) = ∑_i r_i L (i, s) > 0`. Then

  `t̂ = n_s / E_s(r)` and `ω̂_k = (n_k / E_k(r)) / (n_s / E_s(r))`

for every impact `k` with `E_k(r) = ∑_i r_i L (i, k) > 0`, where `n_k = ∑_i n (i, k)` is the
number of mutations of impact `k`: the synonymous mutations alone estimate the density, and each
ratio is the observed number of mutations of its impact over the number `t̂ E_k(r)` expected
under neutrality.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Modeling variable mutation rates across genes: dNdScv". -/
theorem withRates_mle {L n : ι × Impact → ℕ} (hn : Compatible L n) {r : ι → ℝ}
    {θ : Params ι i₀} (hθ : θ ∈ withRates r) (hmax : IsMaxOn (logLik L n) (withRates r) θ)
    (hs : 0 < ∑ i, r i * L (i, .synonymous)) :
    θ.t = (∑ i, (n (i, .synonymous) : ℝ)) / ∑ i, r i * L (i, .synonymous) ∧
      ∀ k, 0 < ∑ i, r i * L (i, k) →
        θ.ω k = ((∑ i, (n (i, k) : ℝ)) / ∑ i, r i * L (i, k)) /
          ((∑ i, (n (i, .synonymous) : ℝ)) / ∑ i, r i * L (i, .synonymous)) := by
  have hset : (withRates r : Set (Params ι i₀)) ∩ hypothesis id = withRates r := by
    rw [hypothesis_id, Set.inter_univ]
  have hθ' : θ ∈ withRates r ∩ hypothesis id := hset.symm ▸ hθ
  rw [← hset, isMaxOn_logLik_withRates_iff id hn hθ'] at hmax
  have key : ∀ k, ∑ i, (n (i, k) : ℝ) = θ.t * θ.ω k * ∑ i, r i * L (i, k) := fun k => by
    have := hmax k
    simp only [id, sum_filter, sum_ite_eq', mem_univ, ↓reduceIte] at this
    rw [this, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mean, show θ.r = r from hθ]
    ring
  have ht : θ.t = (∑ i, (n (i, .synonymous) : ℝ)) / ∑ i, r i * L (i, .synonymous) := by
    rw [eq_div_iff hs.ne', key, θ.ω_syn, mul_one]
  refine ⟨ht, fun k hk => ?_⟩
  rw [← ht, key k]
  have ht0 : θ.t ≠ 0 := θ.t_pos.ne'
  field_simp

/-- **Closed-form neutral estimate with given relative rates**: for compatible data, let `θ̂`
with relative rates `r` and `ω ≡ 1` maximize the log-likelihood over the neutral parameters with
rates `r`, and let `E(r) = ∑_{(i, k)} r_i L (i, k) > 0`. Then `t̂ = N / E(r)`, where
`N = ∑_{(i, k)} n (i, k)` is the total number of mutations.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Modeling variable mutation rates across genes: dNdScv". -/
theorem withRates_neutral_mle {L n : ι × Impact → ℕ} (hn : Compatible L n) {r : ι → ℝ}
    {θ : Params ι i₀} (hθ : θ ∈ withRates r ∩ neutral)
    (hmax : IsMaxOn (logLik L n) (withRates r ∩ neutral) θ) (hE : 0 < ∑ c, r c.1 * L c) :
    θ.t = (∑ c, (n c : ℝ)) / ∑ c, r c.1 * L c := by
  rw [neutral, isMaxOn_logLik_withRates_iff (fun _ : Impact => ()) hn hθ] at hmax
  have h := hmax ()
  simp only [filter_true] at h
  rw [sum_comm] at h
  have hω := (mem_neutral_iff θ).mp hθ.2
  rw [eq_div_iff hE.ne', Fintype.sum_prod_type, Fintype.sum_prod_type, h]
  conv_rhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mean, hω, show θ.r = r from hθ.1]
  ring

/-! ### The likelihood ratio statistic -/

/-- **The log-likelihood is at most the saturated log-likelihood**: for compatible data,
`ℓ(θ) ≤ ∑_c (n c log n c - n c - log (n c)!)`, the value at the cell means `μ c = n c`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem logLik_le_saturated {L n : ι × Impact → ℕ} (hn : Compatible L n) (θ : Params ι i₀) :
    logLik L n θ ≤ ∑ c, ((n c : ℝ) * log (n c) - n c - log ((n c)! : ℝ)) := by
  unfold logLik PoissonLikelihood.poissonLogLik
  refine sum_le_sum fun c _ => ?_
  by_cases hL : L c = 0
  · simp [hn c hL, mean, hL]
  · have hμ := (mean_pos_iff L θ c).mpr hL
    by_cases hnc : n c = 0
    · simp [hnc, hμ.le]
    · have hnpos : (0 : ℝ) < n c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnc)
      have h := Real.log_le_sub_one_of_pos (div_pos hμ hnpos)
      rw [Real.log_div hμ.ne' hnpos.ne'] at h
      have h' := mul_le_mul_of_nonneg_left h hnpos.le
      have h3 : (n c : ℝ) * (mean L θ c / n c - 1) = mean L θ c - n c := by
        field_simp
      linarith

/-- **The log-likelihood values are bounded above** for compatible data, so their supremum over
any nonempty set of parameters is finite.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem bddAbove_logLik_image {L n : ι × Impact → ℕ} (hn : Compatible L n)
    (H : Set (Params ι i₀)) : BddAbove (logLik L n '' H) :=
  ⟨_, Set.forall_mem_image.mpr fun θ _ => logLik_le_saturated hn θ⟩

/-- **Likelihood ratio statistic** for testing the hypothesis `H₀` against `H₁`:
`2 (sup_{θ ∈ H₁} ℓ(θ) - sup_{θ ∈ H₀} ℓ(θ))`, with each supremum taken as `sSup` of the set of
log-likelihood values over the hypothesis; by the convention for `sSup` on `ℝ`, the supremum of
an empty set, or of a set that is not bounded above, is `0`. The source's test of neutrality
against one truncating ratio is `lrtStatistic L n neutral truncating`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
noncomputable def lrtStatistic (L n : ι × Impact → ℕ) (H₀ H₁ : Set (Params ι i₀)) : ℝ :=
  2 * (sSup (logLik L n '' H₁) - sSup (logLik L n '' H₀))

/-- **The likelihood ratio statistic of nested hypotheses is nonnegative**: for compatible data
and `∅ ≠ H₀ ⊆ H₁`, `0 ≤ 2 (sup_{H₁} ℓ - sup_{H₀} ℓ)`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem lrtStatistic_nonneg {L n : ι × Impact → ℕ} (hn : Compatible L n)
    {H₀ H₁ : Set (Params ι i₀)} (hne : H₀.Nonempty) (hsub : H₀ ⊆ H₁) :
    0 ≤ lrtStatistic L n H₀ H₁ := by
  have := csSup_le_csSup (bddAbove_logLik_image hn H₁) (hne.image _) (Set.image_mono hsub)
  unfold lrtStatistic
  linarith

/-- **The likelihood ratio statistic at the estimates**: for compatible data and groupings
`g₀`, `g₁`, if `θ̂₀` maximizes the log-likelihood over `hypothesis g₀` and `θ̂₁` over
`hypothesis g₁` (each in its hypothesis), then

  `lrtStatistic = 2 ∑_c n c (log μ̂₁ c - log μ̂₀ c)`,

where `μ̂₀`, `μ̂₁` are the fitted cell means: both fits reproduce the class totals, so the total
fitted means cancel. A cell without mutations contributes `0`.

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
theorem lrtStatistic_eq_sum {G₀ G₁ : Type*}
    {g₀ : Impact → G₀} {g₁ : Impact → G₁} {L n : ι × Impact → ℕ} (hn : Compatible L n)
    {θ₀ θ₁ : Params ι i₀} (hθ₀ : θ₀ ∈ hypothesis g₀) (hθ₁ : θ₁ ∈ hypothesis g₁)
    (h₀ : IsMaxOn (logLik L n) (hypothesis g₀) θ₀)
    (h₁ : IsMaxOn (logLik L n) (hypothesis g₁) θ₁) :
    lrtStatistic L n (hypothesis (i₀ := i₀) g₀) (hypothesis (i₀ := i₀) g₁) =
      2 * ∑ c, (n c : ℝ) * (log (mean L θ₁ c) - log (mean L θ₀ c)) := by
  classical
  have hsup : ∀ {H : Set (Params ι i₀)} {θ : Params ι i₀}, θ ∈ H → IsMaxOn (logLik L n) H θ →
      sSup (logLik L n '' H) = logLik L n θ := fun hθ hmax =>
    IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hθ, Set.forall_mem_image.mpr fun _ h => hmax h⟩
  have htot : ∀ θ : Params ι i₀, (∀ i, ∑ k, (n (i, k) : ℝ) = ∑ k, mean L θ (i, k)) →
      ∑ c, mean L θ c = ∑ c, (n c : ℝ) := fun θ hrow => by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => (hrow i).symm
  have e₀ := htot θ₀ ((isMaxOn_logLik_hypothesis_iff g₀ hn hθ₀).mp h₀).1
  have e₁ := htot θ₁ ((isMaxOn_logLik_hypothesis_iff g₁ hn hθ₁).mp h₁).1
  rw [lrtStatistic, hsup hθ₀ h₀, hsup hθ₁ h₁]
  unfold logLik PoissonLikelihood.poissonLogLik
  simp only [sum_sub_distrib] at *
  rw [e₀, e₁]
  simp only [mul_sub, sum_sub_distrib]
  ring

end Domains.Biology.CancerGenomics.PoissonDNdS
