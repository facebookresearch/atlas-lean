/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.WrightFisherChain
public import Domains.Biology.DriftCorrectedHaplotypeMoments
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Order.Filter.Extr
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Gaussian approximation to pooled-sequencing time-series likelihoods -/

@[expose] public section

namespace WantedExt.Biology.PooledSequencingGaussianLikelihoodWanted

open MeasureTheory ProbabilityTheory Filter WithLp
open scoped BigOperators Topology

abbrev Site (T L : ℕ) := Fin T × Fin L
abbrev Coordinate (T L R : ℕ) := Site T L × Fin R
abbrev Path (T L : ℕ) := Site T L → unitInterval
abbrev Vector (T L R : ℕ) := EuclideanSpace ℝ (Coordinate T L R)
abbrev Haplotype (L : ℕ) := Fin L → Bool

/-- Founding haplotype frequencies, with `true` denoting allele `A₁`. -/
abbrev Founders (L : ℕ) := Haplotype L → ℝ

/-- Model parameters for `L` loci: an effective population size `effectiveSize : ℕ`, a selection
coefficient `selection`, a dominance coefficient `dominance`, and `recombination : Fin (L - 1) →
ℝ`, whose entry `j` is the recombination fraction between loci `j` and `j + 1`. -/
structure Parameters (L : ℕ) where
  effectiveSize : ℕ
  selection : ℝ
  dominance : ℝ
  recombination : Fin (L - 1) → ℝ

/-- The parameters with `0 < N`, `0 < 1 + s`, `0 < 1 + h s`, every `r_k ∈ [0, 1/2]`, and `G₀ h =
counts h / (2N)` for some haplotype counts `counts` with total `2N`, where `N`, `s`, `h` and
`r_k` are `θ.effectiveSize`, `θ.selection`, `θ.dominance` and `θ.recombination k`. -/
def admissibleParameters {L : ℕ} (G₀ : Founders L) : Set (Parameters L) :=
  {θ | 0 < θ.effectiveSize ∧ 0 < 1 + θ.selection ∧
    0 < 1 + θ.dominance * θ.selection ∧
    (∀ j, θ.recombination j ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
    ∃ counts : Haplotype L → ℕ, (∑ h, counts h = 2 * θ.effectiveSize) ∧
      ∀ h, G₀ h = (counts h : ℝ) / (2 * (θ.effectiveSize : ℝ))}

def ValidFrequencies {L : ℕ} (z : Founders L) : Prop :=
  (∀ h, 0 ≤ z h) ∧ ∑ h, z h = 1

noncomputable def alleleFrequency {L : ℕ} (z : Founders L) (j : Fin L) : ℝ :=
  ∑ h, if h j then z h else 0

/-- Diploid relative fitnesses are `1`, `1 + hs`, and `1 + s`. -/
noncomputable def fitness {L : ℕ} (θ : Parameters L) (candidate : Fin L)
    (a b : Haplotype L) : ℝ :=
  if a candidate = b candidate then
    if a candidate then 1 + θ.selection else 1
  else 1 + θ.dominance * θ.selection

/-- The parental chromosome switches independently at each adjacent interval. The initial
chromosome is chosen fairly; this is the no-interference recombination convention. -/
noncomputable def inheritanceWeight {L : ℕ} (θ : Parameters L)
    (m : Haplotype L) : ℝ :=
  (1 / 2 : ℝ) * ∏ j : Fin (L - 1),
    if m ⟨j.val, by omega⟩ = m ⟨j.val + 1, by omega⟩ then
      1 - θ.recombination j else θ.recombination j

def inheritedHaplotype {L : ℕ} (a b m : Haplotype L) : Haplotype L :=
  fun j => if m j then a j else b j

noncomputable def meanFitness {L : ℕ} (θ : Parameters L) (candidate : Fin L)
    (z : Founders L) : ℝ :=
  ∑ a, ∑ b, z a * z b * fitness θ candidate a b

/-- The frequency of gamete `h` after random mating, viability selection at `candidate` and
recombination, before drift: the sum of `z a * z b * fitness θ candidate a b * inheritanceWeight
θ m` over the parents `a`, `b` and inheritance patterns `m` that give `h`, divided by the mean
fitness `∑ a, ∑ b, z a * z b * fitness θ candidate a b`. -/
noncomputable def gameteFrequencies {L : ℕ} (θ : Parameters L) (candidate : Fin L)
    (z : Founders L) (h : Haplotype L) : ℝ :=
  (∑ a, ∑ b, ∑ m : Haplotype L,
    if inheritedHaplotype a b m = h then
      z a * z b * fitness θ candidate a b * inheritanceWeight θ m else 0) /
        meanFitness θ candidate z

/-- Drift samples `2N` gametes multinomially, as in the canonical two-locus `transition`.
The point-mass extension is used only outside valid gamete probability vectors. -/
noncomputable def haplotypeTransition {L : ℕ} (θ : Parameters L) (candidate : Fin L)
    (z : Founders L) : PMF (Founders L) := by
  classical
  exact if h : ValidFrequencies (gameteFrequencies θ candidate z) then
    (multinomial (2 * θ.effectiveSize) (gameteFrequencies θ candidate z) h.1 h.2).map
      (fun counts h => (counts h : ℝ) / (2 * (θ.effectiveSize : ℝ)))
  else PMF.pure z

/-- Joint states through generation `n`, with the last state repeated after `n`. -/
noncomputable def haplotypeHistoryLaw {L : ℕ} (θ : Parameters L) (candidate : Fin L) :
    ℕ → Founders L → PMF (ℕ → Founders L)
  | 0, z => PMF.pure (fun _ => z)
  | n + 1, z => (haplotypeTransition θ candidate z).bind fun y =>
      (haplotypeHistoryLaw θ candidate n y).map
        (fun p m => if m = 0 then z else p (m - 1))

/-- The law of the `A₁` allele frequencies at the sampling times: site `(i, j)` records the
frequency of `A₁` at locus `j` of the haplotype chain started at `G₀`, at generation `t i`,
projected onto `[0, 1]` (the projection changes nothing on valid frequencies). -/
noncomputable def wrightFisherPathLaw {T L : ℕ} (G₀ : Founders L) (θ : Parameters L)
    (t : Fin T → ℕ) (candidate : Fin L) : Measure (Path T L) :=
  ((haplotypeHistoryLaw θ candidate (∑ i, t i) G₀).map fun p a =>
    Set.projIcc (0 : ℝ) 1 (by norm_num) (alleleFrequency (p (t a.1)) a.2)).toMeasure

/-- `(1 - ∏ (1 - 2 r_k)) / 2`, the product running over the adjacent intervals `k` between loci `j`
and `v` (so `0` when `j = v`), where `r_k` is `θ.recombination k`. -/
noncomputable def pairRecombination {L : ℕ} (θ : Parameters L) (j v : Fin L) : ℝ :=
  (1 - ∏ k : Fin (L - 1),
    if min j.val v.val ≤ k.val ∧ k.val < max j.val v.val then
      1 - 2 * θ.recombination k else 1) / 2

noncomputable def twoLocusFounders {L : ℕ} (z : Founders L) (j v : Fin L) :
    WantedExt.Biology.DriftCorrectedHaplotypeMomentsWanted.Frequencies :=
  fun g => ∑ h, if (h j, h v) = g then z h else 0

/-- The number of founding copies carrying `A₁` (`true`) at locus `j`, that is `∑ h, if h j then
counts h else 0`, capped at `M` so that it lies in `Fin (M + 1)`. -/
noncomputable def founderAlleleCount {L : ℕ} (M : ℕ) (counts : Haplotype L → ℕ)
    (j : Fin L) : Fin (M + 1) :=
  ⟨min (∑ h, if h j then counts h else 0) M,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- The law of the allele frequency `j / M` after `t` generations of the neutral one-locus
Wright–Fisher chain `wrightFisher M`, started from `i` copies. -/
noncomputable def neutralOneLocusLaw (M t : ℕ) (i : Fin (M + 1)) : Measure ℝ :=
  ∑ j : Fin (M + 1),
    ENNReal.ofReal
      ((MathlibExt.Biology.PopulationGenetics.WrightFisherChain.wrightFisher M).matPow t i j) •
        Measure.dirac ((j : ℝ) / M)

/-- Exact two-locus, two-generation allele-frequency law at times `t` and `t + u`. -/
noncomputable def neutralTwoLocusLaw (N : ℕ) (r : ℝ) (t u : ℕ)
    (z : WantedExt.Biology.DriftCorrectedHaplotypeMomentsWanted.Frequencies) :
    Measure (ℝ × ℝ) :=
  (WantedExt.Biology.DriftCorrectedHaplotypeMomentsWanted.twoGenerationLaw N r t u z).toMeasure.map
    (fun p => (MathlibExt.Biology.PopulationGenetics.Linkage.alleleFreqFst p.1 true,
      MathlibExt.Biology.PopulationGenetics.Linkage.alleleFreqSnd p.2 true))

/-- The neutral joint law of the `A₁` frequencies at sites `a` and `b`. If `t a.1 ≤ t b.1`, it is
`neutralTwoLocusLaw N (pairRecombination θ a.2 b.2) (t a.1) (t b.1 - t a.1)` started from the
two-locus founding frequencies of loci `a.2`, `b.2`. Otherwise it is the same law for the
swapped pair, with its coordinates swapped back. Coincident loci get zero recombination and
diagonal founding haplotypes. -/
noncomputable def neutralPairLaw {T L : ℕ} (G₀ : Founders L) (θ : Parameters L)
    (t : Fin T → ℕ) (a b : Site T L) : Measure (ℝ × ℝ) :=
  if t a.1 ≤ t b.1 then
    neutralTwoLocusLaw θ.effectiveSize (pairRecombination θ a.2 b.2)
      (t a.1) (t b.1 - t a.1) (twoLocusFounders G₀ a.2 b.2)
  else
    (neutralTwoLocusLaw θ.effectiveSize (pairRecombination θ b.2 a.2)
      (t b.1) (t a.1 - t b.1) (twoLocusFounders G₀ b.2 a.2)).map Prod.swap

/-- Independent replicates of the complete path, preserving dependence within each path. -/
noncomputable def replicateLaw {T L : ℕ} (R : ℕ) (P : Measure (Path T L)) :
    Measure (Coordinate T L R → unitInterval) :=
  (Measure.pi fun _ : Fin R => P).map (fun x a => x a.2 a.1)

noncomputable def frequencyVector {T L R : ℕ}
    (x : Coordinate T L R → unitInterval) : Vector T L R :=
  toLp 2 (fun a => (x a : ℝ))

noncomputable def latentLaw {T L : ℕ} (R : ℕ) (P : Measure (Path T L)) :
    Measure (Vector T L R) :=
  (replicateLaw R P).map frequencyVector

/-- Given latent frequencies `x`, the read counts are independent across coordinates, with `D a ∼
Binomial(c a, x a)`. -/
noncomputable def samplingLaw {T L R : ℕ} (c : Coordinate T L R → ℕ)
    (x : Coordinate T L R → unitInterval) : Measure (Coordinate T L R → ℕ) :=
  Measure.pi fun a => binomial (c a) (x a)

noncomputable def observedLaw {T L : ℕ} (R : ℕ) (P : Measure (Path T L))
    (c : Coordinate T L R → ℕ) : Measure (Coordinate T L R → ℕ) :=
  (replicateLaw R P).bind (samplingLaw c)

/-- The binomial product on real coordinates; its probabilistic interpretation is on the cube. -/
noncomputable def binomialWeight {T L R : ℕ} (c D : Coordinate T L R → ℕ)
    (x : Vector T L R) : ℝ :=
  ∏ a, (Nat.choose (c a) (D a) : ℝ) * x a ^ D a * (1 - x a) ^ (c a - D a)

def cube (T L R : ℕ) : Set (Vector T L R) :=
  {x | ∀ a, x a ∈ Set.Icc (0 : ℝ) 1}

noncomputable def exactLikelihood {T L : ℕ} (R : ℕ) (P : Measure (Path T L))
    (c D : Coordinate T L R → ℕ) : ℝ :=
  (observedLaw R P c).real {D}

noncomputable def pathMean {T L : ℕ} (P : Measure (Path T L)) (a : Site T L) : ℝ :=
  ∫ x, (x a : ℝ) ∂P

noncomputable def pathCovariance {T L : ℕ} (P : Measure (Path T L))
    (a b : Site T L) : ℝ :=
  covariance (fun x => (x a : ℝ)) (fun x => (x b : ℝ)) P

noncomputable def gaussianMean {T L : ℕ} (R : ℕ) (P : Measure (Path T L)) : Vector T L R :=
  toLp 2 (fun a => pathMean P a.1)

/-- The matrix whose entry for two coordinates of the same replicate is `pathCovariance P` of their
sites, and `0` for coordinates of different replicates. -/
noncomputable def gaussianCovariance {T L : ℕ} (R : ℕ) (P : Measure (Path T L)) :
    Matrix (Coordinate T L R) (Coordinate T L R) ℝ :=
  fun a b => if a.2 = b.2 then pathCovariance P a.1 b.1 else 0

/-- The multivariate Gaussian with mean `gaussianMean R P` (the path means, repeated in each
replicate) and covariance `gaussianCovariance R P`, not restricted to the cube; it may be
singular. -/
noncomputable def gaussianLaw {T L : ℕ} (R : ℕ) (P : Measure (Path T L)) :
    Measure (Vector T L R) :=
  multivariateGaussian (gaussianMean R P) (gaussianCovariance R P)

/-- The integral over the cube `[0, 1]^(T × L × R)` of `binomialWeight c D` against the Gaussian
`multivariateGaussian m K`, without renormalization. -/
noncomputable def likelihoodFromMoments {T L R : ℕ} (m : Vector T L R)
    (K : Matrix (Coordinate T L R) (Coordinate T L R) ℝ)
    (c D : Coordinate T L R → ℕ) : ℝ :=
  ∫ x in cube T L R, binomialWeight c D x ∂multivariateGaussian m K

noncomputable def gaussianLikelihood {T L : ℕ} (R : ℕ) (P : Measure (Path T L))
    (c D : Coordinate T L R → ℕ) : ℝ :=
  likelihoodFromMoments (gaussianMean R P) (gaussianCovariance R P) c D

/-- Ordinary Lebesgue Gaussian density, used only with positive definite covariance. -/
noncomputable def densityFromMoments {T L R : ℕ} (m : Vector T L R)
    (K : Matrix (Coordinate T L R) (Coordinate T L R) ℝ)
    (x : Vector T L R) : ℝ :=
  Real.exp (-(∑ a, ∑ b, (x a - m a) * K⁻¹ a b * (x b - m b)) / 2) /
    (Real.sqrt (2 * Real.pi) ^ (T * L * R) * Real.sqrt K.det)

noncomputable def gaussianDensity {T L : ℕ} (R : ℕ) (P : Measure (Path T L))
    (x : Vector T L R) : ℝ :=
  densityFromMoments (gaussianMean R P) (gaussianCovariance R P) x

noncomputable def observedFrequencies {T L R : ℕ}
    (c D : Coordinate T L R → ℕ) : Vector T L R :=
  toLp 2 (fun a => (D a : ℝ) / c a)

/-- The product `∏ a, (c a + 1)` over all coordinates. -/
noncomputable def coverageScale {T L R : ℕ} (c : Coordinate T L R → ℕ) : ℝ :=
  ∏ a, ((c a : ℝ) + 1)

/-- If `K` is positive definite, then:
- `multivariateGaussian m K` has Lebesgue density `densityFromMoments m K`;
- `likelihoodFromMoments m K c D` is the integral over the cube of `binomialWeight c D` times
  that density;
- for positive coverages `C n` tending to infinity in every coordinate, and counts `E n ≤ C n`
  whose frequencies `E n / C n` converge to a point `q` of the cube, `coverageScale (C n) *
  likelihoodFromMoments m K (C n) (E n)` tends to `densityFromMoments m K q`, and its ratio to the
  density at `E n / C n` tends to `1`. -/
def GaussianLikelihoodProperties {T L R : ℕ} (m : Vector T L R)
    (K : Matrix (Coordinate T L R) (Coordinate T L R) ℝ)
    (c D : Coordinate T L R → ℕ) : Prop :=
  K.PosDef →
    multivariateGaussian m K =
      volume.withDensity (fun x => ENNReal.ofReal (densityFromMoments m K x)) ∧
    likelihoodFromMoments m K c D =
      (∫ x in cube T L R, binomialWeight c D x * densityFromMoments m K x) ∧
    (∀ (C E : ℕ → Coordinate T L R → ℕ) (q : Vector T L R),
      (∀ n a, 0 < C n a) → (∀ n a, E n a ≤ C n a) →
      (∀ a, Tendsto (fun n => C n a) atTop atTop) → q ∈ cube T L R →
      Tendsto (fun n => observedFrequencies (C n) (E n)) atTop (𝓝 q) →
      Tendsto (fun n => coverageScale (C n) * likelihoodFromMoments m K (C n) (E n))
        atTop (𝓝 (densityFromMoments m K q)) ∧
      Tendsto (fun n => coverageScale (C n) * likelihoodFromMoments m K (C n) (E n) /
        densityFromMoments m K (observedFrequencies (C n) (E n))) atTop (𝓝 1))

/-- The mean `∫ y, y ∂one (t a.1) a.2` of the supplied one-locus law at site `a`. -/
noncomputable def sourceMean {T L : ℕ} (t : Fin T → ℕ)
    (one : ℕ → Fin L → Measure ℝ) (a : Site T L) : ℝ :=
  ∫ y, y ∂one (t a.1) a.2

/-- `∫ y, y.1 * y.2 ∂two (t a.1) (t b.1) a.2 b.2 - sourceMean t one a * sourceMean t one b`, the
covariance at sites `a`, `b` computed from the supplied two-locus law and the supplied means. -/
noncomputable def sourceCovariance {T L : ℕ} (t : Fin T → ℕ)
    (one : ℕ → Fin L → Measure ℝ)
    (two : ℕ → ℕ → Fin L → Fin L → Measure (ℝ × ℝ)) (a b : Site T L) : ℝ :=
  (∫ y, y.1 * y.2 ∂two (t a.1) (t b.1) a.2 b.2) -
    sourceMean t one a * sourceMean t one b

/-- Probability laws on the frequency cube whose supplied covariance is positive semidefinite. -/
def ValidMomentSources {T L : ℕ} (t : Fin T → ℕ)
    (one : ℕ → Fin L → Measure ℝ)
    (two : ℕ → ℕ → Fin L → Fin L → Measure (ℝ × ℝ)) : Prop :=
  (∀ a : Site T L, IsProbabilityMeasure (one (t a.1) a.2) ∧
    one (t a.1) a.2 (Set.Icc (0 : ℝ) 1) = 1) ∧
  (∀ a b : Site T L, IsProbabilityMeasure (two (t a.1) (t b.1) a.2 b.2) ∧
    two (t a.1) (t b.1) a.2 b.2 (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1) ∧
  Matrix.PosSemidef (sourceCovariance t one two)

noncomputable def sourceGaussianMean {T L : ℕ} (R : ℕ) (t : Fin T → ℕ)
    (one : ℕ → Fin L → Measure ℝ) : Vector T L R :=
  toLp 2 (fun a => sourceMean t one a.1)

noncomputable def sourceGaussianCovariance {T L : ℕ} (R : ℕ) (t : Fin T → ℕ)
    (one : ℕ → Fin L → Measure ℝ)
    (two : ℕ → ℕ → Fin L → Fin L → Measure (ℝ × ℝ)) :
    Matrix (Coordinate T L R) (Coordinate T L R) ℝ :=
  fun a b => if a.2 = b.2 then sourceCovariance t one two a.1 b.1 else 0

/-- A Gaussian using supplied approximate selected moments and iid replicate blocks. -/
noncomputable def selectedGaussianLaw {T L : ℕ} (R : ℕ) (t : Fin T → ℕ)
    (one : ℕ → Fin L → Measure ℝ)
    (two : ℕ → ℕ → Fin L → Fin L → Measure (ℝ × ℝ)) : Measure (Vector T L R) :=
  multivariateGaussian (sourceGaussianMean R t one) (sourceGaussianCovariance R t one two)

noncomputable def selectedGaussianLikelihood {T L : ℕ} (R : ℕ) (t : Fin T → ℕ)
    (one : ℕ → Fin L → Measure ℝ)
    (two : ℕ → ℕ → Fin L → Fin L → Measure (ℝ × ℝ))
    (c D : Coordinate T L R → ℕ) : ℝ :=
  likelihoodFromMoments (sourceGaussianMean R t one) (sourceGaussianCovariance R t one two) c D

/-- `θ` lies in `A` and maximizes `ℓ` on `A`. -/
def IsLikelihoodEstimate {Θ : Type*} (ℓ : Θ → ℝ) (A : Set Θ) (θ : Θ) : Prop :=
  θ ∈ A ∧ IsMaxOn ℓ A θ

/-- Twice the log likelihood ratio, interpreted at positive fitted likelihoods. -/
noncomputable def likelihoodRatioStatistic {Θ : Type*} (ℓ : Θ → ℝ) (θ₀ θ₁ : Θ) : ℝ :=
  2 * Real.log (ℓ θ₁ / ℓ θ₀)

/-- Two properties of `ℓ` on subsets of `admissible`:
- `θ` is a likelihood estimate on `A` exactly when `θ ∈ A` and `ℓ ζ ≤ ℓ θ` for every `ζ ∈ A`;
- for nested sets `A₀ ⊆ A₁` with likelihood estimates `θ₀`, `θ₁` of positive likelihood,
  `likelihoodRatioStatistic ℓ θ₀ θ₁ = 2 (log ℓ θ₁ - log ℓ θ₀)`, and it is nonnegative. -/
def LikelihoodInference {Θ : Type*} (ℓ : Θ → ℝ) (admissible : Set Θ) : Prop :=
  (∀ (A : Set Θ) (θ : Θ), A ⊆ admissible →
    IsLikelihoodEstimate ℓ A θ ↔ θ ∈ A ∧ ∀ ζ ∈ A, ℓ ζ ≤ ℓ θ) ∧
  (∀ (A₀ A₁ : Set Θ) (θ₀ θ₁ : Θ), A₀ ⊆ A₁ → A₁ ⊆ admissible →
    IsLikelihoodEstimate ℓ A₀ θ₀ → IsLikelihoodEstimate ℓ A₁ θ₁ →
    0 < ℓ θ₀ → 0 < ℓ θ₁ →
    likelihoodRatioStatistic ℓ θ₀ θ₁ = 2 * (Real.log (ℓ θ₁) - Real.log (ℓ θ₀)) ∧
    0 ≤ likelihoodRatioStatistic ℓ θ₀ θ₁)

/-- **Pooled-sequencing likelihood and its Gaussian approximation.**
The latent law is the founder-initialized multi-locus diploid Wright–Fisher chain:
random mating, relative fitnesses `1`, `1 + hs`, `1 + s` at `candidate`, meiosis with
independent adjacent-interval switches, and multinomial sampling of `2N` gametes.
Founders are nonnegative normalized frequencies of an integer configuration of `2N`
gametes. Positive fitnesses allow overdominance (`h > 1`). Recombination is indexed by
the `L - 1` adjacent intervals; the pairwise fraction is
`(1 - ∏(1 - 2r)) / 2` over the intervening intervals. This no-interference convention is
the formalization's choice: the source gives recombination fractions only within its two-
and three-locus models. Sampling generations are strictly increasing. There is at least one
sampling generation, locus and replicate, and every read count is at most its coverage.

In the neutral case, one-site marginals are the canonical `wrightFisher (2N)` laws,
and two-site, two-time marginals are projections of the canonical haplotype
`twoGenerationLaw`. These are conclusions, including coincident loci, both time
orders, and temporal covariances. Their integrals determine the exact mean and
covariance; no low-dimensional marginal identity is assumed. The drift-corrected
expansion of these moments has a remainder and is not asserted to be exact here.
For selection, the source uses approximate low-dimensional calculations. The
selected clause takes supplied one- and two-locus probability laws supported on the
frequency cube, a positive semidefinite moment matrix, and explicit moment-error
bounds; its Gaussian reproduces those supplied moments within the assumed errors
of the full Wright–Fisher moments. No selected marginal equality or error rate is
claimed. Both this selected approximation and the ideal Gaussian, which uses the
exact full-law moments for every parameter, define likelihoods with the density,
deep-coverage, and conditional inference properties below.

Sequencing is independently binomial conditional on the latent path. The exact
likelihood is a measure integral, allowing discrete finite-population laws; its
Lebesgue-density form is conditional on such a representation. The unrestricted
Gaussian matches the exact first two moments, retaining linkage and temporal
covariance and iid replicate blocks.
Only the likelihood integral is restricted to the cube, without renormalization
or a claim that restriction preserves moments. Singular covariance is allowed;
an ordinary density and the deep-coverage clauses require positive definiteness.

For valid positive coverages growing in every coordinate and frequencies converging
in the cube, the likelihood multiplied by `∏(c + 1)` converges to the Gaussian
density, and its ratio to that density at `D/c` converges to one. The proportionality
factor is independent of parameters. Estimates and nested likelihood-ratio
statistics use admissible parameter sets and are conditional on fitted maxima
and positive likelihoods. Selected approximation families have valid moment
sources at every admissible parameter. No existence,
consistency, or reference-distribution guarantee is asserted.

Source: J. Terhorst, C. Schlötterer and Y. S. Song, "Multi-locus analysis of genomic
time series data from experimental evolution", PLoS Genetics 11 (2015), e1005069,
https://doi.org/10.1371/journal.pgen.1005069, equations (1)–(4), (10), and Methods.
The normalized binomial-kernel limit specifies the deep-coverage approximation. -/
theorem_wanted pooledSequencingGaussianLikelihood (T L R : ℕ)
    (hT : 0 < T) (hL : 0 < L) (hR : 0 < R)
    (t : Fin T → ℕ) (ht : StrictMono t) (candidate : Fin L)
    (G₀ : Founders L) (hG₀ : ∀ h, 0 ≤ G₀ h) (hG₁ : ∑ h, G₀ h = 1)
    (θ : Parameters L) (hN : 0 < θ.effectiveSize)
    (hFitness₁ : 0 < 1 + θ.selection)
    (hFitnessHet : 0 < 1 + θ.dominance * θ.selection)
    (hr : ∀ j, θ.recombination j ∈ Set.Icc (0 : ℝ) (1 / 2))
    (counts₀ : Haplotype L → ℕ) (hCounts : ∑ h, counts₀ h = 2 * θ.effectiveSize)
    (hFounders : ∀ h, G₀ h = (counts₀ h : ℝ) / (2 * (θ.effectiveSize : ℝ)))
    (c D : Coordinate T L R → ℕ) (hD : ∀ a, D a ≤ c a) :
    let P := wrightFisherPathLaw G₀ θ t candidate
    θ ∈ admissibleParameters G₀ ∧
    (∀ z : Founders L, ValidFrequencies z →
      ValidFrequencies (gameteFrequencies θ candidate z)) ∧
    (∀ p, haplotypeHistoryLaw θ candidate (∑ i, t i) G₀ p ≠ 0 →
      ∀ n, ValidFrequencies (p n)) ∧
    IsProbabilityMeasure P ∧
    (∀ x : Coordinate T L R → unitInterval,
      (samplingLaw c x).real {D} = binomialWeight c D (frequencyVector x)) ∧
    (exactLikelihood R P c D = ∫ x in cube T L R, binomialWeight c D x ∂latentLaw R P) ∧
    (∀ p : Vector T L R → ℝ, Measurable p → (∀ x, 0 ≤ p x) →
      latentLaw R P = (volume.restrict (cube T L R)).withDensity (fun x => ENNReal.ofReal (p x)) →
      exactLikelihood R P c D = ∫ x in cube T L R, binomialWeight c D x * p x) ∧
    (θ.selection = 0 →
      (∀ a : Site T L, P.map (fun x => (x a : ℝ)) =
        neutralOneLocusLaw (2 * θ.effectiveSize) (t a.1)
          (founderAlleleCount (2 * θ.effectiveSize) counts₀ a.2)) ∧
      (∀ a b : Site T L, P.map (fun x => ((x a : ℝ), (x b : ℝ))) =
        neutralPairLaw G₀ θ t a b) ∧
      (∀ a : Site T L, pathMean P a = ∫ y, y ∂
        neutralOneLocusLaw (2 * θ.effectiveSize) (t a.1)
          (founderAlleleCount (2 * θ.effectiveSize) counts₀ a.2)) ∧
      (∀ a b : Site T L, pathCovariance P a b =
        (∫ y, y.1 * y.2 ∂neutralPairLaw G₀ θ t a b) - pathMean P a * pathMean P b)) ∧
    IsGaussian (gaussianLaw R P) ∧
    (gaussianCovariance R P).PosSemidef ∧
    (∫ x, x ∂latentLaw R P) = gaussianMean R P ∧
    (∫ x, x ∂gaussianLaw R P) = gaussianMean R P ∧
    (∀ a b : Coordinate T L R,
      covariance (fun x => x a) (fun x => x b) (latentLaw R P) = gaussianCovariance R P a b ∧
      covariance (fun x => x a) (fun x => x b) (gaussianLaw R P) = gaussianCovariance R P a b) ∧
    (iIndepFun (fun k (x : Vector T L R) => toLp 2 (fun a : Site T L => x (a, k)))
      (latentLaw R P)) ∧
    (iIndepFun (fun k (x : Vector T L R) => toLp 2 (fun a : Site T L => x (a, k)))
      (gaussianLaw R P)) ∧
    (∀ k : Fin R,
      HasLaw (fun x : Vector T L R => toLp 2 (fun a : Site T L => x (a, k)))
        (P.map (fun x => toLp 2 (fun a => (x a : ℝ)))) (latentLaw R P) ∧
      HasLaw (fun x : Vector T L R => toLp 2 (fun a : Site T L => x (a, k)))
        (multivariateGaussian (toLp 2 (pathMean P)) (pathCovariance P)) (gaussianLaw R P)) ∧
    (θ.selection ≠ 0 → ∀
      (one : ℕ → Fin L → Measure ℝ)
      (two : ℕ → ℕ → Fin L → Fin L → Measure (ℝ × ℝ)),
      ValidMomentSources t one two →
      let Q := selectedGaussianLaw R t one two
      IsGaussian Q ∧
      (∀ a : Coordinate T L R, (∫ x, x a ∂Q) = sourceMean t one a.1) ∧
      (∀ a b : Coordinate T L R, covariance (fun x => x a) (fun x => x b) Q =
        if a.2 = b.2 then sourceCovariance t one two a.1 b.1 else 0) ∧
      iIndepFun (fun k (x : Vector T L R) => toLp 2 (fun a : Site T L => x (a, k))) Q ∧
      (∀ k : Fin R,
        HasLaw (fun x : Vector T L R => toLp 2 (fun a : Site T L => x (a, k)))
          (multivariateGaussian (toLp 2 (sourceMean t one)) (sourceCovariance t one two)) Q) ∧
      GaussianLikelihoodProperties (sourceGaussianMean R t one)
        (sourceGaussianCovariance R t one two) c D ∧
      (∀ (meanError : Site T L → ℝ) (covarianceError : Site T L → Site T L → ℝ),
        (∀ a, |pathMean P a - sourceMean t one a| ≤ meanError a) →
        (∀ a b, |pathCovariance P a b - sourceCovariance t one two a b| ≤ covarianceError a b) →
        (∀ a : Coordinate T L R,
          |(∫ x, x a ∂latentLaw R P) - (∫ x, x a ∂Q)| ≤ meanError a.1) ∧
        (∀ a b : Coordinate T L R,
          |covariance (fun x => x a) (fun x => x b) (latentLaw R P) -
            covariance (fun x => x a) (fun x => x b) Q| ≤
              if a.2 = b.2 then covarianceError a.1 b.1 else 0))) ∧
    GaussianLikelihoodProperties (gaussianMean R P) (gaussianCovariance R P) c D ∧
    LikelihoodInference (fun η : Parameters L =>
      gaussianLikelihood R (wrightFisherPathLaw G₀ η t candidate) c D) (admissibleParameters G₀) ∧
    (∀ (one : Parameters L → ℕ → Fin L → Measure ℝ)
      (two : Parameters L → ℕ → ℕ → Fin L → Fin L → Measure (ℝ × ℝ)),
      (∀ η ∈ admissibleParameters G₀, ValidMomentSources t (one η) (two η)) →
      LikelihoodInference (fun η : Parameters L =>
        selectedGaussianLikelihood R t (one η) (two η) c D) (admissibleParameters G₀))

end WantedExt.Biology.PooledSequencingGaussianLikelihoodWanted
