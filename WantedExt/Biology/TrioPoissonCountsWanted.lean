/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GeneConstraint
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Poisson counts of rare variants in trios

An explicit genetic sampling law and its joint rare-event limit.
-/

@[expose] public section

namespace WantedExt.Biology.TrioPoissonCountsWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators Topology
open MathlibExt.Biology.StatisticalGenetics.GeneConstraint (poissonLik)

/-- Normalize finite nonnegative weights into a discrete measure. A probability
interpretation requires a positive sum; zero total weight gives the zero measure. -/
noncomputable def weightedLaw {α : Type*} [Fintype α] [MeasurableSpace α]
    (w : α → ℝ) : Measure α :=
  ∑ a, ENNReal.ofReal (w a / ∑ b, w b) • Measure.dirac a

/-- Hardy–Weinberg weights by carrier status: `genotypeWeight q false = (1 - q) ^ 2` for a
non-carrier and `genotypeWeight q true = 2 * q * (1 - q)` for a heterozygous carrier, both in
`ℝ`. Homozygous carriers are omitted. -/
noncomputable def genotypeWeight (q : ℝ≥0) (carrier : Bool) : ℝ :=
  if carrier then 2 * (q : ℝ) * (1 - q) else (1 - (q : ℝ)) ^ 2

/-- Penetrance by carrier status: the baseline penetrance `f₀` for a non-carrier and the
dominant carrier penetrance `γ * f₀` for a heterozygous carrier. -/
noncomputable def penetrance (γ f₀ : ℝ≥0) (carrier : Bool) : ℝ :=
  if carrier then (γ : ℝ) * f₀ else f₀

/-- A non-carrier transmits no allele; a heterozygote transmits with probability `1/2`. -/
noncomputable def transmissionWeight (carrier transmitted : Bool) : ℝ :=
  if carrier then 1 / 2 else if transmitted then 0 else 1

/-- Trio coordinates: paternal and maternal carrier status, paternal and maternal
transmission, and a mutation on the child's non-inherited background. -/
abbrev TrioState := Fin 5 → Bool

/-- The child carries the allele after inheritance or mutation. -/
def childCarrier (s : TrioState) : Bool := s 2 || s 3 || s 4

/-- Joint genotype, transmission, mutation and phenotype weight. The mutation
probability is `2μ`, the source's approximation neglecting multiple mutations.
Parental phenotypes are independently unaffected, and the child is affected,
conditional on these genotypes. Normalization conditions on those phenotypes. -/
noncomputable def trioWeight (μ q γ f₀ : ℝ≥0) (s : TrioState) : ℝ :=
  genotypeWeight q (s 0) * genotypeWeight q (s 1) *
    transmissionWeight (s 0) (s 2) * transmissionWeight (s 1) (s 3) *
    (if s 4 then 2 * (μ : ℝ) else 1 - 2 * (μ : ℝ)) *
    (1 - penetrance γ f₀ (s 0)) * (1 - penetrance γ f₀ (s 1)) *
    penetrance γ f₀ (childCarrier s)

/-- Genetic law conditional on two unaffected parents and an affected child. -/
noncomputable def trioLaw (μ q γ f₀ : ℝ≥0) : Measure TrioState :=
  weightedLaw (trioWeight μ q γ f₀)

/-- De novo, transmitted and non-transmitted allele counts in one trio.
Two carrier parents may contribute two inherited observations. -/
def trioCounts (s : TrioState) : Fin 3 → ℕ :=
  ![((!s 0) && (!s 1) && childCarrier s).toNat,
    (s 0 && s 2).toNat + (s 1 && s 3).toNat,
    (s 0 && (!s 2)).toNat + (s 1 && (!s 3)).toNat]

/-- Population genotype law conditioned on disease status: `true` is a case and
`false` an unaffected control. Sampling excludes the negligible homozygotes. -/
noncomputable def caseControlLaw (q γ f₀ : ℝ≥0) (affected : Bool) : Measure Bool :=
  weightedLaw fun carrier => genotypeWeight q carrier *
    (if affected then penetrance γ f₀ carrier else 1 - penetrance γ f₀ carrier)

/-- Exact expectations for one trio and one case and control, ordered as de novo,
transmitted, non-transmitted, case carrier and control carrier. -/
noncomputable def oneSampleMeans (μ q γ f₀ : ℝ≥0) : Fin 5 → ℝ :=
  ![∫ s, (trioCounts s 0 : ℝ) ∂trioLaw μ q γ f₀,
    ∫ s, (trioCounts s 1 : ℝ) ∂trioLaw μ q γ f₀,
    ∫ s, (trioCounts s 2 : ℝ) ∂trioLaw μ q γ f₀,
    ∫ c, (c.toNat : ℝ) ∂caseControlLaw q γ f₀ true,
    ∫ c, (c.toNat : ℝ) ∂caseControlLaw q γ f₀ false]

/-- Counts from independently sampled trios, cases and controls. -/
def sampleCounts (N N₁ N₀ : ℕ)
    (s : (Fin N → TrioState) × (Fin N₁ → Bool) × (Fin N₀ → Bool)) : Fin 5 → ℕ :=
  ![∑ j, trioCounts (s.1 j) 0, ∑ j, trioCounts (s.1 j) 1,
    ∑ j, trioCounts (s.1 j) 2, ∑ j, (s.2.1 j).toNat, ∑ j, (s.2.2 j).toNat]

/-- Exact finite-sample count law, without a Poisson or independence assumption
on the three coordinates of a trio. Independence concerns different samples. -/
noncomputable def countLaw (N N₁ N₀ : ℕ) (μ q γ f₀ : ℝ≥0) :
    Measure (Fin 5 → ℕ) :=
  Measure.map (sampleCounts N N₁ N₀)
    ((Measure.pi fun _ : Fin N => trioLaw μ q γ f₀).prod
      ((Measure.pi fun _ : Fin N₁ => caseControlLaw q γ f₀ true).prod
        (Measure.pi fun _ : Fin N₀ => caseControlLaw q γ f₀ false)))

/-- Rare-event triangular array: multiply every sample size by `n+1` and divide
allele frequency, mutation rate and baseline penetrance by the same factor. -/
noncomputable def rareCountLaw (N N₁ N₀ : ℕ) (μ q γ f₀ : ℝ≥0) (n : ℕ) :
    Measure (Fin 5 → ℕ) :=
  countLaw ((n + 1) * N) ((n + 1) * N₁) ((n + 1) * N₀)
    (μ / (n + 1)) (q / (n + 1)) γ (f₀ / (n + 1))

/-- First-order count means for `N` trios, `N₁` cases and `N₀` controls, in the order de novo,
transmitted, non-transmitted, case carrier and control carrier: `2Nμγ`, `2Nqγ`, `2Nq`,
`2N₁qγ` and `2N₀q`. -/
def variantRates (N N₁ N₀ : ℕ) (μ q γ : ℝ≥0) : Fin 5 → ℝ≥0 :=
  ![2 * N * μ * γ, 2 * N * q * γ, 2 * N * q,
    2 * N₁ * q * γ, 2 * N₀ * q]

/-- Retain de novo events, combine case and transmitted alleles, and combine
control and non-transmitted alleles. -/
def pooledCounts (x : Fin 5 → ℕ) : Fin 3 → ℕ :=
  ![x 0, x 3 + x 1, x 4 + x 2]

/-- Inclusive de novo recurrence tail under neutrality in the limiting model:
`P(X ≥ k)` for `X` Poisson with mean `2Nμ`. -/
noncomputable def recurrencePValue (N : ℕ) (μ : ℝ≥0) (k : ℕ) : ℝ :=
  (poissonMeasure (2 * N * μ)).real (Set.Ici k)

/-- **Poisson approximation for rare dominant variants in trios and case–control data.**
The source genetic model uses Hardy–Weinberg parental weights `(1-q)^2` and
`2q(1-q)`, Mendelian transmission, mutation probability `2μ`, and penetrances
`f₀` and `γf₀`, conditional on two unaffected parents and an affected child.
Homozygotes and multiple mutations are neglected. Population cases and unaffected
controls use the same genotype weights and penetrances. All sampled individuals
and trios are independent; genotypes determine conditionally independent phenotypes.
The bounds `q < 1`, `μ ≤ 1/2`, `0 < f₀ < 1`, `γf₀ < 1`, and `γ > 0`
ensure valid probabilities and nonzero conditioning masses, including when `μ` or `q` is zero.

Approximation means the following simultaneous rare-event limit. Divide `μ`, `q`
and `f₀` by `n+1`, and multiply sample sizes by `n+1`. The five per-observation
expectations, multiplied by `n+1`, tend to `2μγ`, `2qγ`, `2q`, `2qγ`, `2q`.
The count law converges uniformly on all events to independent Poisson variables
with means `2Nμγ`, `2Nqγ`, `2Nq`, `2N₁qγ`, `2N₀q`; the finite count means converge
too. Thus approximate independence is derived, rather than imposed on finite trios.
The source gives first-order rates and a Poisson approximation; it does not prove
the uniform convergence formulation used here to make that approximation precise.

When `N₁=N` or `N₀=N`, the corresponding limiting case or control law equals
the transmitted or non-transmitted law. Pooling gives independent Poisson counts
with means `2Nμγ`, `2(N₁+N)qγ`, `2(N₀+N)q`, and both likelihoods factor through
`poissonLik`. Separate and pooled observations have different likelihoods.
Mutation rate `μ` is a fixed, known input from gene length and sequence context.

Association testing compares `γ=1` with `γ≠1`. Under `γ=1`, the limiting rates
are neutral. The de novo recurrence p-value is the inclusive Poisson upper tail
at mean `2Nμ`, also the limit of the finite-sample tail, and equals one at zero hits.
It is a per-gene p-value rather than a genome-wide hit-count threshold.

Source: X. He, S. J. Sanders, L. Liu et al., "Integrated model of de novo and inherited
genetic variants yields greater power to identify risk genes", PLoS Genetics 9 (2013),
e1003671, Results, "A probabilistic model for family and case-control data", Eq. (1),
Fig. 2 and Text S1, https://doi.org/10.1371/journal.pgen.1003671. -/
theorem_wanted trio_poisson_counts (N N₁ N₀ : ℕ) (μ q γ f₀ : ℝ≥0)
    (hq : q < 1) (hμ : μ ≤ 1 / 2) (hγ : 0 < γ) (hf₀ : 0 < f₀)
    (hf₀1 : f₀ < 1) (hγf₀ : γ * f₀ < 1) :
    IsProbabilityMeasure (trioLaw μ q γ f₀) ∧
    IsProbabilityMeasure (caseControlLaw q γ f₀ true) ∧
    IsProbabilityMeasure (caseControlLaw q γ f₀ false) ∧
    (∀ i : Fin 5, Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
      oneSampleMeans (μ / (n + 1)) (q / (n + 1)) γ (f₀ / (n + 1)) i)
      atTop (𝓝 (variantRates 1 1 1 μ q γ i : ℝ))) ∧
    (∀ n : ℕ, IsProbabilityMeasure (rareCountLaw N N₁ N₀ μ q γ f₀ n) ∧
      ∀ i : Fin 5, Integrable (fun x => (x i : ℝ))
        (rareCountLaw N N₁ N₀ μ q γ f₀ n)) ∧
    (∀ i : Fin 5, Tendsto (fun n : ℕ =>
      ∫ x, (x i : ℝ) ∂rareCountLaw N N₁ N₀ μ q γ f₀ n)
      atTop (𝓝 (variantRates N N₁ N₀ μ q γ i : ℝ))) ∧
    ∃ L : Measure (Fin 5 → ℕ),
      IsProbabilityMeasure L ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ A : Set (Fin 5 → ℕ),
        |(rareCountLaw N N₁ N₀ μ q γ f₀ n).real A - L.real A| < ε) ∧
      L = (Measure.pi fun i => poissonMeasure (variantRates N N₁ N₀ μ q γ i)) ∧
      iIndepFun (fun i x => x i) L ∧
      (∀ i : Fin 5,
        HasLaw (fun x => x i) (poissonMeasure (variantRates N N₁ N₀ μ q γ i)) L ∧
        Integrable (fun x => (x i : ℝ)) L ∧
        (∫ x, (x i : ℝ) ∂L) = (variantRates N N₁ N₀ μ q γ i : ℝ)) ∧
      (N₁ = N → Measure.map (fun x => x 1) L = Measure.map (fun x => x 3) L) ∧
      (N₀ = N → Measure.map (fun x => x 2) L = Measure.map (fun x => x 4) L) ∧
      HasLaw pooledCounts (Measure.pi fun i : Fin 3 => poissonMeasure
        (![2 * N * μ * γ, 2 * (N₁ + N) * q * γ, 2 * (N₀ + N) * q] i)) L ∧
      iIndepFun (fun i x => pooledCounts x i) L ∧
      (∀ i : Fin 3, Integrable (fun x => (pooledCounts x i : ℝ)) L ∧
        (∫ x, (pooledCounts x i : ℝ) ∂L) =
          (![2 * N * μ * γ, 2 * (N₁ + N) * q * γ, 2 * (N₀ + N) * q] i : ℝ≥0)) ∧
      (∀ x : Fin 5 → ℕ, L.real {x} =
        ∏ i, poissonLik (variantRates N N₁ N₀ μ q γ i : ℝ) (x i)) ∧
      (∀ n_dn n_ca n_cn : ℕ,
        L.real {x | x 0 = n_dn ∧ x 3 + x 1 = n_ca ∧ x 4 + x 2 = n_cn} =
          poissonLik (2 * (N : ℝ) * (μ : ℝ) * (γ : ℝ)) n_dn *
            poissonLik (2 * ((N₁ + N : ℕ) : ℝ) * (q : ℝ) * (γ : ℝ)) n_ca *
            poissonLik (2 * ((N₀ + N : ℕ) : ℝ) * (q : ℝ)) n_cn) ∧
      (γ = 1 →
        (∀ i : Fin 5, Measure.map (fun x => x i) L = poissonMeasure
          (![2 * N * μ, 2 * N * q, 2 * N * q, 2 * N₁ * q, 2 * N₀ * q] i)) ∧
        recurrencePValue N μ 0 = 1 ∧
        ∀ k : ℕ,
          L.real {x | k ≤ x 0} = recurrencePValue N μ k ∧
          Tendsto (fun n : ℕ =>
            (rareCountLaw N N₁ N₀ μ q γ f₀ n).real {x | k ≤ x 0})
            atTop (𝓝 (recurrencePValue N μ k)) ∧
          recurrencePValue N μ k =
            1 - ∑ j ∈ Finset.range k, poissonLik (2 * (N : ℝ) * (μ : ℝ)) j)

end WantedExt.Biology.TrioPoissonCountsWanted
