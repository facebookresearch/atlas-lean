/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

namespace WantedExt.Biology.GrailWeightedConnectionWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- The smallest one-based similarity rank in a nonempty seed region. -/
def bestRank {N : ℕ} (ranking : Fin N ≃ Fin N) (seed : Finset (Fin N))
    (hne : seed.Nonempty) : ℕ :=
  seed.inf' hne (fun a => (ranking a).val + 1)

/-- The seed-region correction `1 - (1 - R / N) ^ n_s` of the region's best rank `R`, where `N` is
the number of genes and `n_s` the number of genes in the seed region. -/
noncomputable def seedPValue {N : ℕ} (ranking : Fin N ≃ Fin N)
    (seed : Finset (Fin N)) (hne : seed.Nonempty) : ℝ :=
  1 - (1 - (bestRank ranking seed hne : ℝ) / N) ^ seed.card

/-- Only seed regions sharing no gene with the query are tested. -/
noncomputable def eligibleSeeds {N m : ℕ} (query : Finset (Fin N))
    (seeds : Fin m → Finset (Fin N)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun s => Disjoint (seeds s) query)

/-- The seed regions connected to a candidate gene: the eligible seed regions (those sharing no gene
with the query) whose seed p-value is strictly below the threshold `pf`. -/
noncomputable def connectedSeeds {N m : ℕ} (query : Finset (Fin N))
    (seeds : Fin m → Finset (Fin N)) (hne : ∀ s, (seeds s).Nonempty)
    (ranking : Fin N ≃ Fin N) (pf : ℝ) : Finset (Fin m) := by
  classical
  exact (eligibleSeeds query seeds).filter
    (fun s => seedPValue ranking (seeds s) (hne s) < pf)

/-- The weight `-log (p / pf)` of a connected region with seed p-value `p` and threshold `pf`; the
same formula is used for all real `p` and `pf`, with Lean's conventions `x / 0 = 0`, `log 0 = 0` and
`log x = log |x|` for `x < 0`. -/
noncomputable def connectionWeight (p pf : ℝ) : ℝ :=
  -Real.log (p / pf)

/-- The candidate gene's weighted count `c_g`: the sum, over its connected seed regions, of the
connection weights `-log (p_{g,s} / pf)` of their seed p-values. -/
noncomputable def weightedCount {N m : ℕ} (query : Finset (Fin N))
    (seeds : Fin m → Finset (Fin N)) (hne : ∀ s, (seeds s).Nonempty)
    (ranking : Fin N ≃ Fin N) (pf : ℝ) : ℝ :=
  ∑ s ∈ connectedSeeds query seeds hne ranking pf,
    connectionWeight (seedPValue ranking (seeds s) (hne s)) pf

/-- The law of `n + 1` independent normalized ranks, each uniform on `[0, 1]`: the product of
`n + 1` copies of the uniform (Lebesgue) measure on the unit interval, used in the unrelatedness
approximation. -/
noncomputable def uniformRankLaw (n : ℕ) : Measure (Fin (n + 1) → unitInterval) :=
  Measure.pi (fun _ => (volume : Measure unitInterval))

/-- The minimum-rank correction `1 - (1 - min_i u_i) ^ (n + 1)` of a continuous rank sample `u` of
`n + 1` values in `[0, 1]`. -/
noncomputable def correctedUniformMinimum (n : ℕ)
    (u : Fin (n + 1) → unitInterval) : ℝ :=
  1 - (1 - Finset.univ.inf' (by simp) (fun i => (u i : ℝ))) ^ (n + 1)

/-- A hit count together with independent normalized p-values of connected regions. -/
abbrev NullOutcome := ℕ × (ℕ → unitInterval)

/-- The Poissonized null of mean `μ`: a Poisson hit count of mean `μ`, independent of a sequence of
independent marks, each uniform on `[0, 1]` (the product of the Poisson law of mean `μ` with the
infinite product of uniform measures on the unit interval). -/
noncomputable def poissonUniformNull (μ : ℝ≥0) : Measure NullOutcome :=
  (poissonMeasure μ).prod (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))

/-- The null weight of the `i`-th connected region: the connection weight `-log (p / pf)` of its
p-value `p = pf * u_i`, where `u_i` is its uniform mark. -/
noncomputable def nullWeight (pf : ℝ) (i : ℕ) (ω : NullOutcome) : ℝ :=
  connectionWeight (pf * (ω.2 i : ℝ)) pf

/-- Sum the weights of the sampled number of hits; no hits contribute zero. -/
noncomputable def nullWeightedCount (pf : ℝ) (ω : NullOutcome) : ℝ :=
  ∑ i ∈ Finset.range ω.1, nullWeight pf i ω

/-- A gene's p-value at score `c`: the probability, under the Poissonized null of mean `μ` with
threshold `pf`, that the null weighted count is at least `c`. -/
noncomputable def genePValue (μ : ℝ≥0) (pf c : ℝ) : ℝ :=
  (poissonUniformNull μ).real {ω | c ≤ nullWeightedCount pf ω}

/-- The query-region p-value `1 - (1 - min_{g ∈ q} p_g) ^ n_q` of a nonempty query `q` with `n_q`
genes and gene p-values `p_g`. -/
noncomputable def regionPValue {N : ℕ} (query : Finset (Fin N))
    (hne : query.Nonempty) (pg : Fin N → ℝ) : ℝ :=
  1 - (1 - query.inf' hne pg) ^ query.card

/-- **GRAIL weighted connection scoring and its Poisson–gamma null.**
The genome has `N` genes, with each candidate's similarity ordering encoded by a
permutation and ranks numbered from `1` to `N`. In GRAIL these orderings come from
correlations of averaged inverse-document-frequency-weighted abstract word vectors.
Seed and query regions are nonempty finite sets of genome genes. Seeds sharing a
gene with the query are excluded from observed scoring; `N_SEED = m` is the number
of all given seed regions, including those excluded for this query.
For every eligible seed, use its minimum rank and the correction
`1 - (1 - R / N)^n_s`. A seed is connected exactly when this is below `pf`,
and contributes the nonnegative weight `-log (p / pf)`. GRAIL uses `pf = 0.1`.

The source calls unrelated seed p-values approximately uniform and the hit count
approximately Poisson. The probability clauses state exact identities in its
continuous-rank and Poissonized approximating models, rather than an exact law for
finite genomic ranks or a quantitative approximation bound not supplied by the source.
The continuous minimum correction is uniform. Given a positive-probability event of
`k > 0` hits in the Poissonized model of mean `μ = m * pf`, the logarithmic
weights are independent standard exponentials and their sum has shape-`k`, rate-`1`
gamma law. Its integer-shape upper tail yields the displayed Poisson–gamma series
for positive scores. Zero hits have an empty sum; the gene tail is also defined at zero.
The query correction is `1 - (1 - min_g p_g)^n_q`, and a minimizing gene is its candidate.
Nonempty regions and positive conditioning probability supply the background conditions
needed for minima and conditional laws. Independence belongs to the approximating model.

Source: S. Raychaudhuri, R. M. Plenge, E. J. Rossin, A. C. Y. Ng, International
Schizophrenia Consortium, S. M. Purcell, et al., "Identifying relationships among
genomic disease regions: predicting genes at pathogenic SNP associations and rare
deletions", PLoS Genetics 5 (2009), e1000534,
https://doi.org/10.1371/journal.pgen.1000534, Methods "Scoring regions for functional
relatedness" (Steps 1–4) and "Assessing gene relatedness with text-based similarity". -/
theorem_wanted grail_weighted_connection_null (N m : ℕ)
    (query : Finset (Fin N)) (hq : query.Nonempty)
    (seeds : Fin m → Finset (Fin N)) (hs : ∀ s, (seeds s).Nonempty)
    (ranking : Fin N → (Fin N ≃ Fin N)) (pf : ℝ≥0)
    (hpf : 0 < pf) (hpf_one : pf < 1) :
    let μ : ℝ≥0 := (m : ℝ≥0) * pf
    let P := poissonUniformNull μ
    let cg := fun g => weightedCount query seeds hs (ranking g) pf
    let pg := fun g => genePValue μ pf (cg g)
    (∀ g ∈ query, ∀ s ∈ eligibleSeeds query seeds,
      (∃ a ∈ seeds s,
        bestRank (ranking g) (seeds s) (hs s) = (ranking g a).val + 1 ∧
        ∀ b ∈ seeds s, bestRank (ranking g) (seeds s) (hs s) ≤ (ranking g b).val + 1) ∧
      seedPValue (ranking g) (seeds s) (hs s) =
        1 - (1 - (bestRank (ranking g) (seeds s) (hs s) : ℝ) / N) ^ (seeds s).card ∧
      0 < seedPValue (ranking g) (seeds s) (hs s) ∧
      seedPValue (ranking g) (seeds s) (hs s) ≤ 1) ∧
    (∀ g ∈ query, ∀ s : Fin m,
      s ∈ connectedSeeds query seeds hs (ranking g) pf ↔
        Disjoint (seeds s) query ∧ seedPValue (ranking g) (seeds s) (hs s) < pf) ∧
    (∀ g ∈ query,
      (∀ s ∈ connectedSeeds query seeds hs (ranking g) pf,
        0 ≤ connectionWeight (seedPValue (ranking g) (seeds s) (hs s)) pf) ∧
      0 ≤ cg g ∧
      cg g = ∑ s ∈ connectedSeeds query seeds hs (ranking g) pf,
        -Real.log (seedPValue (ranking g) (seeds s) (hs s) / pf)) ∧
    (∀ n : ℕ, HasLaw (correctedUniformMinimum n)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (uniformRankLaw n)) ∧
    HasLaw Prod.fst (poissonMeasure μ) P ∧
    (∀ k : ℕ, P.real {ω | ω.1 = k} = Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ k / k.factorial) ∧
    (∀ k : ℕ, 0 < k → 0 < P {ω | ω.1 = k} →
      let Pk := cond P {ω | ω.1 = k}
      iIndepFun (fun i : Fin k => nullWeight pf i.val) Pk ∧
      (∀ i : Fin k, HasLaw (nullWeight pf i.val) (expMeasure 1) Pk) ∧
      HasLaw (nullWeightedCount pf) (gammaMeasure (k : ℝ) 1) Pk) ∧
    (∀ k : ℕ, 0 < k → ∀ c : ℝ, 0 < c →
      (gammaMeasure (k : ℝ) 1).real (Set.Ici c) =
        Real.exp (-c) * ∑ j ∈ Finset.range k, c ^ j / j.factorial) ∧
    (∀ c : ℝ, 0 < c → genePValue μ pf c =
      ∑' k : ℕ, Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (k + 1) / (k + 1).factorial *
        Real.exp (-c) * ∑ j ∈ Finset.range (k + 1), c ^ j / j.factorial) ∧
    (∀ g ∈ query, 0 < cg g → pg g =
      ∑' k : ℕ, Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (k + 1) / (k + 1).factorial *
        Real.exp (-(cg g)) * ∑ j ∈ Finset.range (k + 1), (cg g) ^ j / j.factorial) ∧
    (∃ candidate ∈ query,
      (∀ g ∈ query, pg candidate ≤ pg g) ∧
      pg candidate = query.inf' hq pg ∧
      regionPValue query hq pg = 1 - (1 - pg candidate) ^ query.card)

end WantedExt.Biology.GrailWeightedConnectionWanted
