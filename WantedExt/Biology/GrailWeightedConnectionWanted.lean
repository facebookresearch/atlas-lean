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

/-- The seed-region correction of its best gene rank. -/
noncomputable def seedPValue {N : ℕ} (ranking : Fin N ≃ Fin N)
    (seed : Finset (Fin N)) (hne : seed.Nonempty) : ℝ :=
  1 - (1 - (bestRank ranking seed hne : ℝ) / N) ^ seed.card

/-- Only seed regions sharing no gene with the query are tested. -/
noncomputable def eligibleSeeds {N m : ℕ} (query : Finset (Fin N))
    (seeds : Fin m → Finset (Fin N)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun s => Disjoint (seeds s) query)

/-- Connection uses the strict GRAIL threshold. -/
noncomputable def connectedSeeds {N m : ℕ} (query : Finset (Fin N))
    (seeds : Fin m → Finset (Fin N)) (hne : ∀ s, (seeds s).Nonempty)
    (ranking : Fin N ≃ Fin N) (pf : ℝ) : Finset (Fin m) := by
  classical
  exact (eligibleSeeds query seeds).filter
    (fun s => seedPValue ranking (seeds s) (hne s) < pf)

/-- The weight of a connected region, totalized for other real inputs. -/
noncomputable def connectionWeight (p pf : ℝ) : ℝ :=
  -Real.log (p / pf)

/-- The candidate gene's weighted count of connected seed regions. -/
noncomputable def weightedCount {N m : ℕ} (query : Finset (Fin N))
    (seeds : Fin m → Finset (Fin N)) (hne : ∀ s, (seeds s).Nonempty)
    (ranking : Fin N ≃ Fin N) (pf : ℝ) : ℝ :=
  ∑ s ∈ connectedSeeds query seeds hne ranking pf,
    connectionWeight (seedPValue ranking (seeds s) (hne s)) pf

/-- Continuous independent normalized ranks used in the unrelatedness approximation. -/
noncomputable def uniformRankLaw (n : ℕ) : Measure (Fin (n + 1) → unitInterval) :=
  Measure.pi (fun _ => (volume : Measure unitInterval))

/-- The same minimum-rank correction for a nonempty continuous rank sample. -/
noncomputable def correctedUniformMinimum (n : ℕ)
    (u : Fin (n + 1) → unitInterval) : ℝ :=
  1 - (1 - Finset.univ.inf' (by simp) (fun i => (u i : ℝ))) ^ (n + 1)

/-- A hit count together with independent normalized p-values of connected regions. -/
abbrev NullOutcome := ℕ × (ℕ → unitInterval)

/-- The Poissonized null: hit count of mean `μ`, independent of uniform marks. -/
noncomputable def poissonUniformNull (μ : ℝ≥0) : Measure NullOutcome :=
  (poissonMeasure μ).prod (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))

/-- A connected region's p-value is `pf` times its independent uniform mark. -/
noncomputable def nullWeight (pf : ℝ) (i : ℕ) (ω : NullOutcome) : ℝ :=
  connectionWeight (pf * (ω.2 i : ℝ)) pf

/-- Sum the weights of the sampled number of hits; no hits contribute zero. -/
noncomputable def nullWeightedCount (pf : ℝ) (ω : NullOutcome) : ℝ :=
  ∑ i ∈ Finset.range ω.1, nullWeight pf i ω

/-- A gene's p-value is the actual upper-tail probability in the approximating null. -/
noncomputable def genePValue (μ : ℝ≥0) (pf c : ℝ) : ℝ :=
  (poissonUniformNull μ).real {ω | c ≤ nullWeightedCount pf ω}

/-- Correct the best gene's p-value for the number of genes in a nonempty query. -/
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
