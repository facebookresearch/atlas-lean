/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import MathlibExt.Probability.Statistics.EstimationRisk
public import MathlibExt.Probability.Statistics.Sufficiency.RaoBlackwell
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace WantedExt.Biology.RhoDatingWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.EstimationRisk
open scoped BigOperators NNReal

/-- Total root-to-tip mutation count, with each link counted once per descendant sample. -/
noncomputable def weightedMutations {k : ℕ} (w l : Fin k → ℕ) : ℝ :=
  ∑ i, (w i : ℝ) * (l i : ℝ)

/-- Average number of mutations from the root to the `n` samples. -/
noncomputable def rho {k : ℕ} (n : ℕ) (w l : Fin k → ℕ) : ℝ :=
  weightedMutations w l / (n : ℝ)

/-- Estimated variance of rho from observed link counts, `(∑ i, w i ^ 2 * l i) / n ^ 2`, with
`w i` the descendant-sample count and `l i` the mutation count of link `i`; this is a statistic,
not a variance operator on random variables. -/
noncomputable def estimatedRhoVariance {k : ℕ} (n : ℕ) (w l : Fin k → ℕ) : ℝ :=
  (∑ i, (w i : ℝ) ^ 2 * (l i : ℝ)) / (n : ℝ) ^ 2

/-- Region-specific lineage-age estimate at mutation rate `u` per year: rho divided by the rate,
`rho n w l / u`. -/
noncomputable def regionTime {k : ℕ} (n : ℕ) (u : ℝ≥0) (w l : Fin k → ℕ) : ℝ :=
  rho n w l / (u : ℝ)

/-- Combined lineage-age estimate from two regions typed in `n` and `m` samples at mutation rates
`u` and `v`: `(∑ i, w i * l i + ∑ i, z i * r i) / (n * u + m * v)`, the summed weighted mutation
counts of both regions divided by `n * u + m * v`. -/
noncomputable def pooledTime {k : ℕ} (n m : ℕ) (u v : ℝ≥0)
    (w z l r : Fin k → ℕ) : ℝ :=
  (weightedMutations w l + weightedMutations z r) /
    ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ))

/-- **Rho dating and its two-region refinement.** A finite rooted phylogeny is represented
by its nonempty laminar descendant sets `D i`. No link lies above the most recent common
ancestor (`hRoot`). Link durations are `t * d i` at lineage age `t`; every root-to-tip path
has duration `t` (`hPaths`). Zero-duration links are allowed, including unresolved branches.
The second region is typed in exactly the `m` samples in `typed`, where `0 < m < n`.

The fixed observations `X (i, false)` and `X (i, true)` count mutations in the first and
second regions. Under each age law they are mutually independent and are observations of
Poisson processes of positive rates `u` and `v` at the corresponding link durations.
These hypotheses express the Poisson mutation model conditional on the phylogeny, with
contemporaneous samples and independent mutations across links and disjoint regions.

With `nᵢ = |D i|` and `mᵢ = |D i ∩ typed|`, rho is `∑ nᵢ lᵢ / n`, its estimated variance is
`∑ nᵢ² lᵢ / n²`, and the age estimates are `rho / u` and `∑ mᵢ rᵢ / (m v)`.
Both estimates and their pooled estimate are unbiased. The pooled estimate equals the
rate-weighted convex combination and has strictly smaller variance than the first-region
estimate when `m ≤ 2` and `t > 0`. Positive age excludes the degenerate case in which both
variances vanish. When every positive-duration link has one descendant (a star phylogeny),
the pooled estimate minimizes variance among all convex combinations of the two unbiased
region-specific estimates.

Source: D. M. Behar et al., "Counting the founders: the matrilineal genetic ancestry of the
Jewish Diaspora", PLoS ONE 3 (2008), e2062, Materials and Methods, coalescence estimates
and Theorem 1, https://doi.org/10.1371/journal.pone.0002062. -/
public theorem_wanted rho_dating_two_region_refinement
    {Ω : Type*} [MeasurableSpace Ω] (n m k : ℕ)
    (D : Fin k → Finset (Fin n)) (d : Fin k → ℝ≥0) (typed : Finset (Fin n))
    (u v : ℝ≥0) (P : ℝ≥0 → ProbabilityMeasure Ω)
    (X : (Fin k × Bool) → Ω → ℕ)
    (hDesc : ∀ i, (D i).Nonempty)
    (hTree : ∀ i j, D i ⊆ D j ∨ D j ⊆ D i ∨ Disjoint (D i) (D j))
    (hRoot : ∀ i, D i ≠ Finset.univ)
    (hPaths : ∀ a : Fin n, (∑ i, if a ∈ D i then d i else 0) = 1)
    (hm : typed.card = m) (hm0 : 0 < m) (hmn : m < n) (hu : 0 < u) (hv : 0 < v)
    (hPoisson : ∀ (t : ℝ≥0) (i : Fin k) (b : Bool),
      ∃ N : ℝ≥0 → Ω → ℕ,
        IsPoissonProcess N (if b then v else u) (P t : Measure Ω) ∧
          X (i, b) =ᵐ[(P t : Measure Ω)] N (t * d i))
    (hIndep : ∀ t, iIndepFun X (P t : Measure Ω)) :
    let ni := fun i => (D i).card
    let mi := fun i => (D i ∩ typed).card
    let l := fun ω i => X (i, false) ω
    let r := fun ω i => X (i, true) ω
    let t₁ := fun ω => regionTime n u ni (l ω)
    let t₂ := fun ω => regionTime m v mi (r ω)
    let tStar := fun ω => pooledTime n m u v ni mi (l ω) (r ω)
    IsUnbiased t₁ P (fun t => (t : ℝ)) ∧
    IsUnbiased t₂ P (fun t => (t : ℝ)) ∧
    IsUnbiased tStar P (fun t => (t : ℝ)) ∧
    (∀ ω, t₂ ω = weightedMutations mi (r ω) / ((m : ℝ) * (v : ℝ)) ∧
      tStar ω = ((n : ℝ) * (u : ℝ) * t₁ ω + (m : ℝ) * (v : ℝ) * t₂ ω) /
        ((n : ℝ) * (u : ℝ) + (m : ℝ) * (v : ℝ))) ∧
    (m ≤ 2 → ∀ t : ℝ≥0, 0 < t →
      variance tStar (P t : Measure Ω) < variance t₁ (P t : Measure Ω)) ∧
    ((∀ i, 0 < d i → (D i).card = 1) →
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
        IsUnbiased (fun ω => a * t₁ ω + (1 - a) * t₂ ω) P (fun t => (t : ℝ)) ∧
        ∀ t : ℝ≥0, variance tStar (P t : Measure Ω) ≤
          variance (fun ω => a * t₁ ω + (1 - a) * t₂ ω) (P t : Measure Ω))

end WantedExt.Biology.RhoDatingWanted
