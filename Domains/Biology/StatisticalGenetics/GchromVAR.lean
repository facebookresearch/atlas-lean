/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Bias-corrected weighted accessibility deviation (g-chromVAR)

Let `X = (x_{ij})` be the `P × S` matrix of chromatin-accessibility fragment counts in peaks
`i` for samples (cell types or single cells) `j`, and `G = (g_{ik})` the `P × T` matrix in
which `g_{ik} ≥ 0` is the sum of the fine-mapping posterior probabilities of trait-`k`
variants lying in peak `i`. Fragment counts and weights are nonnegative (`hX`, `hG`).

The expected counts are `e_{ij} = (∑_{j'} x_{ij'}) / (∑_{i'} ∑_{j'} x_{i'j'}) · ∑_{i'} x_{i'j}`
(`expectedCounts`), the peak's share of all fragments times the sample's total fragments in
peaks; the total fragment count is positive (`htotal`). The raw weighted accessibility
deviation of sample `j` for trait `k` is
`y_{jk} = (∑_i x_{ij} g_{ik} - ∑_i e_{ij} g_{ik}) / ∑_i e_{ij} g_{ik}` (`rawDeviation`, with
the expected counts passed explicitly and instantiated as `expectedCounts X`); its
denominator is positive (`hdenom`).

For background sets `b = 1, …, B`, a `0/1` matrix `B^{(b)}` maps each peak to a background
peak matched in GC content and average accessibility; each row holds a single `1`, so the
matrix is its peak map `β b : Fin P → Fin P`, and `B^{(b)} M` takes row `β b i` of `M`
(`applyBackgroundMap`). Matching is approximate: every selected background peak lies within
tolerances `εGC`, `εAcc` of its target peak's GC content `gc` and mean accessibility
(`backgroundMatched`, required by `hmatch`). The background deviation `y^{(b)}_{jk}`
(`backgroundDeviation`) is the same deviation computed with `B^{(b)} X` and `B^{(b)} E` in
place of `X` and `E`; each background denominator is positive (`hdenomBg`).

The bias-corrected enrichment is `z_{jk} = (y_{jk} - mean_b y^{(b)}_{jk}) / sd_b y^{(b)}_{jk}`
(`biasCorrectedEnrichment`), with the mean over background sets as Mathlib's finite average
`Finset.expect` and the standard deviation `sd_b` as the Bessel-corrected sample standard
deviation `√(∑_b (v_b - mean_b v)^2 / (B - 1))` (`backgroundSD`), i.e. R's `sd` used by
chromVAR/g-chromVAR (which computes p-values with R's `pnorm`), the square root of ATLAS's
`sampleVarUnbiased` (`MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div`).
This needs at least two background sets (`hB : 2 ≤ B`) and a positive value (`hsd`).

The one-sided normal p-value of the z-score is the standard-normal upper tail `1 - Φ(z)`
(`oneSidedNormalPValue`, concretely
`1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z`).

`gchromVAR` packages the whole construction: its domain consists of valid sample–trait pairs,
and its value is the pair `(z_{jk}, p_{jk})` pinned by its defining equations. The real-valued
formulas are total in Lean; the domain records when they describe the intended statistic.
In Ulirsch et al. `B = 50` (`ulirschBackgroundCount`).

Sources: J. C. Ulirsch, C. A. Lareau, E. L. Bao et al., "Interrogation of human hematopoiesis
at single-cell and single-variant resolution", Nature Genetics 51 (2019),
doi:10.1038/s41588-019-0362-6 (PMC6441389). Online Methods, g-chromVAR methodology.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.GchromVARWanted

/-- The expected counts `e_{ij} = (∑_{j'} x_{ij'}) / (∑_{i'} ∑_{j'} x_{i'j'}) · ∑_{i'} x_{i'j}`,
the peak's share of all fragments times the sample's total fragments in peaks. Meaningful for
nonnegative counts with a positive total (required by `gchromVAR` as `hX` and `htotal`); a
zero total gives `0` by Lean's convention `x / 0 = 0`. -/
noncomputable def expectedCounts {P S : ℕ} (X : Fin P → Fin S → ℝ) (i : Fin P) (j : Fin S) :
    ℝ :=
  (∑ j', X i j') / (∑ i', ∑ j', X i' j') * (∑ i', X i' j)

/-- The raw weighted accessibility deviation
`y_{jk} = (∑_i x_{ij} g_{ik} - ∑_i e_{ij} g_{ik}) / ∑_i e_{ij} g_{ik}` of sample `j` for
trait `k`, with the expected counts `E` passed explicitly (instantiated as `expectedCounts X`).
Meaningful for nonnegative weights with `∑_i e_{ij} g_{ik} > 0` (required by `gchromVAR` as
`hG` and `hdenom`); a zero denominator gives `0` by Lean's convention `x / 0 = 0`. -/
noncomputable def rawDeviation {P S T : ℕ} (X : Fin P → Fin S → ℝ) (G : Fin P → Fin T → ℝ)
    (E : Fin P → Fin S → ℝ) (j : Fin S) (k : Fin T) : ℝ :=
  (∑ i, X i j * G i k - ∑ i, E i j * G i k) / ∑ i, E i j * G i k

/-- The matrix `B^{(b)} M`: row `i` is row `f i` of `M`, where `f` is the background-peak map
(a `0/1` matrix with a single `1` per row is its peak map). -/
noncomputable def applyBackgroundMap {P S : ℕ} (M : Fin P → Fin S → ℝ) (f : Fin P → Fin P) :
    Fin P → Fin S → ℝ :=
  fun i j => M (f i) j

/-- The background deviation `y^{(b)}_{jk}`: the raw deviation computed with `B^{(b)} X` and
`B^{(b)} E` in place of `X` and `E`, for the background-peak maps `β`. -/
noncomputable def backgroundDeviation {P S T B : ℕ} (X : Fin P → Fin S → ℝ)
    (G : Fin P → Fin T → ℝ) (E : Fin P → Fin S → ℝ) (β : Fin B → Fin P → Fin P)
    (b : Fin B) (j : Fin S) (k : Fin T) : ℝ :=
  rawDeviation (applyBackgroundMap X (β b)) G (applyBackgroundMap E (β b)) j k

/-- The Bessel-corrected sample standard deviation `sd_b v = √(∑_b (v_b - mean_b v)^2 / (B-1))`
over background sets, with the mean as `Finset.expect`: R's `sd` convention used by
chromVAR/g-chromVAR, i.e. the square root of ATLAS's `sampleVarUnbiased`
(`MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div`). Meaningful for
`2 ≤ B` with a positive value (required by `gchromVAR` as `hB` and `hsd`). -/
noncomputable def backgroundSD {B : ℕ} (v : Fin B → ℝ) : ℝ :=
  Real.sqrt ((∑ b, (v b - Finset.expect Finset.univ v) ^ 2) / ((B : ℝ) - 1))

/-- The bias-corrected enrichment `z_{jk} = (y_{jk} - mean_b y^{(b)}_{jk}) / sd_b y^{(b)}_{jk}`,
with the expected counts `E` passed explicitly (instantiated as `expectedCounts X`) and the
background standard deviation `sd_b` Bessel-corrected (`backgroundSD`). Meaningful when the
background standard deviation is positive (required by `gchromVAR` as `hsd`); a zero divisor
gives `0` by Lean's convention `x / 0 = 0`. -/
noncomputable def biasCorrectedEnrichment {P S T B : ℕ} (X : Fin P → Fin S → ℝ)
    (G : Fin P → Fin T → ℝ) (E : Fin P → Fin S → ℝ) (β : Fin B → Fin P → Fin P)
    (j : Fin S) (k : Fin T) : ℝ :=
  (rawDeviation X G E j k - Finset.expect Finset.univ fun b => backgroundDeviation X G E β b j k) /
    backgroundSD (fun b => backgroundDeviation X G E β b j k)

/-- The mean accessibility of peak `i`: the average fragment count across samples. -/
noncomputable def meanAccessibility {P S : ℕ} (X : Fin P → Fin S → ℝ) (i : Fin P) : ℝ :=
  (∑ j, X i j) / S

/-- Background-peak matching: the tolerances are nonnegative and every background peak
selected by `β` lies within `εGC` of its target peak's GC content `gc` and within `εAcc` of
its mean accessibility. This formalizes the page's "matched in GC content and average
accessibility" as approximate matching with explicit tolerances, not equality. -/
def backgroundMatched {P S B : ℕ} (X : Fin P → Fin S → ℝ) (β : Fin B → Fin P → Fin P)
    (gc : Fin P → ℝ) (εGC εAcc : ℝ) : Prop :=
  0 ≤ εGC ∧ 0 ≤ εAcc ∧
    ∀ b i, |gc (β b i) - gc i| ≤ εGC ∧
      |meanAccessibility X (β b i) - meanAccessibility X i| ≤ εAcc

/-- The one-sided normal p-value `1 - Φ(z)`: one minus the standard normal cdf at `z`, the
upper-tail probability `P(Z > z)` for `Z ∼ N(0, 1)` (`gaussianReal 0 1`), applied to the
g-chromVAR z-score by `gchromVAR`. -/
noncomputable def oneSidedNormalPValue (z : ℝ) : ℝ :=
  1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

/-- The background-set count `B = 50` used in Ulirsch et al.

Source: Ulirsch et al. (2019), Online Methods, g-chromVAR methodology. -/
def ulirschBackgroundCount : ℕ := 50

/-- **The g-chromVAR bias-corrected enrichment and one-sided normal p-value** for sample `j`
and trait `k`: under validity hypotheses (nonnegative counts `X` and weights `G`, positive
total counts, background peaks matched in GC content and mean accessibility within `εGC`,
`εAcc`, at least two background sets, positive original and background weighted
expected-count denominators, and positive background standard deviation), the construction
returns the pair `(z_{jk}, p_{jk})` where `z_{jk}` is the bias-corrected enrichment
(`biasCorrectedEnrichment` with `expectedCounts X`: raw deviation minus the background mean,
over the Bessel-corrected background standard deviation) and `p_{jk} = 1 - Φ(z_{jk})` is its
one-sided standard-normal p-value (`oneSidedNormalPValue`). In Ulirsch et al. the background
count is `B = 50` (`ulirschBackgroundCount`).

Source: the g-chromVAR page, after Ulirsch et al. (2019), Online Methods. -/
noncomputable def gchromVAR {P S T B : ℕ} (X : Fin P → Fin S → ℝ) (G : Fin P → Fin T → ℝ)
    (β : Fin B → Fin P → Fin P) (gc : Fin P → ℝ) (εGC εAcc : ℝ)
    (hX : ∀ i j, 0 ≤ X i j) (hG : ∀ i k, 0 ≤ G i k)
    (htotal : 0 < ∑ i', ∑ j', X i' j')
    (hB : 2 ≤ B)
    (hmatch : backgroundMatched X β gc εGC εAcc)
    (j : Fin S) (k : Fin T)
    (hdenom : 0 < ∑ i, expectedCounts X i j * G i k)
    (hdenomBg : ∀ b, 0 < ∑ i, applyBackgroundMap (expectedCounts X) (β b) i j * G i k)
    (hsd : 0 < backgroundSD (fun b => backgroundDeviation X G (expectedCounts X) β b j k)) :
    { zp : ℝ × ℝ //
      zp.1 = biasCorrectedEnrichment X G (expectedCounts X) β j k ∧
      zp.2 = oneSidedNormalPValue zp.1 } :=
  let admissible (q : Fin S × Fin T) : Prop :=
    (∀ i j', 0 ≤ X i j') ∧ (∀ i k', 0 ≤ G i k') ∧ (0 < ∑ i, ∑ j', X i j') ∧
      2 ≤ B ∧ backgroundMatched X β gc εGC εAcc ∧
      (0 < ∑ i, expectedCounts X i q.1 * G i q.2) ∧
      (∀ b, 0 < ∑ i, applyBackgroundMap (expectedCounts X) (β b) i q.1 * G i q.2) ∧
      0 < backgroundSD (fun b => backgroundDeviation X G (expectedCounts X) β b q.1 q.2)
  let score (q : {q : Fin S × Fin T // admissible q}) :=
    biasCorrectedEnrichment X G (expectedCounts X) β q.val.1 q.val.2
  let z := score ⟨(j, k), hX, hG, htotal, hB, hmatch, hdenom, hdenomBg, hsd⟩
  ⟨(z, oneSidedNormalPValue z), rfl, rfl⟩

end WantedExt.Biology.StatisticalGenetics.GchromVARWanted
