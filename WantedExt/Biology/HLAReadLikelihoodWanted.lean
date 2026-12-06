/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.ReadMixtureContamination
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max

/-! # Read-likelihood posterior and two-pass HLA allele typing -/

@[expose] public section

open scoped BigOperators NNReal
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination

namespace WantedExt.Biology.HLAReadLikelihoodWanted

/-- Full genomic allele sequences and paired reads for one HLA gene. `t : Fin 2` selects
the first or second read; an alignment supplies the genomic position of each observed base.
`runInsertSizes` contains insert sizes from the whole sequencing run. -/
structure ReadData (A N : ℕ) where
  genomeLength : Fin A → ℕ
  allele : (m : Fin A) → Fin (genomeLength m) → Fin 4
  length : Fin N → Fin 2 → ℕ
  observed : (k : Fin N) → (t : Fin 2) → Fin (length k t) → Fin 4
  quality : (k : Fin N) → (t : Fin 2) → Fin (length k t) → ℝ≥0
  aligns : Fin A → Fin N → Bool
  position : (m : Fin A) → (k : Fin N) → (t : Fin 2) → aligns m k = true →
    Fin (length k t) → Fin (genomeLength m)
  insertSize : Fin N → ℕ
  runInsertSizes : List ℕ

/-- The four-category base-call law, marginalizing the existing sequencing-error indicator. -/
noncomputable def baseProb (q : ℝ≥0) (a b : Fin 4) : ℝ :=
  ∑ e : Bool, errorProb q e * alleleCallProb a e b

/-- Base-call probability at an aligned genomic position. -/
noncomputable def alignedBaseProb {A N : ℕ} (x : ReadData A N) (m : Fin A) (k : Fin N)
    (t : Fin 2) (h : x.aligns m k = true) (i : Fin (x.length k t)) : ℝ :=
  baseProb (x.quality k t i) (x.allele m (x.position m k t h i)) (x.observed k t i)

/-- Empirical insert-size frequency in the whole run. -/
noncomputable def insertFrequency {A N : ℕ} (x : ReadData A N) (k : Fin N) : ℝ :=
  (x.runInsertSizes.count (x.insertSize k) : ℝ) / x.runInsertSizes.length

/-- Prescribed unaligned-pair fallback: mismatches of quality 93 at every base of both reads. -/
noncomputable def fallbackProbability {A N : ℕ} (x : ReadData A N) (k : Fin N) : ℝ :=
  (phredErrorProb 93 / 3) ^ (x.length k 0 + x.length k 1)

/-- Independent base positions in both reads and an independent insert size give the aligned
likelihood; an unaligned pair receives the prescribed fallback. -/
noncomputable def pairLikelihood {A N : ℕ} (x : ReadData A N) (m : Fin A) (k : Fin N) : ℝ :=
  if h : x.aligns m k = true then
    (∏ t : Fin 2, ∏ i, alignedBaseProb x m k t h i) * insertFrequency x k
  else fallbackProbability x k

/-- Conditional independence of read pairs gives their product likelihood. -/
noncomputable def readLikelihood {A N : ℕ} (x : ReadData A N) (m : Fin A) : ℝ :=
  ∏ k, pairLikelihood x m k

/-- Finite Bayes evidence for ancestry-specific prior frequencies `f`. -/
noncomputable def evidence {A N : ℕ} (x : ReadData A N) (f : Fin A → ℝ) : ℝ :=
  ∑ m, f m * readLikelihood x m

/-- Posterior of an allele in the finite independent-read model. -/
noncomputable def posterior {A N : ℕ} (x : ReadData A N) (f : Fin A → ℝ) (m : Fin A) : ℝ :=
  f m * readLikelihood x m / evidence x f

/-- The set of read pairs aligned to a candidate allele; its cardinality is `N_m`. -/
def alignedReads {A N : ℕ} (x : ReadData A N) (m : Fin A) : Finset (Fin N) :=
  Finset.univ.filter fun k => x.aligns m k = true

/-- Sum of the base-quality log probabilities across both reads of an aligned pair. -/
noncomputable def baseLog {A N : ℕ} (x : ReadData A N) (m : Fin A) (k : Fin N) : ℝ :=
  if h : x.aligns m k = true then
    ∑ t : Fin 2, ∑ i, Real.log (alignedBaseProb x m k t h i)
  else 0

/-- Sum of the base and insert-size log probabilities for an aligned pair. -/
noncomputable def alignedLogLikelihood {A N : ℕ} (x : ReadData A N) (m : Fin A)
    (k : Fin N) : ℝ :=
  if x.aligns m k = true then
    baseLog x m k + Real.log (insertFrequency x k)
  else 0

/-- First-pass score: aligned-pair log likelihoods, unaligned-pair fallbacks, and the log prior. -/
noncomputable def logScore {A N : ℕ} (x : ReadData A N) (f : Fin A → ℝ) (m : Fin A) : ℝ :=
  (∑ k ∈ alignedReads x m, alignedLogLikelihood x m k) +
    (∑ k ∈ Finset.univ \ alignedReads x m, Real.log (fallbackProbability x k)) + Real.log (f m)

/-- Shared aligned pairs are down-weighted by their candidate-versus-winner likelihood ratio;
all other pairs retain weight one. -/
noncomputable def secondWeight {A N : ℕ} (x : ReadData A N) (w m : Fin A) (k : Fin N) : ℝ :=
  if x.aligns m k && x.aligns w k then
    pairLikelihood x m k / (pairLikelihood x m k + pairLikelihood x w k)
  else 1

/-- Second-pass score weights only the base-quality log contribution; insert-size, fallback
and prior contributions retain their first-pass values. -/
noncomputable def secondLogScore {A N : ℕ} (x : ReadData A N) (f : Fin A → ℝ)
    (w m : Fin A) : ℝ :=
  (∑ k ∈ alignedReads x m,
    (secondWeight x w m k * baseLog x m k + Real.log (insertFrequency x k))) +
    (∑ k ∈ Finset.univ \ alignedReads x m, Real.log (fallbackProbability x k)) + Real.log (f m)

/-- **Read-likelihood posterior and two-pass HLA allele typing.** For finitely many candidate
full genomic alleles of one HLA gene and read pairs each aligned to at least one candidate,
use ancestry-specific population frequencies as priors. The base law is one categorical
(one-draw multinomial) observation with match probability `1 - 10^(-q/10)` and each mismatch
probability `10^(-q/10)/3`. Independence of positions, paired reads and insert sizes is encoded
by `pairLikelihood` and `readLikelihood`; insert sizes use the empirical frequency in the run.

Unaligned pairs receive `s_k = (10^(-9.3)/3)^(l_k1 + l_k2)`, so their log contribution is exactly
`(l_k1 + l_k2) * log (10^(-9.3)/3)`, approximately `-22.5` times the total length (rounded to
`-23` in the source). The fallback is the all-mismatch product at quality 93, rather than a
lower bound for every possible quality-zero observation or insert-size frequency. For varying
read lengths, the unaligned contribution is a sum; the page's `(N - N_m) * s'` is its special
case when all unaligned log fallbacks agree.

The posterior is the prior times the read likelihood divided by the evidence. To use the
page's product denominator literally, `hEvidenceFactorization` explicitly requires that the
given positive evidence factors multiply to the finite Bayes evidence. Conditional independence
of reads given an allele alone does not imply this factorization for unconditional marginals.
The log posterior differs from `logScore` by the allele-independent log evidence.

A first allele maximizes `logScore`. For the second pass, pairs aligned to both a candidate
and the first winner receive weight `l_mk / (l_mk + l_wk)`; pairs aligned only to the candidate
retain weight one. We interpret the source's likelihood "weighted by a factor" as multiplying
only the base-quality log contribution `baseLog` by this weight. The insert-size, unaligned
fallback and allele prior contributions retain their first-pass values, as the source specifies
for insert size and prior probability. A second allele maximizes `secondLogScore`. Ties are
allowed, and no distinctness restriction on the two chosen alleles is imposed. Nonempty
candidates and positive priors, aligned base probabilities and observed insert frequencies
make real logarithms and the weight denominators valid; qualities are bounded by 93.

Source: S. A. Shukla, M. S. Rooney, M. Rajasagi, G. Tiao, P. M. Dixon, M. S. Lawrence et al.,
"Comprehensive analysis of cancer-associated somatic mutations in class I HLA genes",
Nature Biotechnology (2015), Online Methods, "Allele inference" and "Ethnicity inference and
prior probability estimation", https://doi.org/10.1038/nbt.3344. -/
public theorem_wanted readLikelihood_posterior_and_allele_selection {A N : ℕ}
    (x : ReadData A N) (hA : 0 < A)
    (hCoverage : ∀ k, ∃ m, x.aligns m k = true)
    (hRun : x.runInsertSizes ≠ [])
    (hQuality : ∀ k t i, x.quality k t i ≤ 93)
    (hBase : ∀ m k t (h : x.aligns m k = true) i, 0 < alignedBaseProb x m k t h i)
    (hInsert : ∀ k, 0 < insertFrequency x k)
    (f : Fin A → ℝ) (hPrior : ∀ m, 0 < f m) (hPriorSum : ∑ m, f m = 1)
    (readEvidence : Fin N → ℝ) (hReadEvidence : ∀ k, 0 < readEvidence k)
    (hEvidenceFactorization : ∏ k, readEvidence k = evidence x f) :
    (∀ (q : ℝ≥0) (a b : Fin 4),
      baseProb q a b = (if b = a then 1 - phredErrorProb q else phredErrorProb q / 3)) ∧
    (∀ (q : ℝ≥0) (a : Fin 4), (∀ b, 0 ≤ baseProb q a b) ∧ ∑ b, baseProb q a b = 1) ∧
    (phredErrorProb 93 / 3 = (10 : ℝ) ^ (-9.3 : ℝ) / 3) ∧
    (∀ (k : Fin N) (a : (t : Fin 2) → Fin (x.length k t) → Fin 4),
      IsLeast (Set.range fun b : (t : Fin 2) → Fin (x.length k t) → Fin 4 =>
        ∏ t : Fin 2, ∏ i, baseProb 93 (a t i) (b t i)) (fallbackProbability x k)) ∧
    (∀ k, Real.log (fallbackProbability x k) =
      (x.length k 0 + x.length k 1 : ℕ) * Real.log ((10 : ℝ) ^ (-9.3 : ℝ) / 3)) ∧
    (∀ (m : Fin A) (s' : ℝ),
      (∀ k ∈ Finset.univ \ alignedReads x m, Real.log (fallbackProbability x k) = s') →
      (∑ k ∈ Finset.univ \ alignedReads x m, Real.log (fallbackProbability x k)) =
        (N - (alignedReads x m).card : ℕ) * s') ∧
    (∀ m, posterior x f m = f m * (∏ k, pairLikelihood x m k) / (∏ k, readEvidence k) ∧
      Real.log (posterior x f m) = logScore x f m - Real.log (∏ k, readEvidence k)) ∧
    (∃ w : Fin A, (∀ m, logScore x f m ≤ logScore x f w) ∧
      (∀ m, posterior x f m ≤ posterior x f w) ∧
      (∀ m k, secondWeight x w m k =
        if x.aligns m k = true ∧ x.aligns w k = true then
          pairLikelihood x m k / (pairLikelihood x m k + pairLikelihood x w k)
        else 1) ∧
      ∃ v : Fin A, ∀ m, secondLogScore x f w m ≤ secondLogScore x f w v)

end WantedExt.Biology.HLAReadLikelihoodWanted
