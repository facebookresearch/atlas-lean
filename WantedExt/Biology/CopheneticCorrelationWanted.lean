/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.MutationCatalogueFit
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace WantedExt.Biology.CopheneticCorrelationWanted

open scoped BigOperators
open Domains.Biology.CancerGenomics.MutationCatalogueFit
open Cslib.Bioinformatics.Phylogenetics.Splits

local notation "SBS96" => Fin 6 × Fin 4 × Fin 4

/-- **Connectivity matrix of one NMF run.** Connectivity in one run, using its fixed choice of an
exposure maximizer. -/
def connectivity {samples k : ℕ} (a : Fin samples → Fin k)
    (m m' : Fin samples) : ℝ :=
  if a m = a m' then 1 else 0

/-- **Consensus matrix of NMF runs.** The mean connectivity over the runs; the statement requires
`runs > 0`. -/
noncomputable def consensus {samples runs k : ℕ}
    (a : Fin runs → Fin samples → Fin k) (m m' : Fin samples) : ℝ :=
  (∑ r, connectivity (a r) m m') / (runs : ℝ)

/-- **Unordered pairs of distinct samples.** Each unordered pair of distinct samples occurs once,
in increasing order. -/
def samplePairs (samples : ℕ) : Finset (Fin samples × Fin samples) :=
  (Finset.univ : Finset (Fin samples)).offDiag.filter fun p => p.1 < p.2

/-- **Nonconstant pairwise values.** Two strictly upper-triangular values differ. Empty and
singleton vectors fail this test. -/
def NonconstantPairs {samples : ℕ} (x : Fin samples → Fin samples → ℝ) : Prop :=
  ∃ p ∈ samplePairs samples, ∃ q ∈ samplePairs samples, x p.1 p.2 ≠ x q.1 q.2

/-- **Mean over sample pairs.** The mean over strictly upper-triangular sample pairs. -/
noncomputable def pairMean {samples : ℕ} (x : Fin samples → Fin samples → ℝ) : ℝ :=
  (∑ p ∈ samplePairs samples, x p.1 p.2) / ((samplePairs samples).card : ℝ)

/-- **Pearson correlation over sample pairs.** Pearson correlation of the two pair vectors,
undefined if either vector is constant. -/
noncomputable def pairCorrelation {samples : ℕ}
    (x y : Fin samples → Fin samples → ℝ) : Option ℝ := by
  classical
  exact if NonconstantPairs x ∧ NonconstantPairs y then
    some ((∑ p ∈ samplePairs samples,
      (x p.1 p.2 - pairMean x) * (y p.1 p.2 - pairMean y)) /
      (Real.sqrt (∑ p ∈ samplePairs samples, (x p.1 p.2 - pairMean x) ^ 2) *
        Real.sqrt (∑ p ∈ samplePairs samples, (y p.1 p.2 - pairMean y) ^ 2)))
    else none

/-- **Average Frobenius error of NMF runs.** Average Frobenius error: average the square roots of
the squared NMF objectives. -/
noncomputable def averageError {samples runs k : ℕ} (A : Matrix SBS96 (Fin samples) ℕ)
    (W : Fin runs → Matrix SBS96 (Fin k) ℝ)
    (H : Fin runs → Matrix (Fin k) (Fin samples) ℝ) : ℝ :=
  (∑ r, Real.sqrt (Cslib.MachineLearning.NMF.objective
    (A.map (fun n => (n : ℝ))) (W r) (H r))) / (runs : ℝ)

/-- **Retained ranks for signature selection.** Rank `k.val + 1` is retained when every step from
rank two through it has a defined,
high correlation and a steep error decrease from the preceding rank. The predicates `high`
and `steep` supply the qualitative criteria; requiring a consecutive prefix is a
formalization choice. Rank one cannot be retained because its correlation is undefined. -/
def Retained {ranks : ℕ} (ρ : Fin ranks → Option ℝ) (error : Fin ranks → ℝ)
    (high : ℝ → Prop) (steep : ℝ → ℝ → Prop) (k : Fin ranks) : Prop :=
  0 < k.val ∧ ∀ j : Fin ranks, 0 < j.val → j ≤ k →
    (∃ v, ρ j = some v ∧ high v) ∧
      ∀ i : Fin ranks, i.val + 1 = j.val → steep (error i) (error j)

/-- **Well-definedness of cophenetic-correlation rank selection.** For a nonempty finite
sample set and a positive number of realized NMF runs at each candidate
rank `k.val + 1`, choose a maximal-exposure component for every sample, with ties resolved
by the supplied fixed assignment. The consensus entries lie in `[0,1]`. A completed
average-linkage run on the entrywise dissimilarity `1 - consensus` supplies cophenetic
distances. Their Pearson correlation with the dissimilarities uses only pairs `m < m'`,
is defined exactly when both pair vectors are nonconstant, and lies in `[-1,1]`.
At rank one, or whenever every run assigns all samples to one component, consensus is
entrywise one, dissimilarities and cophenetic distances are zero, and correlation is undefined.
The reconstruction error, the mean of the per-run Frobenius errors, is nonnegative.
If any ranks satisfy
the retention criteria, a largest retained rank can be selected.

The statement conditions on the outputs of runs from random initializations, requiring
entrywise nonnegativity of the signature and exposure matrices. It prescribes neither a
solver nor a probability law. No ultrametric assumption is imposed on the consensus
dissimilarity. The finite candidate range and the consecutive-prefix interpretation in
`Retained` are formalization choices; `high` and `steep` are parameters because the sources
prescribe no numerical thresholds.

Sources: S. Nik-Zainal, L. B. Alexandrov, D. C. Wedge et al., *Mutational processes molding
the genomes of 21 breast cancers*, Cell 149 (2012), 979–993, Extended Experimental
Procedures and Figure S2, https://doi.org/10.1016/j.cell.2012.04.024;
J. P. Brunet, P. Tamayo, T. R. Golub and J. P. Mesirov, *Metagenes and molecular pattern
discovery using matrix factorization*, PNAS 101 (2004), 4164–4169,
https://doi.org/10.1073/pnas.0308531101. -/
public theorem_wanted copheneticCorrelation_rank_selection
    (samples runs ranks : ℕ) (hSamples : 0 < samples) (hRuns : 0 < runs)
    (A : Matrix SBS96 (Fin samples) ℕ)
    (W : (k : Fin ranks) → Fin runs → Matrix SBS96 (Fin (k.val + 1)) ℝ)
    (H : (k : Fin ranks) → Fin runs → Matrix (Fin (k.val + 1)) (Fin samples) ℝ)
    (a : (k : Fin ranks) → Fin runs → Fin samples → Fin (k.val + 1))
    (d : Fin ranks → Fin samples → Fin samples → ℝ)
    (hW : ∀ k r i j, 0 ≤ W k r i j)
    (hH : ∀ k r j m, 0 ≤ H k r j m)
    (hAssignment : ∀ k r m j, H k r j m ≤ H k r (a k r m) m)
    (hClustering : ∀ k, UpgmaReaches
      (fun m m' => 1 - consensus (a k) m m') {Finset.univ} (d k))
    (high : ℝ → Prop) (steep : ℝ → ℝ → Prop) :
    let c := fun k => consensus (a k)
    let δ := fun k m m' => 1 - c k m m'
    let ρ := fun k => pairCorrelation (δ k) (d k)
    let error := fun k => averageError A (W k) (H k)
    (∀ k m m', c k m m' ∈ Set.Icc 0 1) ∧
      (∀ k, (∃ v, ρ k = some v) ↔ NonconstantPairs (δ k) ∧ NonconstantPairs (d k)) ∧
      (∀ k v, ρ k = some v → v ∈ Set.Icc (-1) 1) ∧
      (∀ k, (k.val = 0 ∨ ∀ r m m', a k r m = a k r m') →
        (∀ m m', c k m m' = 1 ∧ δ k m m' = 0 ∧ d k m m' = 0) ∧ ρ k = none) ∧
      (∀ k, 0 ≤ error k) ∧
      ((∃ k, Retained ρ error high steep k) →
        ∃ chosen, Retained ρ error high steep chosen ∧
          ∀ k, Retained ρ error high steep k → k ≤ chosen)

end WantedExt.Biology.CopheneticCorrelationWanted
