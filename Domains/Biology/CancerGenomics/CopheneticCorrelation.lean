/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.MutationCatalogueFit
public import Mathlib.Analysis.Real.Sqrt

/-!
# Consensus matrices and cophenetic correlation of NMF runs

The quantities that cophenetic-correlation rank selection compares across repeated nonnegative
factorizations of a mutation catalogue: the connectivity matrix of one run, the consensus matrix
of several runs, the unordered pairs of distinct samples, the mean and the Pearson correlation
over those pairs, and the average Frobenius error of the runs.

## References

* J. P. Brunet, P. Tamayo, T. R. Golub and J. P. Mesirov, *Metagenes and molecular pattern
  discovery using matrix factorization*, PNAS 101 (2004), 4164–4169.
  <https://doi.org/10.1073/pnas.0308531101>
* S. Nik-Zainal, L. B. Alexandrov, D. C. Wedge et al., *Mutational processes molding the genomes
  of 21 breast cancers*, Cell 149 (2012), 979–993, Extended Experimental Procedures and
  Figure S2. <https://doi.org/10.1016/j.cell.2012.04.024>
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CopheneticCorrelation

open scoped BigOperators

local notation "SBS96" => Fin 6 × Fin 4 × Fin 4

/-- **Connectivity matrix of one NMF run.** Connectivity in one run, using its fixed choice of an
exposure maximizer. -/
def connectivity {samples k : ℕ} (a : Fin samples → Fin k)
    (m m' : Fin samples) : ℝ :=
  if a m = a m' then 1 else 0

/-- **Consensus matrix of NMF runs.** The mean connectivity over the runs; the statement requires a
positive number of runs. -/
noncomputable def consensus {samples runs k : ℕ}
    (a : Fin runs → Fin samples → Fin k) (m m' : Fin samples) : ℝ :=
  (∑ r, connectivity (a r) m m') / (runs : ℝ)

/-- **Unordered pairs of distinct samples.** Each unordered pair of distinct samples occurs once,
in increasing order. -/
def samplePairs (samples : ℕ) : Finset (Fin samples × Fin samples) :=
  (Finset.univ : Finset (Fin samples)).offDiag.filter fun p => p.1 < p.2

/-- **Mean over sample pairs.** The mean over strictly upper-triangular sample pairs. -/
noncomputable def pairMean {samples : ℕ} (x : Fin samples → Fin samples → ℝ) : ℝ :=
  (∑ p ∈ samplePairs samples, x p.1 p.2) / ((samplePairs samples).card : ℝ)

/-- **Pearson correlation over sample pairs.** Pearson correlation of the two pair vectors,
undefined if either vector is constant. -/
noncomputable def pairCorrelation {samples : ℕ}
    (x y : Fin samples → Fin samples → ℝ) : Option ℝ := by
  classical
  exact if (∃ p ∈ samplePairs samples, ∃ q ∈ samplePairs samples, x p.1 p.2 ≠ x q.1 q.2) ∧
      (∃ p ∈ samplePairs samples, ∃ q ∈ samplePairs samples, y p.1 p.2 ≠ y q.1 q.2) then
    some ((∑ p ∈ samplePairs samples,
      (x p.1 p.2 - pairMean x) * (y p.1 p.2 - pairMean y)) /
      (Real.sqrt (∑ p ∈ samplePairs samples, (x p.1 p.2 - pairMean x) ^ 2) *
        Real.sqrt (∑ p ∈ samplePairs samples, (y p.1 p.2 - pairMean y) ^ 2)))
    else none

/-- **Average Frobenius error of NMF runs.** For a mutation catalogue `A` cast to the reals and, for
each run `r`, signature and exposure matrices $W_r$ and $H_r$, the mean over the runs `r` of the
Frobenius norm $\lVert A - W_r H_r \rVert_F$, the square root of run `r`'s NMF objective (its
squared Frobenius distance); $0$ when there are no runs. -/
noncomputable def averageError {samples runs k : ℕ} (A : Matrix SBS96 (Fin samples) ℕ)
    (W : Fin runs → Matrix SBS96 (Fin k) ℝ)
    (H : Fin runs → Matrix (Fin k) (Fin samples) ℝ) : ℝ :=
  (∑ r, Real.sqrt (Cslib.MachineLearning.NMF.objective
    (A.map (fun n => (n : ℝ))) (W r) (H r))) / (runs : ℝ)

end Domains.Biology.CancerGenomics.CopheneticCorrelation
