/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.TaxonomicEvaluation

@[expose] public section

namespace WantedExt.Biology.ExpectedTaxonomyWanted

open CSLibExt.Bioinformatics.TaxonomicEvaluation
open Cslib.Algorithms.Lean.SuffixArray (lcp)

/-- **Lowest-common-ancestor truncation of expected taxonomy.** For labels of positive fixed
rank depth `R` and a nonempty finite training set, the expected taxonomy is the query prefix
whose length is the maximum pairwise longest-common-prefix length with a training label.
It equals the full query label exactly when a training record carries that label. At every
positive depth `n`, it reaches rank `n` exactly when `n ≤ R` and some training label shares the
first `n` ranks. Thus a training-relative singleton stops at its deepest represented clade.
One training record attains the returned depth.

For cross-validation, take `training = trainingFold db fold (fold s)` and `query = label s`.
The characterization holds for every fold assignment, including stratified assignments.
For whole-database evaluation, take `training = db` and `query = label s` with `s ∈ db`:
the query itself witnesses full-label recovery and an exact reference match, attaining the
maximum available taxonomic resolution. Rankwise scoring uses these expected targets.

Positive depth excludes the empty-root exception to full-label recovery; nonempty training
makes the maximum attained. Sequences are represented by distinct records, which may share
labels.

Source: M. S. Robeson II et al., "RESCRIPt: Reproducible sequence taxonomy reference database
management", PLoS Computational Biology 17(11) (2021), e1009581, Methods, "Reference database
benchmarks", <https://doi.org/10.1371/journal.pcbi.1009581>. -/
public theorem_wanted expectedTaxonomy_truncation {Taxon Record : Type*} [DecidableEq Taxon]
    {R : ℕ} (hR : 0 < R) (label : Record → Vector Taxon R) (training : Finset Record)
    (htraining : training.Nonempty) (query : Vector Taxon R) :
    expectedTaxonomy label training query <+: query.toList ∧
    (expectedTaxonomy label training query = query.toList ↔
      ∃ t ∈ training, label t = query) ∧
    (∀ n : ℕ, 0 < n →
      (n ≤ (expectedTaxonomy label training query).length ↔
        n ≤ R ∧ ∃ t ∈ training, query.toList.take n = (label t).toList.take n)) ∧
    (∃ t ∈ training,
      (expectedTaxonomy label training query).length = lcp query.toList (label t).toList)

end WantedExt.Biology.ExpectedTaxonomyWanted
