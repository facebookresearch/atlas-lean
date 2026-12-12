/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent

@[expose] public section

namespace WantedExt.Biology.GeneTreeBranchRatesWanted

open scoped BigOperators

/-- **Gene-tree branch rates under a species-tree relaxed clock.** Conditional on a
fixed gene-tree branch embedded in a dated species tree, `c > 0` is the locus clock rate,
`R j > 0` is the relative rate of species branch `j`, `L j` is its residence duration,
and `S j` is the expected substitutions per site accumulated during that residence.
The clock assumption is `S j = (c * R j) * L j`. The total expected substitutions
are `c * ∑ j, R j * L j`, and their quotient by the total duration is the locus
clock rate times the time-weighted mean of the species-branch rates.

The species-branch index type is finite and nonempty, as for the finite species
trees of the source. Zero residence durations are allowed, but the total duration is
strictly positive. The imported multispecies coalescent `geneTreeProb` describes
gene-tree topology probabilities. The dated embedding, residence durations, and
substitution clock are additional conditional data here, not lengths or rates
supplied by that law.

Source: H. A. Ogilvie, R. R. Bouckaert, and A. J. Drummond, "StarBEAST2 brings
faster species tree inference and accurate estimates of substitution rates",
Molecular Biology and Evolution 34(8) (2017), 2101–2114, "Species Tree Relaxed
Clocks", equations (7)–(8), Figure 1 and Table 1, DOI: 10.1093/molbev/msx126. -/
public theorem_wanted geneTreeBranchRates {ι : Type*} [Fintype ι] [Nonempty ι]
    (c l : ℝ) (R L S : ι → ℝ)
    (hc : 0 < c) (hR : ∀ j, 0 < R j) (hL : ∀ j, 0 ≤ L j)
    (hl : 0 < l) (h_duration : ∑ j, L j = l)
    (h_accumulation : ∀ j, S j = (c * R j) * L j) :
    let E_total := ∑ j, S j
    let r := E_total / l
    E_total = c * ∑ j, R j * L j ∧
      r = E_total / l ∧
      r = c * ((∑ j, R j * L j) / (∑ j, L j))

/-- **Bounds on gene-tree branch rates under a species-tree relaxed clock.** In the
setting of `geneTreeBranchRates` (a finite nonempty set of species branches, locus
clock rate `c > 0`, species-branch rates `R j > 0`, residence durations `L j ≥ 0` with
positive total `l`, and expected substitutions `S j = (c * R j) * L j`), the gene-tree
branch rate `r = (∑ j, S j) / l` lies between the locus clock rate times the minimum and
times the maximum of the species-branch rates, and equals `c * R k` when all residence
outside branch `k` is zero.

Source: H. A. Ogilvie, R. R. Bouckaert, and A. J. Drummond, "StarBEAST2 brings
faster species tree inference and accurate estimates of substitution rates",
Molecular Biology and Evolution 34(8) (2017), 2101–2114, "Species Tree Relaxed
Clocks", for the rate `r`. The source does not prove the bounds by the scaled minimum
and maximum or the single-branch case. -/
public theorem_wanted geneTreeBranchRates_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (c l : ℝ) (R L S : ι → ℝ)
    (hc : 0 < c) (hR : ∀ j, 0 < R j) (hL : ∀ j, 0 ≤ L j)
    (hl : 0 < l) (h_duration : ∑ j, L j = l)
    (h_accumulation : ∀ j, S j = (c * R j) * L j) :
    let r := (∑ j, S j) / l
    c * Finset.univ.inf' Finset.univ_nonempty R ≤ r ∧
      r ≤ c * Finset.univ.sup' Finset.univ_nonempty R ∧
      (∀ k : ι, (∀ j, j ≠ k → L j = 0) → r = c * R k)

end WantedExt.Biology.GeneTreeBranchRatesWanted
