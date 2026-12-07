/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.BDeuPurityWanted
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Expansion bound on BDeu scores of SNP patterns -/

@[expose] public section

namespace WantedExt.Biology.BDeuExpansionWanted

open WantedExt.Biology.BDeuPurityWanted

/-- Adding SNPs with `v` combined genotype states to a pattern with `q` parent
instantiations and `r` disease states gives `q * v` expanded instantiations.
For every natural-valued split `t` preserving each original count `s j k`,
the expanded BDeu local score is bounded by the displayed product, which depends
only on the original counts, the prior equivalent sample size `α`, and `v`.
Expanded row totals are the sums of `t` over disease states. The hypotheses
`0 < q`, `0 < r`, and `0 < v` record the source's nonempty state spaces.

Source: X. Jiang and R. E. Neapolitan, "Mining pure, strict epistatic
interactions from high-dimensional datasets: ameliorating the curse of
dimensionality", PLoS ONE 7 (2012), e46771, section "SNP patterns and a bound
for SNP patterns", Eq. (3) and the subsequent bound,
https://doi.org/10.1371/journal.pone.0046771. -/
public theorem_wanted bdeuLocalScore_expansion_le {q r v : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hv : 0 < v) (α : ℝ) (hα : 0 < α)
    (s : Fin q → Fin r → ℕ) (t : Fin (q * v) → Fin r → ℕ)
    (hsplit : ∀ j k, ∑ l : Fin v, t (finProdFinEquiv (j, l)) k = s j k) :
    bdeuLocalScore α (fun i => ∑ k, t i k) t ≤
      ∏ j, ∏ k, (Real.Gamma (α / ((q * v : ℕ) : ℝ)) *
        Real.Gamma (α / ((r * q * v : ℕ) : ℝ) + (s j k : ℝ)) /
        (Real.Gamma (α / ((q * v : ℕ) : ℝ) + (s j k : ℝ)) *
          Real.Gamma (α / ((r * q * v : ℕ) : ℝ))))

end WantedExt.Biology.BDeuExpansionWanted
