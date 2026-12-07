/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Purity maximizes the BDeu local score

For a discrete variable with `r` states and a parent set with `q` joint
instantiations, the Bayesian Dirichlet equivalent uniform (BDeu) local score
with prior equivalent sample size `α > 0` is maximized over count arrays with
fixed row sums exactly when every row is pure, that is each joint parent
instantiation is observed with a single state. In a SNP pattern, where the
variable is disease status and the parents are SNPs, purity means every joint
genotype is observed only in cases or only in controls.

Sources: X. Jiang and R. E. Neapolitan, "Mining pure, strict epistatic
interactions from high-dimensional datasets: ameliorating the curse of
dimensionality", PLoS ONE 7 (2012), e46771,
`https://doi.org/10.1371/journal.pone.0046771`, Eq. (2) and Theorem 1,
a result of A. P. Singh and A. W. Moore (2005).
-/

@[expose] public section

namespace WantedExt.Biology.BDeuPurityWanted

/-- The BDeu local score `S` of Eq. (2): for row totals `M` and count array `s`,
`∏ j, (Γ(α/q) / Γ(α/q + M j)) * ∏ k, Γ(α/(rq) + s j k) / Γ(α/(rq))`.
Jiang and Neapolitan (Eq. (2)) define it for a prior equivalent sample size `α > 0` and
`q, r ≥ 1`, with `M j = ∑ k, s j k`. -/
noncomputable def bdeuLocalScore {q r : ℕ} (α : ℝ) (M : Fin q → ℕ)
    (s : Fin q → Fin r → ℕ) : ℝ :=
  ∏ j, (Real.Gamma (α / (q : ℝ)) / Real.Gamma (α / (q : ℝ) + (M j : ℝ)) *
    ∏ k, Real.Gamma (α / ((r * q : ℕ) : ℝ) + (s j k : ℝ)) /
      Real.Gamma (α / ((r * q : ℕ) : ℝ)))

/-- A row `j` is pure when one state holds the whole row total and every other
state holds `0`. -/
def IsPureRow {q r : ℕ} (M : Fin q → ℕ) (s : Fin q → Fin r → ℕ)
    (j : Fin q) : Prop :=
  ∃ k, s j k = M j ∧ ∀ k', k' ≠ k → s j k' = 0

/-- The product `∏ j, Γ(α/q) * Γ(α/(rq) + M j) / (Γ(α/q + M j) * Γ(α/(rq)))` for row
totals `M`. The wanted statement `bdeuLocalScore_max_iff_pure`, not proved here, states that
for `α > 0` and `q, r ≥ 1` this is the maximum of the BDeu local score over count arrays with
row totals `M`. -/
noncomputable def bdeuPureScore {q : ℕ} (r : ℕ) (α : ℝ) (M : Fin q → ℕ) : ℝ :=
  ∏ j, (Real.Gamma (α / (q : ℝ)) *
    Real.Gamma (α / ((r * q : ℕ) : ℝ) + (M j : ℝ)) /
    (Real.Gamma (α / (q : ℝ) + (M j : ℝ)) *
      Real.Gamma (α / ((r * q : ℕ) : ℝ))))

/-- **Purity maximizes the BDeu local score** (Jiang and Neapolitan 2012,
Theorem 1, after Singh and Moore 2005). For `α > 0` and fixed row totals, the
BDeu local score is at most the pure-rows value, with equality exactly when every
row is pure. The hypotheses `0 < q` and `0 < r` record the source's standing
assumption that `q` and `r` count instantiations and states.

Source: X. Jiang and R. E. Neapolitan, PLoS ONE 7 (2012), e46771, Eq. (2) and
Theorem 1, `https://doi.org/10.1371/journal.pone.0046771`. -/
public theorem_wanted bdeuLocalScore_max_iff_pure {q r : ℕ} (hq : 0 < q)
    (hr : 0 < r) (α : ℝ) (hα : 0 < α) (M : Fin q → ℕ)
    (s : Fin q → Fin r → ℕ) (hrow : ∀ j, ∑ k, s j k = M j) :
    bdeuLocalScore α M s ≤ bdeuPureScore r α M ∧
      (bdeuLocalScore α M s = bdeuPureScore r α M ↔ ∀ j, IsPureRow M s j)

end WantedExt.Biology.BDeuPurityWanted
