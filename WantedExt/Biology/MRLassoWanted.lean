/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.MRLassoWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open scoped BigOperators

noncomputable def mrLassoObjective {ι : Type*} [Fintype ι]
    (bX bY se : ι → ℝ) (lam θ : ℝ) (θ₀ : ι → ℝ) : ℝ :=
  (∑ j, (bY j - θ₀ j - θ * bX j) ^ 2 / se j ^ 2) + lam * ∑ j, |θ₀ j|

noncomputable def mrLassoRefit {ι : Type*} [Fintype ι]
    (bX bY se : ι → ℝ) (θ₀ : ι → ℝ) : ℝ := by
  classical
  exact ivw (ι := {j : ι // θ₀ j = 0})
    (fun j => bX j.val) (fun j => bY j.val) (fun j => se j.val)

/-- MR-Lasso for fixed summary estimates `bX`, `bY` indexed by a finite type, with
positive outcome standard errors `se` and a supplied tuning parameter `λ > 0`,
is a triple `(θ̂, θ̂₀, θ̂IVW)` whose slope and variant-specific intercepts
jointly globally minimize
`(∑ j, (bY j - θ₀ j - θ * bX j)² / se j²) + λ * (∑ j, |θ₀ j|)`
over all `θ : ℝ` and `θ₀ : ι → ℝ`. Each intercept models the variant's direct
(pleiotropic) effect on the outcome. The reported estimate `θ̂IVW` is the
separate `ivw` refit using exactly the variants with `θ̂₀ j = 0`.
A fitted zero intercept is the inclusion rule for this refit; it does not certify
instrument validity or guarantee that most fitted intercepts are zero.
The refit retains `ivw`'s convention of returning zero when the retained variants
have zero total weight, including when no variants are retained. The definition
selects a minimizing fit without requiring uniqueness. No sampling independence,
tuning-parameter selection, causal identification or consistency is asserted.

Source: E. A. W. Slob and S. Burgess, "A comparison of robust Mendelian
randomization methods using summary data", Genetic Epidemiology 44 (2020),
313–329, Methods, "Outlier-robust methods", Equations (5) and (6),
https://doi.org/10.1002/gepi.22295. -/
public def_wanted mr_lasso {ι : Type*} [Fintype ι]
    (bX bY se : ι → ℝ) (lam : ℝ)
    (hse : ∀ j, 0 < se j) (hlam : 0 < lam) :
    {fit : ℝ × (ι → ℝ) × ℝ //
      IsMinOn (fun p : ℝ × (ι → ℝ) => mrLassoObjective bX bY se lam p.1 p.2)
        Set.univ (fit.1, fit.2.1) ∧
      fit.2.2 = mrLassoRefit bX bY se fit.2.1}

end WantedExt.Biology.MRLassoWanted
