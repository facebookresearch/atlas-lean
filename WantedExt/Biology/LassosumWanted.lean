/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Convex.Function

@[expose] public section

namespace WantedExt.Biology.LassosumWanted

open scoped BigOperators

/-- LASSO residual sum of squares with penalty weight `lam`. -/
noncomputable def lassoObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) (β : Fin p → ℝ) : ℝ :=
  dotProduct (y - X.mulVec β) (y - X.mulVec β) + 2 * lam * ∑ j, |β j|

/-- The summary-statistic LASSO objective `c + βᵀ R β − 2 βᵀ r + 2 lam ∑ j, |β j|`, retaining the
response sum of squares `c`. -/
noncomputable def summaryObjective {p : ℕ} (c : ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (r : Fin p → ℝ) (lam : ℝ) (β : Fin p → ℝ) : ℝ :=
  c + dotProduct β (R.mulVec β) - 2 * dotProduct β r + 2 * lam * ∑ j, |β j|

/-- Reference-panel Gram matrix shrunk toward the identity with weight `s`. -/
noncomputable def shrunkLD {m p : ℕ} (Xr : Matrix (Fin m) (Fin p) ℝ) (s : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (1 - s) • (Xr.transpose * Xr) + s • (1 : Matrix (Fin p) (Fin p) ℝ)

/-- **lassosum: LASSO from summary statistics with a shrunk reference LD matrix.**
For finite real data, `lam ≥ 0` and `0 < s < 1`, shrinking the reference Gram matrix gives a
positive definite matrix. The summary objective is a residual LASSO objective up to a constant,
has the displayed elastic-net expansion, is strictly convex, and has exactly one global
minimizer, the polygenic-score weights. The reference panel need not have full column rank,
and the marginal-correlation vector `r` is arbitrary.

The first equality gives the ordinary LASSO expansion. For standardized data divided by
`√n`, `X.transpose * X` and `X.transpose.mulVec y` are the LD matrix and marginal correlations;
the dependence on the data is through these summaries up to the additive `dotProduct y y`.
Finite dimensions explicitly express the source's finite sample and SNP counts. Residual
squared Euclidean norms and the L1 penalty are written as dot products and sums of absolute
values. The constant in the LASSO representation is independent of `β`.

Source: T. S. H. Mak, R. M. Porsch, S. W. Choi, X. Zhou and P. C. Sham,
"Polygenic scores via penalized regression on summary statistics", Genetic Epidemiology
41 (2017), 469–480, https://doi.org/10.1002/gepi.22050, equations (1)–(8) and the accompanying
proof in the preprint version. -/
public theorem_wanted lassosum_summary_statistics
    {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (Xr : Matrix (Fin m) (Fin p) ℝ) (r : Fin p → ℝ) (lam s : ℝ)
    (hlam : 0 ≤ lam) (hs0 : 0 < s) (hs1 : s < 1) :
    let R := shrunkLD Xr s
    let f := summaryObjective (dotProduct y y) R r lam
    (∀ β : Fin p → ℝ,
      lassoObjective X y lam β =
        summaryObjective (dotProduct y y) (X.transpose * X) (X.transpose.mulVec y) lam β) ∧
    Matrix.PosDef R ∧
    (∃ (W : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) (c : ℝ),
      W.transpose * W = R ∧ W.transpose.mulVec v = r ∧
        ∀ β : Fin p → ℝ, f β = lassoObjective W v lam β + c) ∧
    (∀ β : Fin p → ℝ,
      f β = dotProduct y y + (1 - s) * dotProduct β ((Xr.transpose * Xr).mulVec β) -
        2 * dotProduct β r + s * dotProduct β β + 2 * lam * ∑ j, |β j|) ∧
    StrictConvexOn ℝ Set.univ f ∧
    ∃! βhat : Fin p → ℝ, ∀ β : Fin p → ℝ, f βhat ≤ f β

end WantedExt.Biology.LassosumWanted
