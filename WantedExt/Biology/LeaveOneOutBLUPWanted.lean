/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.BOLTLMM
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.LeaveOneOutBLUPWanted

open Matrix MathlibExt.Biology.StatisticalGenetics.BOLTLMM

/-- For a model with variance components $\sigma_g^2$ and $\sigma_\epsilon^2$ and relatedness matrix
$K$, the matrix $H = \sigma_g^2 K V^{-1}$, where $V = \sigma_g^2 K + \sigma_\epsilon^2 I$. -/
noncomputable def hatMatrix {n : ℕ} (M : Model n) : Matrix (Fin n) (Fin n) ℝ :=
  (M.σg2 • M.K) * M.V⁻¹

/-- For a model on $n + 1$ individuals with variance component $\sigma_g^2$, relatedness matrix $K$
and marginal covariance $V$, a vector $r$ and an individual $k$, the number
$\sigma_g^2 \sum_{j \ne k} K_{kj} [(V_{-k})^{-1} r_{-k}]_j$, where $V_{-k}$ is $V$ with row and
column $k$ deleted and $r_{-k}$ is $r$ without its entry $k$. -/
noncomputable def deletedBLUP {n : ℕ} (M : Model (n + 1)) (r : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  (fun j => M.σg2 * M.K k (k.succAbove j)) ⬝ᵥ
    ((M.V.submatrix k.succAbove k.succAbove)⁻¹ *ᵥ (r ∘ k.succAbove))

/-- **Leave-one-out BLUP from a single model fit.** For `N = n + 1` individuals, `M` holds
full-data fitted variance components, and the covariate design `X` has full column rank,
so that `M.gls X y` is the genuine GLS estimate. The identity itself does not need this
hypothesis.
Set `r = y - X β̂`, with `β̂ = M.gls X y`, and `H = σg² K V⁻¹`. The in-sample genetic BLUP
is `H r`. Holding `β̂` and both variance components fixed, the independently defined
prediction from the other `N - 1` individuals equals `(BLUP_k - H_kk r_k) / (1 - H_kk)`.
The denominator is positive.

The covariance assumptions are those of `Model`: positive semidefinite `K`, nonnegative
genetic variance and positive noise variance. The identity holds for any such fixed fitted
values and for every observed `y`.

Source: X. Liu et al., "GBAT: a gene-based association test for robust detection of trans-gene
regulation", Genome Biology 21 (2020), 211, Methods, Eq. (2),
https://doi.org/10.1186/s13059-020-02120-1; J. Mefford et al., "Efficient Estimation and
Applications of Cross-Validated Genetic Predictions to Polygenic Risk Scores and Linear Mixed
Models", J. Comput. Biol. 27(4) (2020) 599–612, Methods, Eq. (7),
https://doi.org/10.1089/cmb.2019.0325. The source does not prove the positivity of `1 - H_kk`,
nor the identity at fixed parameters other than its REML estimates. -/
public theorem_wanted cvBLUP_eq {n p : ℕ} (M : Model (n + 1))
    (X : Matrix (Fin (n + 1)) (Fin p) ℝ) (_hX : Function.Injective X.mulVec)
    (y : Fin (n + 1) → ℝ) :
    let r := y - X *ᵥ M.gls X y
    let H := hatMatrix M
    let g := M.blup X y
    g = H *ᵥ r ∧
      (∀ k : Fin (n + 1), 0 < 1 - H k k ∧
        deletedBLUP M r k = (g k - H k k * r k) / (1 - H k k))

end WantedExt.Biology.StatisticalGenetics.LeaveOneOutBLUPWanted
