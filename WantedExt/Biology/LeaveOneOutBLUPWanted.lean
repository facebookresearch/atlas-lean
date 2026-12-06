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

/-- The genetic BLUP smoother for fixed full-data variance components. -/
noncomputable def hatMatrix {n : ℕ} (M : Model n) : Matrix (Fin n) (Fin n) ℝ :=
  (M.σg2 • M.K) * M.V⁻¹

/-- Predict the genetic component of individual `k` from the other individuals' residuals,
using the retained principal covariance matrix and the full-data variance components. -/
noncomputable def deletedBLUP {n : ℕ} (M : Model (n + 1)) (r : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  (fun j => M.σg2 * M.K k (k.succAbove j)) ⬝ᵥ
    ((M.V.submatrix k.succAbove k.succAbove)⁻¹ *ᵥ (r ∘ k.succAbove))

/-- Apply the leave-one-out correction to triples of fitted prediction, smoother diagonal
and covariate residual. The counter counts scalar arithmetic in a unit-cost model:
one multiplication, two subtractions and one division for each input triple. -/
noncomputable def correctBLUPs : List (ℝ × ℝ × ℝ) → List ℝ × ℕ
  | [] => ([], 0)
  | (g, h, r) :: xs =>
    let result := correctBLUPs xs
    ((g - h * r) / (1 - h) :: result.1, result.2 + 4)

/-- **Leave-one-out BLUP from a single model fit.** For `N = n + 1` individuals, `M` holds
full-data fitted variance components, and the covariate design `X` has full column rank.
Set `r = y - X β̂`, with `β̂ = M.gls X y`, and `H = σg² K V⁻¹`. The in-sample genetic BLUP
is `H r`. Holding `β̂` and both variance components fixed, the independently defined
prediction from the other `N - 1` individuals equals `(BLUP_k - H_kk r_k) / (1 - H_kk)`.
The denominator is positive, and all predictions are recovered with exactly `4N` scalar
arithmetic operations once the full-data BLUP, residuals and diagonal of `H` are available.

The covariance assumptions are those of `Model`: positive semidefinite `K`, nonnegative
genetic variance and positive noise variance. The identity holds for any such fixed fitted
values, hence for REML estimates satisfying these conditions, and for every observed `y`.
It includes the Gaussian genotype model with `K = (1 / m) • (Z * Zᵀ)` for `m > 0`; no
additional genotype or distributional assumption is needed for this algebraic identity.

Source: X. Liu et al., "GBAT: a gene-based association test for robust detection of trans-gene
regulation", Genome Biology 21 (2020), 211, Methods, Eq. (2),
https://doi.org/10.1186/s13059-020-02120-1. -/
public theorem_wanted cvBLUP_eq {n p : ℕ} (M : Model (n + 1))
    (X : Matrix (Fin (n + 1)) (Fin p) ℝ) (hX : Function.Injective X.mulVec)
    (y : Fin (n + 1) → ℝ) :
    let r := y - X *ᵥ M.gls X y
    let H := hatMatrix M
    let g := M.blup X y
    g = H *ᵥ r ∧
      (∀ k : Fin (n + 1), 0 < 1 - H k k ∧
        deletedBLUP M r k = (g k - H k k * r k) / (1 - H k k)) ∧
      (let result := correctBLUPs (List.ofFn (fun k : Fin (n + 1) => (g k, H k k, r k)))
       result.1 = List.ofFn (deletedBLUP M r) ∧ result.2 = 4 * (n + 1))

end WantedExt.Biology.StatisticalGenetics.LeaveOneOutBLUPWanted
