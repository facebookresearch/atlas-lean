/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Effective numbers of genes and of experiments coincide

For a doubly standardized gene-by-experiment expression matrix, the mean squared
off-diagonal entries of the gene-gene and experiment-experiment sample correlation
matrices satisfy Eq. (6) of Cosgrove-Gardner-Kolaczyk, so the effective number of
genes equals the effective number of experiments.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.EffectiveNumbersCoincideWanted

/-- A `p × n` gene-by-experiment expression matrix is doubly standardized when every
row (gene) has mean `0` and variance `1` with divisor `n`, and every column
(experiment) has mean `0` and variance `1` with divisor `p`. The variance conditions
are unfolded: `(1 / n) * ∑ j, (X i j) ^ 2 = 1` is stated as `∑ j, (X i j) ^ 2 = n`,
and likewise for columns. -/
def DoublyStandardized {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  (∀ i, ∑ j, X i j = 0) ∧
  (∀ i, ∑ j, (X i j) ^ 2 = (n : ℝ)) ∧
  (∀ j, ∑ i, X i j = 0) ∧
  (∀ j, ∑ i, (X i j) ^ 2 = (p : ℝ))

/-- The sample gene-gene correlation matrix `Σ̂ = (1 / n) X Xᵀ`. Under double
standardization its diagonal entries are `1`. -/
noncomputable def Sigmahat {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • (X * X.transpose)

/-- The sample experiment-experiment correlation matrix `Δ̂ = (1 / p) Xᵀ X`. Under
double standardization its diagonal entries are `1`. -/
noncomputable def Deltahat {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (p : ℝ)⁻¹ • (X.transpose * X)

/-- `α̂²`, the mean of the squared off-diagonal entries of `Σ̂`, over the
`p * (p - 1)` off-diagonal index pairs. -/
noncomputable def alphahatSq {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) : ℝ :=
  ((p : ℝ) * ((p : ℝ) - 1))⁻¹ *
    ∑ x ∈ (Finset.univ : Finset (Fin p)).offDiag, (Sigmahat X x.1 x.2) ^ 2

/-- `ĉ²`, the mean of the squared off-diagonal entries of `Δ̂`, over the
`n * (n - 1)` off-diagonal index pairs. -/
noncomputable def chatSq {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
    ∑ x ∈ (Finset.univ : Finset (Fin n)).offDiag, (Deltahat X x.1 x.2) ^ 2

/-- The effective number of genes `p̂_eff = p / (1 + (p - 1) α̂²)`. -/
noncomputable def pEff {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) : ℝ :=
  (p : ℝ) / (1 + ((p : ℝ) - 1) * alphahatSq X)

/-- The effective number of experiments `n̂_eff = n / (1 + (n - 1) ĉ²)`. -/
noncomputable def nEff {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) : ℝ :=
  (n : ℝ) / (1 + ((n : ℝ) - 1) * chatSq X)

/-- **Effective numbers of genes and of experiments coincide (Eq. (6)).**
For a doubly standardized `p × n` expression matrix with `p, n ≥ 2`, the mean
squared off-diagonal entries satisfy
`α̂² = (p * (1 + ĉ² * (n - 1)) - n) / (n * (p - 1))`, hence the effective number
of genes equals the effective number of experiments, `p̂_eff = n̂_eff`.
The variance conditions of `DoublyStandardized` give both correlation matrices
unit diagonal, as the source notes. The source's matrix-normal-model remarks on
`Var Δ̂ⱼⱼ'` and `Var Σ̂ᵢᵢ'` are context and are not stated here.

Sources: E. J. Cosgrove, T. S. Gardner and E. D. Kolaczyk, "On the choice and
number of microarrays for transcriptional regulatory network inference", BMC
Bioinformatics 11 (2010), 454, Eq. (6),
https://doi.org/10.1186/1471-2105-11-454; B. Efron, "Are a set of microarrays
independent of each other?", Annals of Applied Statistics 3(3) (2009), 922-942,
Theorem 1, https://doi.org/10.1214/09-AOAS236. -/
public theorem_wanted effectiveNumbers_coincide (p n : ℕ) (hp : 2 ≤ p) (hn : 2 ≤ n)
    (X : Matrix (Fin p) (Fin n) ℝ) (hX : DoublyStandardized X) :
    alphahatSq X = ((p : ℝ) * (1 + chatSq X * ((n : ℝ) - 1)) - (n : ℝ)) /
        ((n : ℝ) * ((p : ℝ) - 1)) ∧
      pEff X = nEff X

end WantedExt.Biology.StatisticalGenetics.EffectiveNumbersCoincideWanted
