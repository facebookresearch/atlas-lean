/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace WantedExt.Biology.IdenticalConditionBatchWanted

open Matrix

/-- In a finite-sample additive model, the three real design columns are ordered as intercept,
condition and batch, and the linear predictor (the mean on the model's scale) is `X.mulVec β`.
If the intercept column is `1` and the condition and batch columns are identical, the design
matrix has rank less than three. Moreover, every nonzero transfer `t` from the batch coefficient
to the condition coefficient preserves the linear predictor at every sample, keeps the
intercept fixed, and changes both separate coefficients. Thus the condition and batch effects
cannot be separately identified.

Sources: Love, Anders and Huber, DESeq2 1.46.0, "Model matrix not full rank", subsection
"Linear combinations"
(https://bioconductor.org/packages/3.20/bioc/vignettes/DESeq2/inst/doc/DESeq2.html);
Holmes and Huber, §8.7.1, equation 8.1, with the interaction omitted
(https://web.stanford.edu/class/bios221/book/08-chap.html#sec-countdata-lm);
Axler, *Linear Algebra Done Right*, 4th ed., §3B, Definition 3.11 and Theorem 3.21
(https://linear.axler.net/LADR4e.pdf). The finite sample index supplies the finite-dimensional
setting for rank–nullity; no independence of the remaining columns is assumed. -/
public theorem_wanted rank_lt_three_and_nonidentifiable (n : ℕ)
    (X : Matrix (Fin n) (Fin 3) ℝ) (hintercept : ∀ i, X i 0 = 1)
    (hidentical : ∀ i, X i 1 = X i 2) :
    X.rank < 3 ∧
      ∀ (β : Fin 3 → ℝ) (t : ℝ), t ≠ 0 →
        X.mulVec ![β 0, β 1 + t, β 2 - t] = X.mulVec β ∧
          β 1 + t ≠ β 1 ∧ β 2 - t ≠ β 2

/-- The additive design matrix with one row `(1, cᵢ, bᵢ)` per sample `i`, where `cᵢ` is its binary
condition and `bᵢ` its binary batch. -/
def twoFactorDesign {ι : Type*} (condition batch : ι → Bool) : Matrix ι (Fin 3) ℝ :=
  fun i ↦ ![1, ((condition i).toNat : ℝ), ((batch i).toNat : ℝ)]

/-- The coefficient vector `(intercept, condition effect, batch effect)`. -/
def coefficientVector (intercept condition batch : ℝ) : Fin 3 → ℝ :=
  ![intercept, condition, batch]

/-- The direction that adds to the condition effect and subtracts from the batch effect. -/
def confoundingDirection : Fin 3 → ℝ := ![0, 1, -1]

/-- The three fully crossed rows for `(0, 0)`, `(1, 0)` and `(0, 1)`, whose determinant is one. -/
def fullyCrossedMinor : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]]

/-- **Exact kernels and ranks for identical and crossed factor columns.** Let a finite
additive design have rows `(1, cᵢ, bᵢ)`, with binary condition indicators `cᵢ` and batch
indicators `bᵢ`.

1. If `cᵢ = bᵢ` for every sample and both levels occur, its kernel is exactly the line spanned by
   `(0, 1, -1)` and its rank is two. Thus `(α, β, γ)` and `(α, β + t, γ - t)` give the same fitted
   means for every `t`; in particular, `(2, 3, 0)` and `(2, 1, 2)` both give means `2` and `5`.
2. If the only observed pair is `(1, 1)`, the kernel has dimension two, not one.
3. The three rows for `(0, 0)`, `(1, 0)` and `(0, 1)` form `fullyCrossedMinor`, whose determinant
   is one. Thus if all four binary condition/batch pairs occur, the kernel is zero and the rank is
   three, so the coefficients are identifiable. The remaining row is not needed for rank; full
   crossing is sufficient here, not necessary.

The first assertion specializes `rank_lt_three_and_nonidentifiable` to both observed levels. The
exact kernels, ranks and determinant are derived here by rank-nullity for the page's exercise.

Sources: Love, Anders and Huber, *DESeq2* 1.46.0 vignette, “Model matrix not full rank”, “Linear
combinations”; Holmes and Huber, *Modern Statistics for Modern Biology*, Section 8.7.1,
equation 8.1. -/
public theorem_wanted identicalConditionBatchColumns :
    (∀ {ι : Type*} [Fintype ι] (condition batch : ι → Bool), condition = batch →
      (∃ i, condition i = false) → (∃ i, condition i = true) →
        LinearMap.ker (twoFactorDesign condition batch).mulVecLin =
            Submodule.span ℝ ({confoundingDirection} : Set (Fin 3 → ℝ)) ∧
          (twoFactorDesign condition batch).rank = 2 ∧
          (∀ intercept conditionEffect batchEffect shift,
            twoFactorDesign condition batch *ᵥ
                coefficientVector intercept conditionEffect batchEffect =
              twoFactorDesign condition batch *ᵥ
                coefficientVector intercept (conditionEffect + shift) (batchEffect - shift)) ∧
          twoFactorDesign condition batch *ᵥ coefficientVector 2 3 0 =
            twoFactorDesign condition batch *ᵥ coefficientVector 2 1 2) ∧
    Module.finrank ℝ
        (LinearMap.ker
          (twoFactorDesign (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ true)).mulVecLin) = 2 ∧
    fullyCrossedMinor.det = 1 ∧
    ∀ {ι : Type*} [Fintype ι] (condition batch : ι → Bool),
      (∀ c b : Bool, ∃ i, condition i = c ∧ batch i = b) →
        LinearMap.ker (twoFactorDesign condition batch).mulVecLin = ⊥ ∧
          (twoFactorDesign condition batch).rank = 3

end WantedExt.Biology.IdenticalConditionBatchWanted
