/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Identical condition and batch columns force rank below three and block identification

In a finite-sample additive model with the three real design columns ordered as intercept,
condition and batch, the linear predictor (the mean on the model's scale) is `X.mulVec β`.
When the intercept column is `1` and the condition and batch columns are identical, the
design matrix has rank less than three, and every nonzero transfer `t` from the batch
coefficient to the condition coefficient preserves the linear predictor while changing both
separate coefficients, so the condition and batch effects cannot be separately identified.

The main result is `rank_lt_three_and_nonidentifiable`. The
rank bound holds because `![0, 1, -1]` lies in the kernel of `X.mulVecLin`, so rank-nullity
leaves at most two dimensions for the range. The transfer invariance is a direct computation
using the identical columns. The intercept hypothesis records the modeling context; both
conclusions follow from the identical condition and batch columns. Private helpers
`mulVec_kernelVec`, `kernelVec_ne_zero` and `mulVec_transfer` carry out the kernel
computation, the nonvanishing of the kernel vector, and the transfer computation.

Sources: Love, Anders and Huber, DESeq2 1.46.0, "Model matrix not full rank", subsection
"Linear combinations"
(https://bioconductor.org/packages/3.20/bioc/vignettes/DESeq2/inst/doc/DESeq2.html);
Holmes and Huber, §8.7.1, equation 8.1, with the interaction omitted
(https://web.stanford.edu/class/bios221/book/08-chap.html#sec-countdata-lm);
Axler, *Linear Algebra Done Right*, 4th ed., §3B, Definition 3.11 and Theorem 3.21
(https://linear.axler.net/LADR4e.pdf). The finite sample index supplies the finite-dimensional
setting for rank–nullity; no independence of the remaining columns is assumed.
-/

@[expose] public section

namespace Domains.Biology.IdenticalConditionBatch

open Matrix

/-- The vector `![0, 1, -1]` is in the kernel of `X.mulVecLin` when the condition and batch
columns of `X` are identical: at each sample the two unit entries cancel. -/
private theorem mulVec_kernelVec (n : ℕ) (X : Matrix (Fin n) (Fin 3) ℝ)
    (hidentical : ∀ i, X i 1 = X i 2) :
    X *ᵥ ![0, 1, -1] = 0 := by
  funext i
  have h := hidentical i
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, h]

/-- The kernel vector `![0, 1, -1]` is nonzero: its condition entry is `1`. -/
private theorem kernelVec_ne_zero : ![0, 1, -1] ≠ (0 : Fin 3 → ℝ) := by
  intro h
  simpa using congrFun h 1

/-- Transferring `t` from the batch coefficient to the condition coefficient preserves the
linear predictor when the condition and batch columns of `X` are identical. -/
private theorem mulVec_transfer (n : ℕ) (X : Matrix (Fin n) (Fin 3) ℝ)
    (hidentical : ∀ i, X i 1 = X i 2) (β : Fin 3 → ℝ) (t : ℝ) :
    X *ᵥ ![β 0, β 1 + t, β 2 - t] = X *ᵥ β := by
  funext i
  have h := hidentical i
  simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [h]
  ring

set_option linter.unusedVariables false in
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
public theorem rank_lt_three_and_nonidentifiable (n : ℕ)
    (X : Matrix (Fin n) (Fin 3) ℝ) (hintercept : ∀ i, X i 0 = 1)
    (hidentical : ∀ i, X i 1 = X i 2) :
    X.rank < 3 ∧
      ∀ (β : Fin 3 → ℝ) (t : ℝ), t ≠ 0 →
        X.mulVec ![β 0, β 1 + t, β 2 - t] = X.mulVec β ∧
          β 1 + t ≠ β 1 ∧ β 2 - t ≠ β 2 := by
  refine ⟨?_, ?_⟩
  · have hmem : ![0, 1, -1] ∈ X.mulVecLin.ker := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact mulVec_kernelVec n X hidentical
    have hker : X.mulVecLin.ker ≠ ⊥ := by
      intro h
      rw [h, Submodule.mem_bot] at hmem
      exact kernelVec_ne_zero hmem
    have h1 : 1 ≤ Module.finrank ℝ X.mulVecLin.ker :=
      Submodule.one_le_finrank_iff.mpr hker
    have hnull := X.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at hnull
    have hrank : X.rank = Module.finrank ℝ (LinearMap.range X.mulVecLin) := rfl
    omega
  · intro β t ht
    refine ⟨mulVec_transfer n X hidentical β t, ?_, ?_⟩
    · simpa using ht
    · simpa [sub_eq_add_neg] using ht

end Domains.Biology.IdenticalConditionBatch
