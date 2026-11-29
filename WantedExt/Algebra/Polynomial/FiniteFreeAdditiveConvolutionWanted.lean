/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolution
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Batteries.Util.ProofWanted

/-!
# Expected characteristic polynomials and finite free additive convolution

The expected characteristic polynomial identity for both Haar-random unitary matrices and
uniformly random signed permutation matrices.

## References

* Adam W. Marcus, Daniel A. Spielman, and Nikhil Srivastava, *Finite free convolutions of
  polynomials*, Probability Theory and Related Fields 182 (2022),
  [arXiv:1504.00350v2](https://arxiv.org/abs/1504.00350v2), Theorem 1.2 and Theorem 2.10
  with Lemma 2.6 and Corollary 2.7.
-/

open MeasureTheory
open scoped Matrix

namespace Polynomial

/-- **Finite free additive convolution as a Haar expectation.** For complex Hermitian
matrices $A$ and $B$ of size $d$, the finite free additive convolution of their characteristic
polynomials is the expected characteristic polynomial of $A + UBU^*$ for $U$ distributed
according to normalized Haar measure on the unitary group. The identity is coefficientwise.

Source: Marcus, Spielman, and Srivastava, [arXiv:1504.00350v2](https://arxiv.org/abs/1504.00350v2),
Theorem 1.2. -/
public theorem_wanted finiteFreeAdditiveConvolution_charpoly_coeff_haar {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (k : ℕ) :
    (finiteFreeAdditiveConvolution d A.charpoly B.charpoly).coeff k =
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        let Q : Matrix (Fin d) (Fin d) ℂ := U
        (A + Q * B * Qᴴ).charpoly.coeff k ∂μ

/-- **Finite free additive convolution as a signed-permutation average.** For complex Hermitian
matrices $A$ and $B$ of size $d$, the finite free additive convolution of their characteristic
polynomials is the average of the characteristic polynomials of $A + QBQ^*$ over signed
permutation matrices $Q$. The average is coefficientwise over independent uniform diagonal
signs and a uniform permutation.

Source: Marcus, Spielman, and Srivastava, [arXiv:1504.00350v2](https://arxiv.org/abs/1504.00350v2),
Theorem 2.10 and Lemma 2.6. -/
public theorem_wanted finiteFreeAdditiveConvolution_charpoly_coeff_signedPerm {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) :
    (finiteFreeAdditiveConvolution d A.charpoly B.charpoly).coeff k =
      (∑ s : (Fin d → Bool) × Equiv.Perm (Fin d),
        let Q : Matrix (Fin d) (Fin d) ℂ :=
          Matrix.diagonal (fun i ↦ if s.1 i then 1 else -1) * s.2.permMatrix ℂ
        (A + Q * B * Qᴴ).charpoly.coeff k) /
        (Fintype.card ((Fin d → Bool) × Equiv.Perm (Fin d)) : ℂ)

end Polynomial
