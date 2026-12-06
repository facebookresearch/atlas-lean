/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolution
public import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolutionSignedPermutation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolutionHaar
import Batteries.Util.ProofWanted

/-!
# Expected characteristic polynomials and finite free additive convolution

The Haar expectation identity. This module also re-exports the signed-permutation formula.

## References

* Adam W. Marcus, Daniel A. Spielman, and Nikhil Srivastava, *Finite free convolutions of
  polynomials*, Probability Theory and Related Fields 182 (2022),
  [arXiv:1504.00350v2](https://arxiv.org/abs/1504.00350v2), Theorem 2.10 with Lemma 2.6 and
  Corollary 2.7.
-/

open MeasureTheory
open scoped Matrix

namespace Polynomial


end Polynomial
