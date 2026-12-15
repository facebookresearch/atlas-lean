/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.Field.SpectralNormAlgEquiv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.Complex

/-!
# Tests for automorphisms preserving the norm of an algebraic extension

The lemma applies to an algebraic closure with the spectral norm and to `ℚ̄_p` over `ℚ_p`.
-/

/-- Every automorphism of an algebraic closure `K̄` of a complete nontrivially normed ultrametric
field `K`, with the spectral norm, preserves the norm. -/
example {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    letI := spectralNorm.normedField K (AlgebraicClosure K)
    letI := spectralNorm.normedAlgebra K (AlgebraicClosure K)
    ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (y : AlgebraicClosure K), ‖σ y‖ = ‖y‖ := by
  let := spectralNorm.normedField K (AlgebraicClosure K)
  let := spectralNorm.normedAlgebra K (AlgebraicClosure K)
  exact NormedAlgebra.norm_algEquiv

/-- Every `ℚ_[p]`-automorphism of `ℚ̄_p` preserves the norm. -/
example (p : ℕ) [Fact p.Prime] (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (y : PadicAlgCl p) :
    ‖σ y‖ = ‖y‖ :=
  NormedAlgebra.norm_algEquiv σ y
