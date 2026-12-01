/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.IsAlgClosed.ExtendEmbedding
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic

-- The two embeddings of `ℚ` into `ℂ` (both the canonical one) differ by an automorphism.
example : ∃ σ : ℂ ≃+* ℂ, ∀ x : ℚ, σ (Rat.castHom ℂ x) = Rat.castHom ℂ x :=
  IsAlgClosed.exists_ringEquiv_comp_eq_of_countable
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) _ _
