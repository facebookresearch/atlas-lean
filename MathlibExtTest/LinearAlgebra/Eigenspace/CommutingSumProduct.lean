/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Eigenspace.CommutingSumProduct

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {S T : End ℂ V} {μ : ℂ}

-- With one summand chosen, the other eigenvalue is determined.
example (h : Commute S T) (hμ : (S + T).HasEigenvalue μ) :
    ∃ a, S.HasEigenvalue a ∧ T.HasEigenvalue (μ - a) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h.exists_add_of_hasEigenvalue_add hμ
  exact ⟨a, ha, by simpa using hb⟩

-- Zero is included: the product theorem does not require either operator to be invertible.
example (h : Commute S T) (h₀ : (S * T).HasEigenvalue 0) :
    S.HasEigenvalue 0 ∨ T.HasEigenvalue 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := h.exists_mul_of_hasEigenvalue_mul h₀
  rcases mul_eq_zero.mp hab.symm with rfl | rfl
  · exact Or.inl ha
  · exact Or.inr hb
