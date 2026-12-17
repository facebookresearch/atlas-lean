/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Splits
import MathlibExt.LinearAlgebra.Eigenspace.EigenbasisMinpoly

namespace MathlibExtTest.LinearAlgebra.Eigenspace.EigenbasisMinpoly

open Module Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T : End K V)

-- An eigenbasis forces splitting over the original field.
example (b : Basis (Fin (finrank K V)) K V) (μ : Fin (finrank K V) → K)
    (hb : ∀ i, T.HasEigenvector (μ i) (b i)) : (minpoly K T).Splits := by
  obtain ⟨s, hs⟩ := T.exists_eigenbasis_iff_minpoly_eq_prod_X_sub_C.mp ⟨b, μ, hb⟩
  rw [hs]
  exact Splits.prod fun a _ ↦ Splits.X_sub_C a

-- Two distinct factors suffice, even if the eigenspaces have large dimension.
example {a b : K} (hab : a ≠ b) (h : minpoly K T = (X - C a) * (X - C b)) :
    ∃ (B : Basis (Fin (finrank K V)) K V) (μ : Fin (finrank K V) → K),
      ∀ i, T.HasEigenvector (μ i) (B i) := by
  classical
  apply T.exists_eigenbasis_iff_minpoly_eq_prod_X_sub_C.mpr
  exact ⟨{a, b}, by simpa [hab] using h⟩

-- The empty product gives the dimension-zero case.
example [Subsingleton V] : ∃ (B : Basis (Fin (finrank K V)) K V) (μ : Fin (finrank K V) → K),
    ∀ i, T.HasEigenvector (μ i) (B i) := by
  apply T.exists_eigenbasis_iff_minpoly_eq_prod_X_sub_C.mpr
  exact ⟨∅, by simp [minpoly.subsingleton]⟩

end MathlibExtTest.LinearAlgebra.Eigenspace.EigenbasisMinpoly
