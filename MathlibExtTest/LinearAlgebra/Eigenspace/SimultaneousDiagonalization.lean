/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.Rat
import MathlibExt.LinearAlgebra.Eigenspace.SimultaneousDiagonalization

open Module

-- Consumer with the original binders: a commuting family of diagonalizable operators.
example {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : ι → Module.End K V)
    (hT : ∀ i, ∃ b : Basis (Fin (finrank K V)) K V, (LinearMap.toMatrix b b (T i)).IsDiag)
    (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ b : Basis (Fin (finrank K V)) K V, ∀ i, (LinearMap.toMatrix b b (T i)).IsDiag :=
  (Module.End.exists_basis_forall_isDiag_toMatrix_iff_forall_commute T hT).2 hc

-- The converse for two operators: a common diagonalizing basis forces `S T = T S`.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S T : Module.End K V) (b : Basis (Fin (finrank K V)) K V)
    (hS : (LinearMap.toMatrix b b S).IsDiag) (hT : (LinearMap.toMatrix b b T).IsDiag) :
    S * T = T * S :=
  (Module.End.exists_basis_isDiag_toMatrix_and_iff_commute S T ⟨b, hS⟩ ⟨b, hT⟩).1 ⟨b, hS, hT⟩

-- Edge case: the empty family, over the field `ℚ` of rational numbers, needs no hypothesis.
example : ∃ b : Basis (Fin (finrank ℚ (Fin 2 → ℚ))) ℚ (Fin 2 → ℚ),
    ∀ i : Empty, (LinearMap.toMatrix b b (i.elim : Module.End ℚ (Fin 2 → ℚ))).IsDiag :=
  (Module.End.exists_basis_forall_isDiag_toMatrix_iff_forall_commute _
    fun i : Empty ↦ i.elim).2 fun i ↦ i.elim
