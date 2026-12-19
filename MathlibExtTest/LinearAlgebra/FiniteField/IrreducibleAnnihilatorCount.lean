/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.IrreducibleAnnihilatorCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

namespace Matrix

open Module Polynomial

private abbrev K := ZMod 2
private noncomputable abbrev roots (f : K[X]) (n : ℕ) :=
  Nat.card {A : Matrix (Fin n) (Fin n) K // aeval A f = 0}
private noncomputable def g : K[X] := X ^ 2 + X + 1

private theorem monic_g : g.Monic := by unfold g; monicity; decide
private theorem degree_g : g.natDegree = 2 := by unfold g; compute_degree; decide
private theorem irred_g : Irreducible g := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree_g]; decide
  · intro a
    change Polynomial.eval a (X ^ 2 + X + 1 : K[X]) ≠ 0
    simp only [eval_add, eval_pow, eval_X, eval_one]
    fin_cases a <;> decide

-- Use Mathlib's general linear group order over F₂ and the four-element residue field.
private def ord (q j : ℕ) := ∏ i : Fin j, (q ^ j - q ^ i.val)
private theorem binary_quad (n : ℕ) :
    roots g n = if 2 ∣ n then ord 2 n / ord 4 (n / 2) else 0 := by
  classical
  let _ : Fact (Irreducible g) := ⟨irred_g⟩
  let _ := monic_g.finite_adjoinRoot
  have : _root_.Finite (AdjoinRoot g) := Module.finite_of_finite K
  let _ := Fintype.ofFinite (AdjoinRoot g)
  have hcard : Fintype.card (AdjoinRoot g) = 4 := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K),
      show finrank K (AdjoinRoot g) = 2 from finrank_quotient_span_eq_natDegree.trans degree_g,
      Nat.card_eq_fintype_card (α := K), ZMod.card]
    decide
  have h := natCard_aeval_eq_zero_of_irreducible g monic_g irred_g n
  rw [degree_g, card_GL_field (𝔽 := K), card_GL_field (𝔽 := AdjoinRoot g), hcard, ZMod.card] at h
  exact h

example : roots g 0 = 1 ∧ roots g 2 = 2 ∧ roots g 3 = 0 ∧ roots g 4 = 112 := by
  simp only [binary_quad]; decide

-- A linear f=X kills exactly the zero matrix, also in positive dimension.
example (n : ℕ) : roots X n = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨0, aeval_X _⟩, fun A => Subtype.ext ?_⟩
  simpa only [aeval_X] using A.prop

end Matrix
