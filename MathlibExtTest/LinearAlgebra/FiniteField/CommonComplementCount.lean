/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.CommonComplementCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace Submodule

open Module

private noncomputable abbrev count {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U W : Submodule K V) := Nat.card {C : Submodule K V // IsCompl U C ∧ IsCompl W C}

private theorem small (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (U W : Submodule (ZMod p) V) (n k t : ℕ)
    (hV : finrank (ZMod p) V = n) (hU : finrank (ZMod p) U = k) (hW : finrank (ZMod p) W = k)
    (ht : finrank (ZMod p) (U ⊓ W : Submodule (ZMod p) V) = t) :
    count U W = p ^ (k * (n - k) - (k - t) ^ 2) *
      ∏ j ∈ Finset.range (k - t), (p ^ (k - t) - p ^ j) := by
  have h := natCard_common_complements (ZMod p) V U W (hU.trans hW.symm)
  dsimp only at h
  rw [hV, hU, ht, Nat.card_eq_fintype_card (α := ZMod p), ZMod.card,
    Matrix.card_GL_field (𝔽 := ZMod p) (k-t), ZMod.card,
    ← Finset.prod_range (fun j => p ^ (k-t) - p ^ j)] at h
  exact h

section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

-- Distinct binary planes in dimension four: 8 common complements when they share a line;
-- 6 when the two given planes already sum directly to the ambient space.
example (U W : Submodule (ZMod 2) V) (hV : finrank (ZMod 2) V = 4)
    (hU : finrank (ZMod 2) U = 2) (hW : finrank (ZMod 2) W = 2)
    (ht : finrank (ZMod 2) (U ⊓ W : Submodule (ZMod 2) V) = 1) : count U W = 8 :=
  small 2 U W 4 2 1 hV hU hW ht
example (U W : Submodule (ZMod 2) V) (hV : finrank (ZMod 2) V = 4)
    (hU : finrank (ZMod 2) U = 2) (hW : finrank (ZMod 2) W = 2)
    (h : Disjoint U W) : count U W = 6 :=
  small 2 U W 4 2 0 hV hU hW (by rw [h.eq_bot, finrank_bot])

example (U : Submodule (ZMod 2) V) (hV : finrank (ZMod 2) V = 4)
    (hU : finrank (ZMod 2) U = 2) : count U U = 16 :=
  small 2 U U 4 2 2 hV hU hU (by rwa [inf_idem])
end

-- Distinct lines in a ternary plane have two common complements.
example {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    (U W : Submodule (ZMod 3) V) (hV : finrank (ZMod 3) V = 2) (hU : finrank (ZMod 3) U = 1)
    (hW : finrank (ZMod 3) W = 1) (h : Disjoint U W) : count U W = 2 :=
  small 3 U W 2 1 0 hV hU hW (by rw [h.eq_bot, finrank_bot])

example {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (hd : finrank (ZMod 2) V = 0) : count (⊥ : Submodule (ZMod 2) V) ⊥ = 1 :=
  small 2 ⊥ ⊥ 0 0 0 hd (finrank_bot ..) (finrank_bot ..) (by simp)

-- In a ternary plane the lines other than the two coordinate axes have representatives
-- (1,t) with t ≠ 0; enumerate these independently of the formula.
example : (Finset.univ.filter fun t : ZMod 3 => t ≠ 0).card = 2 := by decide

end Submodule
