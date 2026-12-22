/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.SymplecticInvolutionCount

namespace Matrix.SymplecticInvolutionTests

open Module

variable {K : Type*} [Field K] [Finite K]

private noncomputable abbrev order (K : Type*) [Field K] (n : ℕ) :=
  Nat.card (symplecticGroup (Fin n) K)

private noncomputable abbrev fiber (K : Type*) [Field K] (n r : ℕ) :=
  Nat.card {g : symplecticGroup (Fin n) K // g ^ 2 = 1 ∧
    finrank K (LinearMap.ker (toLin' g.val - LinearMap.id)) = 2 * r}

omit [Finite K] in
private theorem order_zero : order K 0 = 1 := by
  have : Subsingleton (symplecticGroup (Fin 0) K) := ⟨fun x y => Subtype.ext (Subsingleton.elim ..)⟩
  exact Nat.card_unique

-- The two endpoints each have one element, even when they coincide in rank zero.
example (h2 : (2 : K) ≠ 0) (n : ℕ) : fiber K n 0 = 1 ∧ fiber K n n = 1 := by
  have hc : 0 < order K n := Nat.card_pos
  constructor
  · calc
      _ = order K n / (order K 0 * order K (n - 0)) :=
        natCard_symplectic_involution_fixedDimension K h2 n 0 (Nat.zero_le _)
      _ = 1 := by rw [order_zero, one_mul, Nat.sub_zero, Nat.div_self hc]
  · calc
      _ = order K n / (order K n * order K (n - n)) :=
        natCard_symplectic_involution_fixedDimension K h2 n n le_rfl
      _ = 1 := by rw [Nat.sub_self, order_zero, mul_one, Nat.div_self hc]

-- Each nondegenerate plane occurs as an actual fixed space, not just an equal cardinality.
example {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (ha : B.IsAlt) (hn : B.Nondegenerate) (h2 : (2 : K) ≠ 0)
    (W : Submodule K V) (hW : (B.restrict W).Nondegenerate) (hd : finrank K W = 2) :
    ∃ g : B.IsometryEquiv B, Function.Involutive g ∧
      LinearMap.ker (g.toLinearEquiv.toLinearMap - LinearMap.id) = W := by
  obtain ⟨e, he⟩ := B.exists_equiv_symplectic_involutions_fixedSpace ha hn h2 1
  obtain ⟨g, hg⟩ := e.surjective ⟨W, hW, hd⟩
  exact ⟨g.val, g.prop.1, (he g).symm.trans (congrArg Subtype.val hg)⟩

end Matrix.SymplecticInvolutionTests
