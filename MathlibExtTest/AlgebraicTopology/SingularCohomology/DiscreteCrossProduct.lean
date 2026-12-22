/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.DiscreteCrossProduct
import Mathlib.Algebra.Field.ZMod

/-! # Tests for the zeroth singular cohomology cross product -/

noncomputable section

open AlgebraicTopology AlgebraicTopology.ZeroCross CategoryTheory Opposite Set
open scoped TensorProduct

namespace DiscreteCrossTest

-- The integral coefficient action is the existing integer module structure on
-- the native abelian group, not an independent model of H⁰.
example : coefficientModule ℤ ℕ = AddCommGroup.toIntModule (ZeroCross.Group ℤ ℕ) :=
  Subsingleton.elim _ _

-- The class is genuinely evaluated on the unit singular zero-simplex. Its
-- failure to decompose is not a kernel phenomenon, even over the integers.
example : Function.Injective (cross ℤ ℕ ℕ) ∧
    diagonal ℤ ℕ ∉ Set.range (cross ℤ ℕ ℕ) ∧
    atPoint ℤ (ℕ × ℕ) (diagonal ℤ ℕ) (23, 23) = 1 ∧
    atPoint ℤ (ℕ × ℕ) (diagonal ℤ ℕ) (23, 24) = 0 := by
  refine ⟨ZeroCross.injective _ _ _, fun h =>
    (not_finite_iff_infinite.mpr inferInstance) ((diagonal_mem_range_iff ℤ ℕ).mp h),
    ?_, ?_⟩ <;> rw [diagonal_at] <;> norm_num

private def residue : C(ℕ, Fin 2) := ⟨fun n => (Fin.ofNat 2 n), continuous_of_discreteTopology⟩

-- In contrast, equality of the two parity labels *does* come from a tensor,
-- although its support on the product is infinite and neither space is finite.
example : ∃ t : moduleObj ℤ ℕ ⊗[ℤ] moduleObj ℤ ℕ, ∀ m n : ℕ,
    atPoint ℤ (ℕ × ℕ) (cross ℤ ℕ ℕ t) (m, n) =
      if Fin.ofNat 2 m = Fin.ofNat 2 n then 1 else 0 := by
  obtain ⟨s, hs⟩ := (ZeroCross.surjective_iff ℤ (Fin 2) (Fin 2)).mpr (Or.inl inferInstance)
    (diagonal ℤ (Fin 2))
  let t := TensorProduct.map (pull ℤ ℕ (Fin 2) residue) (pull ℤ ℕ (Fin 2) residue) s
  refine ⟨t, fun m n => ?_⟩
  have nat := cross_naturality_apply ℤ (Fin 2) (Fin 2) residue residue s
  change pull ℤ _ _ (residue.prodMap residue) (cross ℤ _ _ s) = cross ℤ ℕ ℕ t at nat
  have step := congrArg (fun a : moduleObj ℤ (ℕ × ℕ) => atPoint ℤ _ a (m, n)) nat.symm
  refine step.trans ((pull_at _ _ _ _ _ _).trans ?_)
  rw [hs]; change atPoint ℤ _ _ (residue m, residue n) = if residue m = residue n then 1 else 0
  rw [diagonal_at]; split_ifs <;> rfl

-- Changing a single integral weight by 19 does not change the cokernel
-- class. Changing every weight by one does change it, even in characteristic two.
example : let v : ℕ → ℤ := fun n => (n : ℤ) + 4
    let w := Function.update v 11 (v 11 + 19)
    modProducts ℤ ℕ ℕ (weightedDiagonal ℤ ℕ v) =
      modProducts ℤ ℕ ℕ (weightedDiagonal ℤ ℕ w) := by
  intro v w; apply (diagonal_cokernel_eq_iff ℤ ℕ v w).mpr
  apply (finite_singleton 11).subset; intro n hn
  by_contra h; exact hn ((Function.update_of_ne (by simpa using h) _ _).symm)

example : let v : ℕ → ZMod 2 := fun n => n
    let w : ℕ → ZMod 2 := fun n => v n + 1
    modProducts (ZMod 2) ℕ ℕ (weightedDiagonal (ZMod 2) ℕ v) ≠
      modProducts (ZMod 2) ℕ ℕ (weightedDiagonal (ZMod 2) ℕ w) := by
  intro v w he
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hfin := (diagonal_cokernel_eq_iff (ZMod 2) ℕ v w).mp he
  have heq : {i | v i ≠ w i} = univ := by ext n; simp [w]
  rw [heq] at hfin; exact infinite_univ hfin

-- No countability or discreteness is needed for the obstruction. The Cantor
-- cube has a totally disconnected topology; the diagonal need not be open.
example : ¬ Function.Surjective (cross ℚ (ℕ → Bool) (ℕ → Bool)) := by
  let emb : ℕ ↪ (ℕ → Bool) := ⟨fun n k => decide (n = k), fun i j e => by
    have := congrFun e i; simpa [eq_comm] using this⟩
  have := Infinite.of_injective emb emb.injective
  intro h; exact (not_finite_iff_infinite.mpr inferInstance)
    (((ZeroCross.surjective_iff ℚ _ _).mp h).elim id id)

-- Finite can mean empty; the nonzero-ring assumption is necessary.
example : Function.Bijective (cross ℤ ℕ Empty) :=
  (ZeroCross.bijective_iff ℤ _ _).mpr (Or.inr inferInstance)

example : Function.Surjective (TensorProduct.FunctionRows.rows (ZMod 1) ℕ ℕ) :=
  Function.surjective_to_subsingleton _

end DiscreteCrossTest
