/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Iterated scalar extension of a subalgebra

For a tower of commutative semirings `R → S → T`, tensoring the inclusion of an `R`-subalgebra
first with `S` and then with `T` gives the same range as extending directly to `T`. The ranges
are compared as `T`-subalgebras using the tensor equivalence that cancels the intermediate
base change. The proof uses surjectivity onto the first range, not flatness.
-/

public section

open scoped TensorProduct

namespace Subalgebra

open Algebra.TensorProduct

/-- Cancellation of the intermediate base change carries the iterated `T`-subalgebra range of
`P` in `T ⊗[S] (S ⊗[R] A)` onto its direct range in `T ⊗[R] A`. -/
theorem baseChange_baseChange_map_cancelBaseChange
    {R S T A : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T] [CommSemiring A]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra R A]
    (P : Subalgebra R A) :
    ((P.baseChange S).baseChange T).map
        (Algebra.TensorProduct.cancelBaseChange R S T T A).toAlgHom = P.baseChange T := by
  let f := Algebra.TensorProduct.map (AlgHom.id S S) P.val
  let p := Algebra.TensorProduct.map (AlgHom.id T T) f.rangeRestrict
  let g := Algebra.TensorProduct.map (AlgHom.id T T) f.range.val
  let q := Algebra.TensorProduct.map (AlgHom.id T T) P.val
  let α := Algebra.TensorProduct.cancelBaseChange R S T T A
  let β := Algebra.TensorProduct.cancelBaseChange R S T T P
  have hp : Function.Surjective p := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul t x =>
      obtain ⟨a, rfl⟩ := f.rangeRestrict_surjective x
      exact ⟨t ⊗ₜ[S] a, rfl⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add p a b⟩
  have hfactor : g.comp p = Algebra.TensorProduct.map (AlgHom.id T T) f := by
    dsimp only [g, p]
    rw [← map_id_comp, AlgHom.val_comp_rangeRestrict]
  have hcancel : α.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id T T) f) =
      q.comp β.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro t x
    induction x using TensorProduct.inductionOn with
    | tmul s a =>
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, f, q, α, β, map_tmul,
        AlgHom.id_apply, cancelBaseChange_tmul]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
  have hc : (α.toAlgHom.comp g).comp p = q.comp β.toAlgHom := by
    rw [AlgHom.comp_assoc, hfactor, hcancel]
  change g.range.map α.toAlgHom = q.range
  rw [← AlgHom.range_comp]
  apply SetLike.ext
  intro x
  simp only [AlgHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hp y
    exact ⟨β z, (AlgHom.congr_fun hc z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨p (β.symm z), (AlgHom.congr_fun hc (β.symm z)).trans
      (congrArg q (β.apply_symm_apply z))⟩

end Subalgebra
