/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarMorphismDegreeIso

/-!
# Detecting equality of algebra morphisms in one evaluated bar degree

On a map into an algebra, the unit and the target action recover the map from its
image under the monad. Iterating on the maps of free algebras gives detection by
a single simplicial component, without using the augmentation target.
-/

public section

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C} {A B : T.Algebra}

private theorem carrier_eq_of_map_eq (f g : A ⟶ B) (h : T.map f.f = T.map g.f) : f.f = g.f := by
  have recover (p : A.A ⟶ B.A) : T.η.app A.A ≫ T.map p ≫ B.a = p := by
    rw [← Category.assoc, ← T.η.naturality p, Category.assoc, B.unit, Functor.id_map]
    exact Category.comp_id p
  exact (recover f.f).symm.trans
    ((congrArg (fun k ↦ T.η.app A.A ≫ k ≫ B.a) h).trans (recover g.f))

private theorem carrier_eq_of_pow_map_eq (n : ℕ) (f g : A ⟶ B)
    (h : (monadPow T n).map f.f = (monadPow T n).map g.f) : f.f = g.f := by
  induction n generalizing A B with
  | zero => exact h
  | succ n ih =>
    exact carrier_eq_of_map_eq f g (ih (T.free.map f.f) (T.free.map g.f) h)

/-- At the unique discrete point, equality of the original left components of `emHom` in any
single degree is equivalent to equality of the two source algebra morphisms. -/
theorem emHom_eval_degree_eq_iff (f g : A ⟶ B) (n : ℕ) :
    emEvalAlgebra.map ((emHom f).left.app (Opposite.op (SimplexCategory.mk n))) =
      emEvalAlgebra.map ((emHom g).left.app (Opposite.op (SimplexCategory.mk n))) ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  apply Algebra.Hom.ext
  apply carrier_eq_of_pow_map_eq (n + 1) f g
  apply (cancel_mono (eqToHom (monadPow_succ_obj_eq T n B.A))).mp
  rw [emHom_eval_degree_f_pow, emHom_eval_degree_f_pow, h]

end CategoryTheory.Monad
