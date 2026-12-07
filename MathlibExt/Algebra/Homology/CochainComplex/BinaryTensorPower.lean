/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import MathlibExt.CategoryTheory.DGSource.CochainBifunctor
public import MathlibExt.CategoryTheory.Functor.BifunctorPowers

/-!
# Powers of the cochain tensor bifunctor before monoidal coherence

Over a commutative ring `R`, assume the coproducts defining each binary graded tensor
product exist. Mathlib's induced cochain bifunctor then gives finite left-associated
powers starting at the cochain tensor unit. This uses only the binary tensor coproducts,
without assuming preservation of those coproducts or iterated-tensor coherence.

Power objects and maps specialize the general chosen-unit binary-functor construction.
When the cochain category is monoidal, block splitting and its coherence are provided by
`CategoryTheory.MonoidalCategory.TensorPower`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R]
  [∀ (X Y : GradedObject ℤ (ModuleCat.{u} R)), GradedObject.HasTensor X Y]

/-- The power functor of cochains formed using only binary graded tensor coproducts. -/
noncomputable abbrev binaryTensorPower (n : ℕ) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  Functor.BinaryPower.powerFunctor
    (Functor.uncurry.obj (curriedTensor (ModuleCat.{u} R)).map₂CochainComplex)
    (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)) n

/-- The zeroth power is the cochain tensor unit. -/
@[simp]
theorem binaryTensorPower_obj_zero (X : CochainComplex (ModuleCat.{u} R) ℤ) :
    (binaryTensorPower (R := R) 0).obj X =
      HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ) := rfl

/-- A successor power appends the original cochain complex on the right. -/
@[simp]
theorem binaryTensorPower_obj_succ (X : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    (binaryTensorPower (R := R) (n + 1)).obj X =
      HomologicalComplex.tensorObj ((binaryTensorPower (R := R) n).obj X) X := rfl

/-- A successor power map tensors the preceding power map with the original cochain map. -/
@[simp]
theorem binaryTensorPower_map_succ {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : X ⟶ Y) (n : ℕ) :
    (binaryTensorPower (R := R) (n + 1)).map f =
      HomologicalComplex.tensorHom ((binaryTensorPower (R := R) n).map f) f := by
  change HomologicalComplex.tensorHom ((binaryTensorPower (R := R) n).map f) (𝟙 X) ≫
      HomologicalComplex.tensorHom (𝟙 ((binaryTensorPower (R := R) n).obj Y)) f = _
  rw [← HomologicalComplex.mapBifunctorMap_comp]
  simp only [Category.comp_id, Category.id_comp]

end CochainComplex
