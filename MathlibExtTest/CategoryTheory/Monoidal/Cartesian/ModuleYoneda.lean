/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleYoneda
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleRepresentableMorphism

/-!
Consumer checks for the module-valued Yoneda presheaf over a possibly noncommutative internal
ring: restriction by precomposition, the linear-map action, the fully faithful preimage at the
identity vector, and the round trip through represented modules.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj AddMonObj RingObj ModObj ModuleObj

universe v u

namespace ModuleYonedaTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [RingObj R] {M N : ModuleObjCat R}

example {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : X.unop ⟶ M.X) :
    ((ModuleObj.yonedaModule R M).map f x : Y.unop ⟶ M.X) = f.unop ≫ x :=
  ModuleObj.yonedaModule_map R M f x

example (f : M ⟶ N) (X : Cᵒᵖ) (x : X.unop ⟶ M.X) :
    (((ModuleObj.yonedaModuleFunctor R).map f).app X x : X.unop ⟶ N.X) = x ≫ f.hom := rfl

/-- The Yoneda action on scalars is the internal action on generalized points. -/
example (X : Cᵒᵖ) (r : X.unop ⟶ R) (x : X.unop ⟶ M.X) :
    (show X.unop ⟶ M.X from (show (yonedaRingObj R).obj X from r) •
      (show (ModuleObj.yonedaModule R M).obj X from x)) = r • x := rfl

example (φ : (ModuleObj.yonedaModuleFunctor R).obj M ⟶ (ModuleObj.yonedaModuleFunctor R).obj N) :
    ((ModuleObj.yonedaModuleFunctorFullyFaithful R).preimage φ).hom =
      (φ.app (op M.X) (𝟙 M.X) : M.X ⟶ N.X) := rfl

example (f : M ⟶ N) :
    (ModuleObj.yonedaModuleFunctorFullyFaithful R).preimage
      ((ModuleObj.yonedaModuleFunctor R).map f) = f :=
  (ModuleObj.yonedaModuleFunctorFullyFaithful R).preimage_map f

example : (ModuleObj.yonedaModuleFunctor R).Full ∧ (ModuleObj.yonedaModuleFunctor R).Faithful :=
  ⟨(ModuleObj.yonedaModuleFunctorFullyFaithful R).full,
    (ModuleObj.yonedaModuleFunctorFullyFaithful R).faithful⟩

example (φ : (ModuleObj.yonedaModuleFunctor R).obj M ⟶ (ModuleObj.yonedaModuleFunctor R).obj N)
    {X : C} (x : X ⟶ M.X) :
    (φ.app (Opposite.op X) x : X ⟶ N.X) = x ≫ (φ.app (Opposite.op M.X) (𝟙 M.X) : M.X ⟶ N.X) :=
  ModuleObj.yonedaModule_identity_value R φ x

/-- Linear maps correspond to Yoneda morphisms through the native fully faithful equivalence. -/
example (f : M ⟶ N) :
    (ModuleObj.yonedaModuleFunctorFullyFaithful R).homEquiv f =
      (ModuleObj.yonedaModuleFunctor R).map f := rfl

/-- The identity representation of the ring-valued Yoneda presheaf. -/
def ringRep : (yonedaRingObj R ⋙ forget RingCat).RepresentableBy R where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

/-- Reconstructing the scalar action from the two Yoneda representations gives the original
action. -/
example (M : ModuleObjCat R) :
    ModuleObj.representedScalarAction R M.X (yonedaRingObj R) (ModuleObj.yonedaModule R M)
      (ringRep R) (ModuleObj.yonedaModuleRepresentableBy R M) = γ[R, M.X] := by
  change lift (fst R M.X) (snd R M.X) ≫ γ[R, M.X] = γ[R, M.X]
  rw [lift_fst_snd, Category.id_comp]

/-- The represented carrier of a Yoneda morphism is its value at the identity vector. -/
example (f : M ⟶ N) :
    ModuleObj.representedModuleHom M.X N.X (yonedaRingObj R) (ModuleObj.yonedaModule R M)
      (ModuleObj.yonedaModule R N) (ModuleObj.yonedaModuleRepresentableBy R M)
      (ModuleObj.yonedaModuleRepresentableBy R N)
      ((ModuleObj.yonedaModuleFunctor R).map f) = f.hom :=
  Category.id_comp f.hom

end ModuleYonedaTest
