/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.LinearAlgebra.Prod

/-!
# The exact module doubling coefficient functor

The functor is the actual pair module, not an assumed exact coefficient object.
Its self-adjunction is constructed from the two-column/two-row Hom equivalence.
This earns finite-limit and finite-colimit preservation through native adjunctions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

variable (R : Type u) [Ring R]

/-- Duplicate both coordinates of a module and every module map. -/
def doubleFunctor : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj M := ModuleCat.of R (M × M)
  map f := ModuleCat.ofHom (f.hom.prodMap f.hom)
  map_id M := by ext x <;> rfl
  map_comp f g := by ext x <;> rfl

@[simp] theorem doubleFunctor_map_apply {M N : ModuleCat.{v} R}
    (f : M ⟶ N) (x : M × M) :
    (doubleFunctor R).map f x = (f x.1, f x.2) := rfl

instance doubleFunctor_additive : (doubleFunctor R).Additive where
  map_add f g := by ext x <;> rfl

/-- A map out of a pair is the same as the pair of maps out of its two summands. -/
def doubleHomEquiv (M N : ModuleCat.{v} R) :
    ((doubleFunctor R).obj M ⟶ N) ≃ (M ⟶ (doubleFunctor R).obj N) where
  toFun f := ModuleCat.ofHom
    ((f.hom.comp (LinearMap.inl R M M)).prod (f.hom.comp (LinearMap.inr R M M)))
  invFun g := ModuleCat.ofHom
    (((LinearMap.fst R N N).comp g.hom).coprod ((LinearMap.snd R N N).comp g.hom))
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change f.hom (x, 0) + f.hom (0, y) = f.hom (x, y)
    rw [← f.hom.map_add]
    congr 1 <;> simp
  right_inv g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((g.hom x).1 + (g.hom 0).2, (g.hom 0).1 + (g.hom x).2) = g.hom x
    simp

@[simp] theorem doubleHomEquiv_apply {M N : ModuleCat.{v} R}
    (f : (doubleFunctor R).obj M ⟶ N) (x : M) :
    doubleHomEquiv R M N f x = (f (x, 0), f (0, x)) := rfl

@[simp] theorem doubleHomEquiv_symm_apply {M N : ModuleCat.{v} R}
    (g : M ⟶ (doubleFunctor R).obj N) (x : M × M) :
    (doubleHomEquiv R M N).symm g x = (g x.1).1 + (g x.2).2 := rfl

/-- The Hom equivalence earns the actual self-adjunction of module doubling. -/
def doubleSelfAdjunction : doubleFunctor R ⊣ doubleFunctor R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := doubleHomEquiv R
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl
      homEquiv_naturality_right := by
        intro M N N' f g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl }

instance doubleFunctor_isLeftAdjoint : (doubleFunctor R).IsLeftAdjoint :=
  (doubleSelfAdjunction R).isLeftAdjoint

instance doubleFunctor_isRightAdjoint : (doubleFunctor R).IsRightAdjoint :=
  (doubleSelfAdjunction R).isRightAdjoint

instance doubleFunctor_preservesFiniteLimits : PreservesFiniteLimits (doubleFunctor R) := by
  infer_instance

instance doubleFunctor_preservesFiniteColimits : PreservesFiniteColimits (doubleFunctor R) := by
  infer_instance

/-- Injectivity is preserved on the actual two coordinates. -/
instance doubleFunctor_preservesMonomorphisms : (doubleFunctor R).PreservesMonomorphisms where
  preserves f hf := by
    apply (ModuleCat.mono_iff_injective _).2
    have hinj := (ModuleCat.mono_iff_injective f).1 hf
    intro x y h
    exact Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h))

/-- Surjectivity is preserved by choosing the two genuine coordinate preimages. -/
instance doubleFunctor_preservesEpimorphisms : (doubleFunctor R).PreservesEpimorphisms where
  preserves f hf := by
    apply (ModuleCat.epi_iff_surjective _).2
    have hsurj := (ModuleCat.epi_iff_surjective f).1 hf
    intro y
    obtain ⟨x₁, hx₁⟩ := hsurj y.1
    obtain ⟨x₂, hx₂⟩ := hsurj y.2
    exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

/-- The diagonal is a real coefficient transformation into the doubled module. -/
def doubleDiagonal : 𝟭 (ModuleCat.{v} R) ⟶ doubleFunctor R where
  app M := ModuleCat.ofHom ((LinearMap.id : M →ₗ[R] M).prod LinearMap.id)
  naturality M N f := by ext x <;> rfl

/-- The coefficient fold adds the two actual module coordinates. -/
def doubleFold : doubleFunctor R ⟶ 𝟭 (ModuleCat.{v} R) where
  app M := ModuleCat.ofHom ((LinearMap.id : M →ₗ[R] M).coprod LinearMap.id)
  naturality M N f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f.hom x.1 + f.hom x.2 = f.hom (x.1 + x.2)
    exact (f.hom.map_add _ _).symm

/-- The first coordinate projection is natural in module maps. -/
def doubleFst : doubleFunctor R ⟶ 𝟭 (ModuleCat.{v} R) where
  app M := ModuleCat.ofHom (LinearMap.fst R M M)
  naturality M N f := by ext x <;> rfl

/-- The second coordinate projection is natural in module maps. -/
def doubleSnd : doubleFunctor R ⟶ 𝟭 (ModuleCat.{v} R) where
  app M := ModuleCat.ofHom (LinearMap.snd R M M)
  naturality M N f := by ext x <;> rfl

@[simp] theorem doubleDiagonal_fst : doubleDiagonal R ≫ doubleFst R = 𝟙 _ := by
  ext M x
  rfl

@[simp] theorem doubleDiagonal_snd : doubleDiagonal R ≫ doubleSnd R = 𝟙 _ := by
  ext M x
  rfl

/-- The independently composed coefficient diagonal/fold is multiplication by two. -/
theorem doubleDiagonal_fold_app (M : ModuleCat.{v} R) :
    (doubleDiagonal R).app M ≫ (doubleFold R).app M = (2 : ℤ) • 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x + x = (2 : ℤ) • x
  exact (two_zsmul x).symm

end ModuleCat

end
