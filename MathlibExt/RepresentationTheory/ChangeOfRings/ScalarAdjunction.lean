/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar adjunctions for representations

Scalar extension and restriction of representations are obtained from
the module functors through the equivalence with actions. Their adjunction
is the module adjunction on the underlying equivariant morphisms. Scalar
extension is additive; no flatness or global exactness is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v₁ v₂

namespace Rep

private def actionHomEquiv {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {H : D ⥤ C} (adj : F ⊣ H) (G : Type*) [Monoid G]
    (M : Action C G) (N : Action D G) :
    ((F.mapAction G).obj M ⟶ N) ≃ (M ⟶ (H.mapAction G).obj N) where
  toFun f := {
    hom := adj.homEquiv M.V N.V f.hom
    comm g := by
      change (M.ρ g).asHom ≫ adj.homEquiv M.V N.V f.hom =
        adj.homEquiv M.V N.V f.hom ≫ H.map (N.ρ g).asHom
      exact adj.homEquiv_naturality_left_square (M.ρ g).asHom f.hom f.hom
        (N.ρ g).asHom (f.comm g) }
  invFun f := {
    hom := (adj.homEquiv M.V N.V).symm f.hom
    comm g := by
      change F.map (M.ρ g).asHom ≫ (adj.homEquiv M.V N.V).symm f.hom =
        (adj.homEquiv M.V N.V).symm f.hom ≫ (N.ρ g).asHom
      exact adj.homEquiv_naturality_right_square (M.ρ g).asHom f.hom f.hom
        (N.ρ g).asHom (f.comm g) }
  left_inv f := by
    apply Action.hom_injective
    exact Equiv.symm_apply_apply _ _
  right_inv f := by
    apply Action.hom_injective
    exact Equiv.apply_symm_apply _ _

private def actionAdjunction {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {H : D ⥤ C} (adj : F ⊣ H) (G : Type*) [Monoid G] :
    F.mapAction G ⊣ H.mapAction G :=
  Adjunction.mkOfHomEquiv {
    homEquiv := actionHomEquiv adj G
    homEquiv_naturality_left_symm := by
      intro M' M N f g
      apply Action.hom_injective
      exact adj.homEquiv_naturality_left_symm f.hom g.hom
    homEquiv_naturality_right := by
      intro M N N' f g
      apply Action.hom_injective
      exact adj.homEquiv_naturality_right f.hom g.hom }

private instance actionMap_additive {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] (G : Type*) [Monoid G] :
    (F.mapAction G).Additive where
  map_add {X Y f g} := by
    apply Action.hom_injective
    exact F.map_add f.hom g.hom

variable {R S G : Type u} [CommRing R] [CommRing S] [Monoid G] (f : R →+* S)

/-- Extend the scalar module of a representation through the action functor. -/
def scalarExtension : Rep.{u} R G ⥤ Rep.{u} S G :=
  ((repIsoAction R G).functor ⋙ (ModuleCat.extendScalars.{u, u, u} f).mapAction G) ⋙
    (repIsoAction S G).inverse

/-- Restrict the scalar module of a representation through the action functor. -/
def scalarRestriction : Rep.{u} S G ⥤ Rep.{u} R G :=
  (repIsoAction S G).functor ⋙
    ((ModuleCat.restrictScalars.{u} f).mapAction G ⋙ (repIsoAction R G).inverse)

/-- Scalar extension is left adjoint to scalar restriction for representations. -/
def scalarAdjunction : scalarExtension (G := G) f ⊣ scalarRestriction (G := G) f :=
  (((repIsoAction R G).toAdjunction).comp
    (actionAdjunction (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f) G)).comp
      ((repIsoAction S G).symm.toAdjunction)

instance scalarExtension_additive : (scalarExtension (G := G) f).Additive := by
  dsimp only [scalarExtension]
  infer_instance

instance scalarRestriction_additive : (scalarRestriction (G := G) f).Additive := by
  dsimp only [scalarRestriction]
  infer_instance

/-- Scalar restriction preserves finite limits through the module restriction functor. -/
instance scalarRestriction_preservesFiniteLimits :
    PreservesFiniteLimits (scalarRestriction (G := G) f) := by
  dsimp only [scalarRestriction]
  infer_instance

/-- Scalar restriction preserves finite colimits through the module restriction functor. -/
instance scalarRestriction_preservesFiniteColimits :
    PreservesFiniteColimits (scalarRestriction (G := G) f) := by
  dsimp only [scalarRestriction]
  infer_instance

/-- Scalar extension preserves projective representations by its adjunction with exact restriction. -/
instance scalarExtension_preservesProjectiveObjects :
    (scalarExtension (G := G) f).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms (scalarAdjunction f)

/-- Forgetting the representation action retains the original module scalar extension. -/
def scalarExtensionForgetIso :
    scalarExtension (G := G) f ⋙ forget₂ (Rep.{u} S G) (ModuleCat.{u} S) ≅
      forget₂ (Rep.{u} R G) (ModuleCat.{u} R) ⋙ ModuleCat.extendScalars.{u, u, u} f :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- Forgetting the representation action retains the original module scalar restriction. -/
def scalarRestrictionForgetIso :
    scalarRestriction (G := G) f ⋙ forget₂ (Rep.{u} R G) (ModuleCat.{u} R) ≅
      forget₂ (Rep.{u} S G) (ModuleCat.{u} S) ⋙ ModuleCat.restrictScalars.{u} f :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

instance scalarExtension_trivial :
    ((scalarExtension (G := G) f).obj (trivial R G R)).IsTrivial where
  out g := by
    change ModuleCat.endRingEquiv ((ModuleCat.extendScalars.{u, u, u} f).obj (ModuleCat.of R R))
      ((ModuleCat.extendScalars.{u, u, u} f).map (𝟙 (ModuleCat.of R R))) = LinearMap.id
    rw [Functor.map_id]
    rfl

private def trivialScalarEquiv :
    ((scalarExtension (G := G) f).obj (trivial R G R)) ≃ₗ[S] S := by
  letI : Algebra R S := f.toAlgebra
  change (S ⊗[R] R) ≃ₗ[S] S
  exact ((Module.Basis.singleton Unit R).baseChange S).repr.trans
    (Module.Basis.singleton Unit S).repr.symm

/-- Scalar extension of the trivial scalar-ring representation is the trivial target-ring representation. -/
def scalarExtensionTrivialIso :
    (scalarExtension (G := G) f).obj (trivial R G R) ≅ trivial S G S where
  hom := Rep.ofHom {
    __ := (trivialScalarEquiv (G := G) f).toLinearMap
    isIntertwining' g := by
      rw [Representation.isTrivial_def, Representation.isTrivial_def]
      simp }
  inv := Rep.ofHom {
    __ := (trivialScalarEquiv (G := G) f).symm.toLinearMap
    isIntertwining' g := by
      rw [Representation.isTrivial_def, Representation.isTrivial_def]
      simp }
  hom_inv_id := by
    ext x
    exact (trivialScalarEquiv (G := G) f).symm_apply_apply x
  inv_hom_id := by
    ext x
    exact (trivialScalarEquiv (G := G) f).apply_symm_apply x

/-- The trivial-source comparison sends the tensor of the scalar generator to its scalar image. -/
theorem scalarExtensionTrivialIso_hom_one_tmul (r : R) :
    letI : Algebra R S := f.toAlgebra
    (scalarExtensionTrivialIso (G := G) f).hom.hom ((1 : S) ⊗ₜ[R] r) = f r := by
  letI : Algebra R S := f.toAlgebra
  change (Module.Basis.singleton Unit S).repr.symm
      (((Module.Basis.singleton Unit R).baseChange S).repr ((1 : S) ⊗ₜ[R] r)) = f r
  apply (Module.Basis.singleton Unit S).repr.injective
  simp only [LinearEquiv.apply_symm_apply]
  ext i
  simp [Module.Basis.baseChange_repr_tmul, Module.Basis.singleton, Algebra.smul_def]

end Rep
