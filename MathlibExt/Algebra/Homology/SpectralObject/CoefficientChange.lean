/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.SpectralObjectMap
public import MathlibExt.Algebra.Homology.SpectralObject.Functor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exact change of coefficients for spectral objects

Let U : C → D be a functor between abelian categories which preserves zero morphisms,
kernels and cokernels. Applying U to the interval objects and connecting morphisms of a
spectral object preserves its three exact sequences. Thus U induces a functor on spectral
objects through the general core in `SpectralObject.Functor`. This file packages
its functor and coefficient-comparison APIs. A natural transformation between such
coefficient functors induces a natural
transformation of the resulting spectral-object functors, without an additional boundary
compatibility premise. The coefficient categories and indexing category have independent
object and morphism universes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uD vD uE vE uI vI

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} [Category.{vI} ι]

/-- Let U preserve zero morphisms, kernels and cokernels between abelian categories.
For three composable index arrows and three consecutive degrees, the E object of the
coefficient-changed spectral object is canonically isomorphic to U of the original E
object. The comparison is the homology comparison of the two-boundary short complex. -/
def mapFunctorEIso (X : SpectralObject C ι) (U : C ⥤ D)
    [U.PreservesZeroMorphisms] [U.PreservesHomology]
    {i j k l : ι} (f₁ : i ⟶ j) (f₂ : j ⟶ k) (f₃ : k ⟶ l)
    (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    (X.mapFunctor U).E f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ≅
      U.obj (X.E f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) :=
  (X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).mapHomologyIso U

/-- The E-object coefficient comparison is natural in an actual spectral-object map.
The square is the homology-comparison square of its three interval components. -/
@[reassoc]
theorem Hom.mapFunctorEIso_hom_naturality {X Y : SpectralObject C ι}
    (φ : X ⟶ Y) (U : C ⥤ D) [U.PreservesZeroMorphisms] [U.PreservesHomology]
    {i j k l : ι} (f₁ : i ⟶ j) (f₂ : j ⟶ k) (f₃ : k ⟶ l)
    (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    (φ.mapFunctor U).EMap f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ≫
        (mapFunctorEIso Y U f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).hom =
      (mapFunctorEIso X U f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).hom ≫
        U.map (φ.EMap f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) := by
  exact ShortComplex.mapHomologyIso_hom_naturality
    (φ.shortComplexMap f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) U

/-- The inverse E-object comparisons obey the same naturality square, directed from
U of an original E object to the coefficient-changed E object. -/
@[reassoc]
theorem Hom.mapFunctorEIso_inv_naturality {X Y : SpectralObject C ι}
    (φ : X ⟶ Y) (U : C ⥤ D) [U.PreservesZeroMorphisms] [U.PreservesHomology]
    {i j k l : ι} (f₁ : i ⟶ j) (f₂ : j ⟶ k) (f₃ : k ⟶ l)
    (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    U.map (φ.EMap f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) ≫
        (mapFunctorEIso Y U f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).inv =
      (mapFunctorEIso X U f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).inv ≫
        (φ.mapFunctor U).EMap f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ := by
  exact ShortComplex.mapHomologyIso_inv_naturality
    (φ.shortComplexMap f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) U

end CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- A coefficient functor preserving zero morphisms, kernels and cokernels induces a
functor on spectral objects indexed by any category ι. -/
def coefficientChangeSpectralObject (U : C ⥤ D) [U.PreservesZeroMorphisms] [U.PreservesHomology]
    (ι : Type uI) [Category.{vI} ι] :
    Abelian.SpectralObject C ι ⥤ Abelian.SpectralObject D ι where
  obj X := X.mapFunctor U
  map φ := φ.mapFunctor U
  map_id X := Abelian.SpectralObject.Hom.mapFunctor_id X U
  map_comp φ ψ := Abelian.SpectralObject.Hom.mapFunctor_comp φ ψ U

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {U V W : C ⥤ D}
  [U.PreservesZeroMorphisms] [U.PreservesHomology]
  [V.PreservesZeroMorphisms] [V.PreservesHomology]
  [W.PreservesZeroMorphisms] [W.PreservesHomology]

/-- A natural transformation of exact coefficient functors induces a natural
transformation on spectral objects. Its boundary square is the naturality square of
the original coefficient transformation at the connecting morphism. -/
def mapSpectralObject (γ : U ⟶ V) (ι : Type uI) [Category.{vI} ι] :
    U.coefficientChangeSpectralObject ι ⟶ V.coefficientChangeSpectralObject ι where
  app X :=
    { hom n := Functor.whiskerLeft (X.H n) γ
      comm := by
        intro n₀ n₁ hn i j k f g
        change U.map (X.δ f g n₀ n₁ hn) ≫ γ.app ((X.H n₁).obj (mk₁ f)) =
          γ.app ((X.H n₀).obj (mk₁ g)) ≫ V.map (X.δ f g n₀ n₁ hn)
        exact γ.naturality _ }
  naturality := by
    intro X Y φ
    apply Abelian.SpectralObject.Hom.ext
    funext n
    ext S
    change U.map ((φ.hom n).app S) ≫ γ.app ((Y.H n).obj S) =
      γ.app ((X.H n).obj S) ≫ V.map ((φ.hom n).app S)
    exact γ.naturality _

/-- The interval component induced by a coefficient transformation is its component
at the original interval cohomology object. -/
@[simp]
theorem mapSpectralObject_app_hom_app (γ : U ⟶ V) (ι : Type uI) [Category.{vI} ι]
    (X : Abelian.SpectralObject C ι) (n : ℤ) (S : ComposableArrows ι 1) :
    (((γ.mapSpectralObject ι).app X).hom n).app S = γ.app ((X.H n).obj S) := rfl

/-- Identity coefficient transformations induce identity transformations of spectral objects. -/
@[simp]
theorem mapSpectralObject_id (U : C ⥤ D) [U.PreservesZeroMorphisms] [U.PreservesHomology]
    (ι : Type uI) [Category.{vI} ι] :
    NatTrans.mapSpectralObject (𝟙 U) ι = 𝟙 (U.coefficientChangeSpectralObject ι) := by
  apply NatTrans.ext
  funext X
  apply Abelian.SpectralObject.Hom.ext
  funext n
  ext S
  rfl

/-- Composition of coefficient transformations induces the corresponding composition
of transformations of spectral-object functors. -/
@[simp]
theorem mapSpectralObject_comp (γ : U ⟶ V) (η : V ⟶ W)
    (ι : Type uI) [Category.{vI} ι] :
    (γ ≫ η).mapSpectralObject ι = γ.mapSpectralObject ι ≫ η.mapSpectralObject ι := by
  apply NatTrans.ext
  funext X
  apply Abelian.SpectralObject.Hom.ext
  funext n
  ext S
  rfl

/-- For a natural transformation γ between kernel- and cokernel-preserving coefficient
functors, the actual induced E-object map is γ at the original E object, conjugated by
the two homology comparisons. The interval components are the components of γ. -/
theorem mapSpectralObject_EMap (γ : U ⟶ V) (ι : Type uI) [Category.{vI} ι]
    (X : Abelian.SpectralObject C ι)
    {i j k l : ι} (f₁ : i ⟶ j) (f₂ : j ⟶ k) (f₃ : k ⟶ l)
    (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    ((γ.mapSpectralObject ι).app X).EMap f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ =
      (Abelian.SpectralObject.mapFunctorEIso X U f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).hom ≫
        γ.app (X.E f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) ≫
          (Abelian.SpectralObject.mapFunctorEIso X V f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).inv := by
  exact ShortComplex.homologyMap_mapNatTrans
    (S := X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) (F := U) (G := V) γ

end CategoryTheory.NatTrans

namespace CategoryTheory.NatIso

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {U V : C ⥤ D}
  [U.PreservesZeroMorphisms] [U.PreservesHomology]
  [V.PreservesZeroMorphisms] [V.PreservesHomology]

/-- Naturally isomorphic exact coefficient functors induce naturally isomorphic
functors on spectral objects. The inverse uses the actual inverse coefficient transformation. -/
def mapSpectralObject (e : U ≅ V) (ι : Type uI) [Category.{vI} ι] :
    U.coefficientChangeSpectralObject ι ≅ V.coefficientChangeSpectralObject ι where
  hom := e.hom.mapSpectralObject ι
  inv := e.inv.mapSpectralObject ι
  hom_inv_id := by
    exact (NatTrans.mapSpectralObject_comp e.hom e.inv ι).symm.trans
      ((congrArg (fun τ => NatTrans.mapSpectralObject τ ι) e.hom_inv_id).trans
        (NatTrans.mapSpectralObject_id U ι))
  inv_hom_id := by
    exact (NatTrans.mapSpectralObject_comp e.inv e.hom ι).symm.trans
      ((congrArg (fun τ => NatTrans.mapSpectralObject τ ι) e.inv_hom_id).trans
        (NatTrans.mapSpectralObject_id V ι))

end CategoryTheory.NatIso

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- Changing coefficients by the identity functor gives a spectral object naturally
isomorphic to the original one. The interval components are the functor right unitors. -/
def mapSpectralObjectIdIso (C : Type uC) [Category.{vC} C] [Abelian C]
    (ι : Type uI) [Category.{vI} ι] :
    (𝟭 C).coefficientChangeSpectralObject ι ≅ 𝟭 (Abelian.SpectralObject C ι) :=
  NatIso.ofComponents (fun X =>
    { hom :=
        { hom n := (Functor.rightUnitor (X.H n)).hom
          comm := by
            intro n₀ n₁ hn i j k f g
            change X.δ f g n₀ n₁ hn ≫ 𝟙 _ = 𝟙 _ ≫ X.δ f g n₀ n₁ hn
            rw [Category.comp_id, Category.id_comp] }
      inv :=
        { hom n := (Functor.rightUnitor (X.H n)).inv
          comm := by
            intro n₀ n₁ hn i j k f g
            change X.δ f g n₀ n₁ hn ≫ 𝟙 _ = 𝟙 _ ≫ X.δ f g n₀ n₁ hn
            rw [Category.comp_id, Category.id_comp] }
      hom_inv_id := by
        apply Abelian.SpectralObject.Hom.ext
        funext n
        exact (Functor.rightUnitor (X.H n)).hom_inv_id
      inv_hom_id := by
        apply Abelian.SpectralObject.Hom.ext
        funext n
        exact (Functor.rightUnitor (X.H n)).inv_hom_id }) (by
    intro X Y φ
    apply Abelian.SpectralObject.Hom.ext
    funext n
    ext S
    change (φ.hom n).app S ≫ 𝟙 _ = 𝟙 _ ≫ (φ.hom n).app S
    rw [Category.comp_id, Category.id_comp])

/-- Additive homology-preserving coefficient functors compose with the same property.
The proof uses the native finite-limit and finite-colimit consequences of homology
preservation, without adding hypotheses to either coefficient functor. -/
instance coefficientComposite_preservesHomology (U : C ⥤ D)
    [U.Additive] [U.PreservesHomology] (V : D ⥤ E) [V.Additive] [V.PreservesHomology] :
    (U ⋙ V).PreservesHomology := by
  let : PreservesFiniteLimits U := Functor.preservesFiniteLimits_of_preservesHomology U
  let : PreservesFiniteColimits U := Functor.preservesFiniteColimits_of_preservesHomology U
  let : PreservesFiniteLimits V := Functor.preservesFiniteLimits_of_preservesHomology V
  let : PreservesFiniteColimits V := Functor.preservesFiniteColimits_of_preservesHomology V
  infer_instance

/-- For additive homology-preserving coefficient functors U : C → D and V : D → E,
changing coefficients by U followed by V is naturally isomorphic to changing them by
their composite. The interval components are the functor associators, and the boundary
maps in both descriptions are V(U(δ)). -/
def mapSpectralObjectCompIso (U : C ⥤ D) [U.Additive] [U.PreservesHomology]
    (V : D ⥤ E) [V.Additive] [V.PreservesHomology]
    (ι : Type uI) [Category.{vI} ι] :
    (U ⋙ V).coefficientChangeSpectralObject ι ≅
      U.coefficientChangeSpectralObject ι ⋙ V.coefficientChangeSpectralObject ι := by
  letI : (U ⋙ V).PreservesHomology := coefficientComposite_preservesHomology U V
  exact NatIso.ofComponents (fun X =>
      { hom :=
          { hom n := (Functor.associator (X.H n) U V).inv
            comm := by
              intro n₀ n₁ hn i j k f g
              change V.map (U.map (X.δ f g n₀ n₁ hn)) ≫ 𝟙 _ =
                𝟙 _ ≫ V.map (U.map (X.δ f g n₀ n₁ hn))
              rw [Category.comp_id, Category.id_comp] }
        inv :=
          { hom n := (Functor.associator (X.H n) U V).hom
            comm := by
              intro n₀ n₁ hn i j k f g
              change V.map (U.map (X.δ f g n₀ n₁ hn)) ≫ 𝟙 _ =
                𝟙 _ ≫ V.map (U.map (X.δ f g n₀ n₁ hn))
              rw [Category.comp_id, Category.id_comp] }
        hom_inv_id := by
          apply Abelian.SpectralObject.Hom.ext
          funext n
          exact (Functor.associator (X.H n) U V).inv_hom_id
        inv_hom_id := by
          apply Abelian.SpectralObject.Hom.ext
          funext n
          exact (Functor.associator (X.H n) U V).hom_inv_id }) (by
      intro X Y φ
      apply Abelian.SpectralObject.Hom.ext
      funext n
      ext S
      change V.map (U.map ((φ.hom n).app S)) ≫ 𝟙 _ =
        𝟙 _ ≫ V.map (U.map ((φ.hom n).app S))
      rw [Category.comp_id, Category.id_comp])

end CategoryTheory.Functor
