/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexCochainFunctor

/-!
# Functor maps of native Hom-complex cocycles

An additive functor maps native homogeneous cocycles by applying its
morphism map to each component. This construction preserves composition
and agrees, in degree zero, with the native map of cochain complexes.
Faithfulness gives injectivity through the underlying cochain reader.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v'

open CategoryTheory

namespace CochainComplex.HomComplex.Cocycle

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {W : Type u'} [Category.{v'} W] [Preadditive W]
  {C C' A B : CochainComplex V ℤ} {n : ℤ}
  (Φ : V ⥤ W) [Φ.Additive]

/-- The native functor map restricts to an additive map on cocycles. -/
def mapFunctor : Cocycle C A n →+
    Cocycle ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) n where
  toFun z := Cocycle.mk ((z : Cochain C A n).map Φ) (n + 1) rfl (by
    rw [HomComplex.δ_map, Cocycle.δ_eq_zero, Cochain.map_zero])
  map_zero' := by
    apply Cocycle.ext
    change (0 : Cochain C A n).map Φ = 0
    exact Cochain.map_zero C A n Φ
  map_add' z z' := by
    apply Cocycle.ext
    change ((z : Cochain C A n) + (z' : Cochain C A n)).map Φ =
      (z : Cochain C A n).map Φ + (z' : Cochain C A n).map Φ
    exact Cochain.map_add _ _ Φ

/-- Mapping a cocycle retains the native mapped cochain as its inclusion. -/
@[simp]
theorem mapFunctor_coe (z : Cocycle C A n) :
    (mapFunctor Φ z : Cochain
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) n) =
        (z : Cochain C A n).map Φ := rfl

/-- A faithful additive functor is injective on native cocycles. -/
theorem mapFunctor_injective [Φ.Faithful] :
    Function.Injective (mapFunctor Φ : Cocycle C A n → _) := by
  intro z z' h
  apply Cocycle.ext
  apply Cochain.mapFunctor_injective Φ
  exact congrArg (fun x => (x : Cochain
    ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
    ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) n)) h

/-- Mapping the cocycle of a complex morphism agrees with mapping that morphism. -/
@[simp]
theorem mapFunctor_ofHom (f : C ⟶ A) :
    mapFunctor Φ (Cocycle.ofHom f) =
      Cocycle.ofHom ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  apply Cocycle.ext
  change (Cochain.ofHom f).map Φ =
    Cochain.ofHom ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
  exact Cochain.map_ofHom f Φ

/-- The complex morphism read from a mapped zero-cocycle is the mapped original. -/
@[simp]
theorem homOf_mapFunctor (z : Cocycle C A 0) :
    Cocycle.homOf (mapFunctor Φ z) =
      (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (Cocycle.homOf z) := by
  apply HomologicalComplex.hom_f_injective
  funext p
  rfl

/-- Mapping commutes with precomposition by an actual complex morphism. -/
@[simp]
theorem mapFunctor_precomp (z : Cocycle C A n) (ψ : C' ⟶ C) :
    mapFunctor Φ (z.precomp ψ) =
      (mapFunctor Φ z).precomp
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ) := by
  apply Cocycle.ext
  change ((Cochain.ofHom ψ).comp (z : Cochain C A n) (zero_add n)).map Φ =
    (Cochain.ofHom ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ)).comp
      ((z : Cochain C A n).map Φ) (zero_add n)
  rw [Cochain.map_comp, Cochain.map_ofHom]

/-- Mapping commutes with postcomposition by an actual complex morphism. -/
@[simp]
theorem mapFunctor_postcomp (z : Cocycle C A n) (φ : A ⟶ B) :
    mapFunctor Φ (z.postcomp φ) =
      (mapFunctor Φ z).postcomp
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  apply Cocycle.ext
  change ((z : Cochain C A n).comp (Cochain.ofHom φ) (add_zero n)).map Φ =
    ((z : Cochain C A n).map Φ).comp
      (Cochain.ofHom ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map φ))
      (add_zero n)
  rw [Cochain.map_comp, Cochain.map_ofHom]

/-- Mapping preserves the native composition of cocycles in arbitrary degrees. -/
@[simp]
theorem mapFunctor_comp {a b c : ℤ} (z : Cocycle C A a) (z' : Cocycle A B b)
    (hab : a + b = c) :
    mapFunctor Φ (z.comp z' hab) =
      (mapFunctor Φ z).comp (mapFunctor Φ z') hab := by
  apply Cocycle.ext
  change ((z : Cochain C A a).comp (z' : Cochain A B b) hab).map Φ =
    ((z : Cochain C A a).map Φ).comp ((z' : Cochain A B b).map Φ) hab
  exact Cochain.map_comp _ _ hab Φ

/-- Both original endpoints are retained by the native cocycle transport square. -/
theorem mapFunctor_sourceTargetMap (z : Cocycle C A n) (ψ : C' ⟶ C)
    (φ : A ⟶ B) :
    mapFunctor Φ ((z.precomp ψ).postcomp φ) =
      ((mapFunctor Φ z).precomp
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ)).postcomp
          ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  rw [mapFunctor_postcomp, mapFunctor_precomp]

end CochainComplex.HomComplex.Cocycle
