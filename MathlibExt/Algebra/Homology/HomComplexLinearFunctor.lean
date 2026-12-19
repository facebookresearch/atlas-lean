/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexCocycleFunctor
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Linear functor maps of native Hom complexes

An additive linear functor induces an actual morphism of the native
`linearHomComplex` complexes. Its restriction to cocycles commutes with
their native kernel inclusions. The coefficient categories share a
morphism universe, so both Hom complexes take values in `ModuleCat R`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u u' u'' v w

open CategoryTheory

namespace CochainComplex

variable (R : Type w) [Ring R]
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear R V]
  {W : Type u'} [Category.{v} W] [Preadditive W] [Linear R W]
  {C A : CochainComplex V ℤ} (Φ : V ⥤ W) [Φ.Additive] [Φ.Linear R]

namespace HomComplex.Cochain

/-- The native functor map is linear on each homogeneous cochain module. -/
def mapFunctorLinear (n : ℤ) : Cochain C A n →ₗ[R]
    Cochain ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) n where
  toFun f := f.map Φ
  map_add' f g := Cochain.map_add f g Φ
  map_smul' r f := by
    apply Cochain.ext
    intro p q hpq
    simp only [Cochain.map_v, Cochain.smul_v, Functor.map_smul]

/-- The linear map retains the original native cochain functor map. -/
@[simp]
theorem mapFunctorLinear_apply (n : ℤ) (f : Cochain C A n) :
    mapFunctorLinear R Φ n f = f.map Φ := rfl

end HomComplex.Cochain

namespace HomComplex.Cocycle

/-- The additive functor map of cocycles is linear for a linear functor. -/
def mapFunctorLinear (n : ℤ) : Cocycle C A n →ₗ[R]
    Cocycle ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) n where
  toFun := mapFunctor Φ
  map_add' z z' := (mapFunctor Φ).map_add z z'
  map_smul' r z := by
    apply Cocycle.ext
    change ((r • (z : Cochain C A n)).map Φ) =
      r • (z : Cochain C A n).map Φ
    exact (Cochain.mapFunctorLinear R Φ n).map_smul r (z : Cochain C A n)

/-- The linear cocycle map has the same underlying native mapped cochain. -/
@[simp]
theorem mapFunctorLinear_coe (n : ℤ) (z : Cocycle C A n) :
    (mapFunctorLinear R Φ n z : Cochain
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) n) =
        (z : Cochain C A n).map Φ := rfl

end HomComplex.Cocycle

/-- The native differential map law constructs the linear Hom-complex morphism. -/
def linearHomComplexMapFunctor : linearHomComplex R C A ⟶
    linearHomComplex R
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) where
  f n := ModuleCat.ofHom (HomComplex.Cochain.mapFunctorLinear R Φ n)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change HomComplex.δ i j (f.map Φ) = (HomComplex.δ i j f).map Φ
    exact HomComplex.δ_map i j f Φ

/-- Each component is exactly the native functor map on cochains. -/
@[simp]
theorem linearHomComplexMapFunctor_f_apply (n : ℤ)
    (f : HomComplex.Cochain C A n) :
    (linearHomComplexMapFunctor R Φ).f n f = f.map Φ := rfl

/-- The actual cocycle kernel inclusions commute with the Hom-complex map. -/
theorem linearHomComplexMapFunctor_cocycle_ι (n : ℤ) :
    ModuleCat.ofHom (HomComplex.Cocycle.toCochainLinearMap R C A n) ≫
      (linearHomComplexMapFunctor R Φ).f n =
        ModuleCat.ofHom (HomComplex.Cocycle.mapFunctorLinear R Φ n) ≫
          ModuleCat.ofHom (HomComplex.Cocycle.toCochainLinearMap R
            ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
            ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) n) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- Reading a mapped zero-cocycle gives the mapped original complex morphism. -/
theorem linearHomComplexMapFunctor_zeroCocycle (f : C ⟶ A) :
    HomComplex.Cocycle.homOf
      (HomComplex.Cocycle.mapFunctorLinear R Φ 0 (HomComplex.Cocycle.ofHom f)) =
        (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f := by
  change HomComplex.Cocycle.homOf
    (HomComplex.Cocycle.mapFunctor Φ (HomComplex.Cocycle.ofHom f)) = _
  rw [HomComplex.Cocycle.mapFunctor_ofHom, HomComplex.Cocycle.homOf_ofHom_eq_self]

/-- The identity functor induces the identity on the actual native Hom complex. -/
@[simp]
theorem linearHomComplexMapFunctor_id :
    linearHomComplexMapFunctor R (𝟭 V) (C := C) (A := A) =
      𝟙 (linearHomComplex R C A) := by
  apply HomologicalComplex.hom_f_injective
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply HomComplex.Cochain.ext
  intro p q hpq
  rfl

variable {U : Type u''} [Category.{v} U] [Preadditive U] [Linear R U]
  (Ψ : W ⥤ U) [Ψ.Additive] [Ψ.Linear R]

/-- Composition of functors induces composition of the actual Hom-complex maps. -/
theorem linearHomComplexMapFunctor_comp :
    linearHomComplexMapFunctor R (Φ ⋙ Ψ) (C := C) (A := A) =
      linearHomComplexMapFunctor R Φ ≫
        linearHomComplexMapFunctor R Ψ
          (C := (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
          (A := (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) := by
  apply HomologicalComplex.hom_f_injective
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply HomComplex.Cochain.ext
  intro p q hpq
  rfl

end CochainComplex
