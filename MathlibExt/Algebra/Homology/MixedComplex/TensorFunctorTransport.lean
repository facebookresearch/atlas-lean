/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.MapFunctor
public import MathlibExt.Algebra.Homology.MixedComplex.TensorMonoidal
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Lax tensor comparison for additive functors on mixed complexes

The degree comparison is descended from the original lax tensor maps
and the native tensor summands. The original chain and B squares follow
from lax tensor naturality, including the integral Koszul sign.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex
open Functor.LaxMonoidal

namespace MixedComplex

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
  [HasZeroObject C] [HasZeroObject D]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  [(curriedTensor D).Additive] [∀ X : D, ((curriedTensor D).obj X).Additive]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]

section NativeDegrees

variable (K L : ChainComplex C ℕ)
  [HomologicalComplex.HasTensor K L]
  [HomologicalComplex.HasTensor ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj L)]

/-- The actual native tensor degree comparison. No coproduct-preservation
or inverse-comparison assumption is needed for the lax direction. -/
def tensorMapDegree (n : ℕ) :
    (HomologicalComplex.tensorObj
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj L)).X n ⟶
        F.obj ((HomologicalComplex.tensorObj K L).X n) :=
  HomologicalComplex.mapBifunctorDesc
    (fun p q h => μ F (K.X p) (L.X q) ≫
      F.map (HomologicalComplex.ιTensorObj K L p q n h))

/-- Characterization on every original native tensor summand. -/
@[reassoc]
theorem ι_tensorMapDegree (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj L) p q n h ≫
        tensorMapDegree F K L n =
      μ F (K.X p) (L.X q) ≫ F.map (HomologicalComplex.ιTensorObj K L p q n h) :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

/-- Compatibility with the first native tensor differential. -/
theorem tensorMapDegree_D₁ (n n' : ℕ) :
    tensorMapDegree F K L n ≫ F.map (HomologicalComplex.mapBifunctor.D₁ K L
      (curriedTensor C) (ComplexShape.down ℕ) n n') =
      HomologicalComplex.mapBifunctor.D₁
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj L)
        (curriedTensor D) (ComplexShape.down ℕ) n n' ≫ tensorMapDegree F K L n' := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [ι_tensorMapDegree_assoc, HomologicalComplex.mapBifunctor.ι_D₁_assoc]
  rw [← F.map_comp, HomologicalComplex.mapBifunctor.ι_D₁]
  by_cases hp : (ComplexShape.down ℕ).Rel p ((ComplexShape.down ℕ).next p)
  · rw [HomologicalComplex.mapBifunctor.d₁_eq' _ _ _ _ hp,
      HomologicalComplex.mapBifunctor.d₁_eq' _ _ _ _ hp]
    simp only [Functor.map_units_smul, Linear.comp_units_smul, Linear.units_smul_comp,
      Functor.map_comp, Category.assoc]
    by_cases hn : (ComplexShape.down ℕ).next p + q = n'
    · rw [HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ hn,
        HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ hn,
        ι_tensorMapDegree]
      rw [Functor.LaxMonoidal.μ_natural_left_assoc]
    · rw [HomologicalComplex.ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ hn,
        HomologicalComplex.ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ hn]
      simp
  · rw [HomologicalComplex.mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ hp,
      HomologicalComplex.mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ hp]
    simp

/-- Compatibility with the signed second native tensor differential. -/
theorem tensorMapDegree_D₂ (n n' : ℕ) :
    tensorMapDegree F K L n ≫ F.map (HomologicalComplex.mapBifunctor.D₂ K L
      (curriedTensor C) (ComplexShape.down ℕ) n n') =
      HomologicalComplex.mapBifunctor.D₂
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj L)
        (curriedTensor D) (ComplexShape.down ℕ) n n' ≫ tensorMapDegree F K L n' := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [ι_tensorMapDegree_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
  rw [← F.map_comp, HomologicalComplex.mapBifunctor.ι_D₂]
  by_cases hq : (ComplexShape.down ℕ).Rel q ((ComplexShape.down ℕ).next q)
  · rw [HomologicalComplex.mapBifunctor.d₂_eq' _ _ _ _ _ hq,
      HomologicalComplex.mapBifunctor.d₂_eq' _ _ _ _ _ hq]
    simp only [Functor.map_units_smul, Linear.comp_units_smul, Linear.units_smul_comp,
      Functor.map_comp, Category.assoc]
    by_cases hn : p + (ComplexShape.down ℕ).next q = n'
    · rw [HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ hn,
        HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ hn,
        ι_tensorMapDegree]
      rw [Functor.LaxMonoidal.μ_natural_right_assoc]
    · rw [HomologicalComplex.ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ hn,
        HomologicalComplex.ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ hn]
      simp
  · rw [HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ hq,
      HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ hq]
    simp

/-- The comparison is an actual native chain map, obtained by summing the
two independently proved differential squares. -/
def tensorMapChain :
    HomologicalComplex.tensorObj
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj L) ⟶
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (HomologicalComplex.tensorObj K L) where
  f := tensorMapDegree F K L
  comm' n n' h := by
    change tensorMapDegree F K L n ≫ F.map ((HomologicalComplex.tensorObj K L).d n n') = _
    rw [HomologicalComplex.mapBifunctor.d_eq, F.map_add, comp_add,
      HomologicalComplex.mapBifunctor.d_eq, add_comp, tensorMapDegree_D₁, tensorMapDegree_D₂]

@[simp] theorem tensorMapChain_f (n : ℕ) : (tensorMapChain F K L).f n = tensorMapDegree F K L n := rfl

end NativeDegrees

section MixedMaps

variable (M N : MixedComplex C)
  [HomologicalComplex.HasTensor M.underlying N.underlying]
  [HomologicalComplex.HasTensor (F.mapMixedComplexObj M).underlying (F.mapMixedComplexObj N).underlying]

/-- The tensor comparison commutes with the actual mapped mixed operators,
including the same native integral-unit sign. -/
theorem tensorMapDegree_B (n : ℕ) :
    tensorMapDegree F M.underlying N.underlying n ≫ F.map ((tensorObj M N).B n) =
      (tensorObj (F.mapMixedComplexObj M) (F.mapMixedComplexObj N)).B n ≫
        tensorMapDegree F M.underlying N.underlying (n + 1) := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [ι_tensorMapDegree_assoc, ← F.map_comp, tensorObj_B_ι,
    tensorObj_B_ι_assoc]
  simp only [F.map_add, F.map_comp, Functor.map_units_smul, comp_add, add_comp,
    Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc,
    Functor.mapMixedComplexObj_B, ι_tensorMapDegree]
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc]

/-- The actual lax tensor morphism on mixed complexes. -/
def tensorMap : tensorObj (F.mapMixedComplexObj M) (F.mapMixedComplexObj N) ⟶
    F.mapMixedComplexObj (tensorObj M N) where
  underlying := tensorMapChain F M.underlying N.underlying
  comm_B' := tensorMapDegree_B F M N

@[simp] theorem tensorMap_underlying :
    (tensorMap F M N).underlying = tensorMapChain F M.underlying N.underlying := rfl

/-- The original scalar/category tensor map is preserved on every degree pair. -/
@[reassoc] theorem ι_tensorMap (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (F.mapMixedComplexObj M).underlying
      (F.mapMixedComplexObj N).underlying p q n h ≫ (tensorMap F M N).underlying.f n =
      μ F (M.underlying.X p) (N.underlying.X q) ≫
        F.map (HomologicalComplex.ιTensorObj M.underlying N.underlying p q n h) :=
  ι_tensorMapDegree F M.underlying N.underlying p q n h

end MixedMaps

section Naturality

variable {M M' N N' : MixedComplex C}
  [HomologicalComplex.HasTensor M.underlying N.underlying]
  [HomologicalComplex.HasTensor M'.underlying N'.underlying]
  [HomologicalComplex.HasTensor (F.mapMixedComplexObj M).underlying (F.mapMixedComplexObj N).underlying]
  [HomologicalComplex.HasTensor (F.mapMixedComplexObj M').underlying (F.mapMixedComplexObj N').underlying]

/-- Naturality uses the actual native lax tensor naturality square. -/
@[reassoc] theorem tensorMap_naturality (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom (F.mapMixedComplexMap f) (F.mapMixedComplexMap g) ≫ tensorMap F M' N' =
      tensorMap F M N ≫ F.mapMixedComplexMap (tensorHom f g) := by
  apply MixedComplex.hom_ext
  ext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [comp_underlying, HomologicalComplex.comp_f, tensorHom_underlying,
    tensorMap_underlying, tensorMapChain_f, nativeTensorHom_ι_assoc, ι_tensorMapDegree,
    ι_tensorMapDegree_assoc, Functor.mapMixedComplexMap_underlying, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_assoc, ← F.map_comp, nativeTensorHom_ι]

end Naturality

end MixedComplex
