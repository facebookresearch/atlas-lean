/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
public import Mathlib.CategoryTheory.Yoneda

/-!
# The presheaf of compatible wide higher-tuple selections

Restriction precomposes the common base and each selected cone point by the stage map.
The supplied total wide tuple cone represents this presheaf via the original stagewise
family equivalences. The common base is retained even if there are no pieces.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w x

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

section Restriction

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type x} {B : CommRingObjCat C} {A : I → CommRingObjCat C}
  {f : ∀ i, A i ⟶ B} {k n : ℕ}
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A i).X)]
  [∀ i, HasTupleEqualizer[(A i).X,k,n]]
  {blocks : K → Set I}
  {piece : ∀ a, WidePullbackCone (fun i : blocks a ↦ map k n (f i))}
  {overlap : ∀ a b, WidePullbackCone (fun i : (blocks a ∩ blocks b : Set I) ↦ map k n (f i))}
  {ho : ∀ a b, IsLimit (overlap a b)}

local notation "Data[" T "]" => WideTupleFactorFamilyData f k n blocks piece overlap ho T

/-- Restrict both the common base and the actual selected points along a stage morphism. -/
@[expose]
def WideTupleFactorFamilyData.precomp {T U : C} (z : Data[T]) (g : U ⟶ T) : Data[U] where
  base := g ≫ z.base
  point a := g ≫ z.point a
  point_base a := by rw [Category.assoc, z.point_base]
  point_overlap a b := by rw [Category.assoc, Category.assoc, z.point_overlap]

variable (f k n blocks piece overlap ho)

/-- The presheaf of a common base and selected points that agree on each native intersection. -/
@[expose]
def wideTupleFactorFamilyPresheaf : Cᵒᵖ ⥤ Type (max v x) where
  obj T := Data[unop T]
  map g := ↾fun z ↦ z.precomp g.unop
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro z
    apply WideTupleFactorFamilyData.ext
    · exact Category.id_comp _
    · exact funext fun _ ↦ Category.id_comp _
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro z
    apply WideTupleFactorFamilyData.ext
    · exact Category.assoc _ _ _
    · exact funext fun _ ↦ Category.assoc _ _ _

end Restriction

section Representation

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type v} {B : CommRingObjCat C} {A : I → CommRingObjCat C}
  (f : ∀ i, A i ⟶ B) (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A i).X)]
  [∀ i, HasTupleEqualizer[(A i).X,k,n]]
  (blocks : K → Set I)
  (piece : ∀ a, WidePullbackCone (fun i : blocks a ↦ map k n (f i)))
  (overlap : ∀ a b, WidePullbackCone (fun i : (blocks a ∩ blocks b : Set I) ↦ map k n (f i)))
  (ho : ∀ a b, IsLimit (overlap a b))
  (cover : ∀ i : I, ∃ a, i ∈ blocks a)
  (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)
  (hp : ∀ a, IsLimit (piece a))

local notation "stageEquiv" => widePullbackTupleFactorFamilyEquiv f k n blocks piece overlap ho
  cover s hs hp
local notation "presheaf" => wideTupleFactorFamilyPresheaf f k n blocks piece overlap ho

private theorem stageEquiv_base {T : C} (z : T ⟶ s.pt) : (stageEquiv z).base = z ≫ s.base := by
  have h := widePullbackTupleFactorFamilyEquiv_symm_base f k n blocks piece overlap ho
    cover s hs hp (stageEquiv z)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- For a hom-universe-sized family of blocks the native Yoneda presheaf of the total
cone point is naturally isomorphic to the presheaf of compatible selections. Its components
are precisely the supplied stagewise equivalences and their inverses. -/
@[expose]
def wideTupleFactorFamilyYonedaIso : yoneda.obj s.pt ≅ presheaf :=
  NatIso.ofComponents (fun T ↦
    { hom := ↾fun (x : unop T ⟶ s.pt) ↦ stageEquiv x
      inv := ↾fun x ↦ (stageEquiv : (unop T ⟶ s.pt) ≃ _).symm x
      hom_inv_id := ConcreteCategory.hom_ext _ _ fun x ↦ Equiv.symm_apply_apply _ x
      inv_hom_id := ConcreteCategory.hom_ext _ _ fun x ↦ Equiv.apply_symm_apply _ x }) (by
    intro T U g
    apply ConcreteCategory.hom_ext
    intro z
    change stageEquiv (g.unop ≫ z) = (stageEquiv z).precomp g.unop
    apply WideTupleFactorFamilyData.ext
    · change (stageEquiv (g.unop ≫ z)).base = g.unop ≫ (stageEquiv z).base
      rw [stageEquiv_base, stageEquiv_base, Category.assoc]
    · funext a
      change (stageEquiv (g.unop ≫ z)).point a = g.unop ≫ (stageEquiv z).point a
      rw [widePullbackTupleFactorFamilyEquiv_point, widePullbackTupleFactorFamilyEquiv_point,
        Category.assoc])

end Representation

end CategoryTheory.higherInfinitesimalsTuple
