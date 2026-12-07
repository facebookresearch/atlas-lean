/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorRefinement
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorRefinement

/-! # Composing restrictions of wide higher-tuple factor families -/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w x y z

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type x} {J : Type y} {L : Type z} {T : C} {B : CommRingObjCat C}
  {A : I → CommRingObjCat C} (f : ∀ i, A i ⟶ B) (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A i).X)]
  [∀ i, HasTupleEqualizer[(A i).X,k,n]]
  (old : K → Set I) (mid : J → Set I) (fine : L → Set I)
  (parent : J → K) (child : L → J)
  (sub : ∀ j, mid j ⊆ old (parent j)) (sub' : ∀ l, fine l ⊆ mid (child l))

variable (p : ∀ a, WidePullbackCone (fun i : old a ↦ map k n (f i)))
  (o : ∀ a b, WidePullbackCone (fun i : (old a ∩ old b : Set I) ↦ map k n (f i)))
  (ho : ∀ a b, IsLimit (o a b))
  (q : ∀ a, WidePullbackCone (fun i : mid a ↦ map k n (f i)))
  (e : ∀ a b, WidePullbackCone (fun i : (mid a ∩ mid b : Set I) ↦ map k n (f i)))
  (hq : ∀ a, IsLimit (q a)) (he : ∀ a b, IsLimit (e a b))
  (r : ∀ a, WidePullbackCone (fun i : fine a ↦ map k n (f i)))
  (g : ∀ a b, WidePullbackCone (fun i : (fine a ∩ fine b : Set I) ↦ map k n (f i)))
  (hr : ∀ a, IsLimit (r a)) (hg : ∀ a b, IsLimit (g a b))

/-- Restricting compatible family data twice agrees with restricting once along the
composed parent map and inclusions. Both paths retain the same base, even without a
covering hypothesis on any of the three families. -/
theorem widePullbackTupleFactorFamilyRefine_comp
    (data : WideTupleFactorFamilyData f k n old p o ho T) :
    let midData : WideTupleFactorFamilyData f k n mid q e he T :=
      widePullbackTupleFactorFamilyRefine (I := I) (K := K) (J := J) (T := T)
        f k n old p o ho mid parent sub q e hq he data
    let both : ∀ l, fine l ⊆ old (parent (child l)) :=
      fun l _ hi ↦ sub (child l) (sub' l hi)
    let seq : WideTupleFactorFamilyData f k n fine r g hg T :=
      widePullbackTupleFactorFamilyRefine (I := I) (K := J) (J := L) (T := T)
        f k n mid q e he fine child sub' r g hr hg midData
    let direct : WideTupleFactorFamilyData f k n fine r g hg T :=
      widePullbackTupleFactorFamilyRefine (I := I) (K := K) (J := L) (T := T)
        f k n old p o ho fine (parent ∘ child) both r g hr hg data
    seq = direct := by
  dsimp only
  apply WideTupleFactorFamilyData.ext
  · rfl
  · funext l
    apply WidePullbackCone.IsLimit.hom_ext (hr l)
    · simp only [widePullbackTupleFactorFamilyRefine, Category.assoc,
        widePullbackTupleFactorMap_base, Function.comp_apply]
    · intro i
      simp only [widePullbackTupleFactorFamilyRefine, Category.assoc,
        widePullbackTupleFactorMap_π, Function.comp_apply]

end CategoryTheory.higherInfinitesimalsTuple
