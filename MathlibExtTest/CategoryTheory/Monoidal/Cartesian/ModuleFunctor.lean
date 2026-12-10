/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFunctor
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
Consumer checks for transport of internal modules along strong monoidal functors between braided
Cartesian categories with independent universes, over possibly noncommutative scalar rings: the
image operations, both distributivity laws on generalized points, and precomposition.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj RingObj ModObj ModuleObj CategoryTheory.Obj

universe w v₁ v₂ u₁ u₂

namespace ModuleFunctorTest

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  (R : RingObjCat C) {M N : ModuleObjCat R.X}

example (F : C ⥤ D) [F.Monoidal] (M : ModuleObjCat R.X) :
    ((F.mapModuleObj R).obj M).X = F.obj M.X := rfl

example (F : C ⥤ D) [F.Monoidal] (M : ModuleObjCat R.X) :
    γ[(F.mapRingObj.obj R).X, ((F.mapModuleObj R).obj M).X] =
      Functor.LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X] := rfl

example (F : C ⥤ D) [F.Monoidal] (M : ModuleObjCat R.X) :
    σ[((F.mapModuleObj R).obj M).X] = Functor.LaxMonoidal.μ F M.X M.X ≫ F.map σ[M.X] := rfl

example (F : C ⥤ D) [F.Monoidal] (f : M ⟶ N) : ((F.mapModuleObj R).map f).hom = F.map f.hom :=
  rfl

example (F : C ⥤ D) [F.Monoidal] (M : ModuleObjCat R.X) {A : D}
    (r s : A ⟶ (F.mapRingObj.obj R).X) (x y : A ⟶ ((F.mapModuleObj R).obj M).X) :
    r • (x + y) = r • x + r • y ∧ (r + s) • x = r • x + s • x :=
  ⟨smul_add r x y, add_smul r s x⟩

example (F : C ⥤ D) [F.Monoidal] (M : ModuleObjCat R.X) :
    ((F.mapModuleObj R).obj M).moduleObj = Functor.moduleObjObj F R M := rfl

section Precomposition

variable {J K : Type*} [Category J] [Category K] (Φ : J ⥤ K)

/-- Along precomposition with `Φ`, the transported scalar action at `j` is the original action at
`Φ.obj j`. -/
example (S : RingObjCat (K ⥤ Type w)) (P : ModuleObjCat S.X) (j : J)
    (r : S.X.obj (Φ.obj j)) (x : P.X.obj (Φ.obj j)) :
    γ[(((Functor.whiskeringLeft J K (Type w)).obj Φ).mapRingObj.obj S).X,
        ((((Functor.whiskeringLeft J K (Type w)).obj Φ).mapModuleObj S).obj P).X].app j (r, x) =
      γ[S.X, P.X].app (Φ.obj j) (r, x) := rfl

end Precomposition

end ModuleFunctorTest
