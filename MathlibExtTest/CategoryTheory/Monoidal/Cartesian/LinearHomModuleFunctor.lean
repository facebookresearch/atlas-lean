/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModuleFunctor

/-!
Consumers for module-valued functoriality of internal linear Hom. The first section uses an
arbitrary internal ring; the second uses commutative scalars. Both assume Cartesian closed
structure and equalizers, and keep the native equalizer carriers.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

universe v u

namespace LinearHomModuleFunctorTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C] [HasEqualizers C]

section Ring

variable {R : C} [RingObj R] {M N P : ModuleObjCat R}

example (f g : M ⟶ N) :
    ModuleObjCat.precomp (f + g) P =
      lift (ModuleObjCat.precomp f P) (ModuleObjCat.precomp g P) ≫
        ModuleObjCat.linearHomAdd M P :=
  ModuleObjCat.precomp_add f g P

example (f g : N ⟶ P) :
    ModuleObjCat.postcomp (M := M) (f + g) =
      lift (ModuleObjCat.postcomp f) (ModuleObjCat.postcomp g) ≫
        ModuleObjCat.linearHomAdd M P :=
  ModuleObjCat.postcomp_add M f g

example (f : M ⟶ N) {A : C} (φ ψ : A ⟶ ModuleObjCat.linearHom N P) :
    (lift φ ψ ≫ ModuleObjCat.linearHomAdd N P) ≫ ModuleObjCat.precomp f P =
      lift (φ ≫ ModuleObjCat.precomp f P) (ψ ≫ ModuleObjCat.precomp f P) ≫
        ModuleObjCat.linearHomAdd M P :=
  ModuleObjCat.linearHomAdd_precomp f P φ ψ

example (f : N ⟶ P) {A : C} (φ ψ : A ⟶ ModuleObjCat.linearHom M N) :
    (lift φ ψ ≫ ModuleObjCat.linearHomAdd M N) ≫ ModuleObjCat.postcomp f =
      lift (φ ≫ ModuleObjCat.postcomp f) (ψ ≫ ModuleObjCat.postcomp f) ≫
        ModuleObjCat.linearHomAdd M P :=
  ModuleObjCat.linearHomAdd_postcomp M f φ ψ

/-- Precomposition by a doubled map doubles each value: `φ ∘ (f + f) = φ ∘ f + φ ∘ f`. -/
example (f : M ⟶ N) {A : C} (φ : A ⟶ ModuleObjCat.linearHom N P) (x : A ⟶ M.X) :
    ModuleObjCat.evaluationPoints M P x (φ ≫ ModuleObjCat.precomp (f + f) P) =
      ModuleObjCat.evaluationPoints N P (x ≫ f.hom) φ +
        ModuleObjCat.evaluationPoints N P (x ≫ f.hom) φ := by
  rw [ModuleObjCat.precomp_add, ← Category.assoc, comp_lift,
    ModuleObjCat.linearHomAdd_pair_value, ModuleObjCat.evaluationPoints_precomp]

/-- Postcomposition by `f - f` gives the zero value at every vector. -/
example (f : N ⟶ P) {A : C} (φ : A ⟶ ModuleObjCat.linearHom M N) (x : A ⟶ M.X) :
    ModuleObjCat.evaluationPoints M P x (φ ≫ ModuleObjCat.postcomp (f - f)) = 0 := by
  rw [ModuleObjCat.evaluationPoints_postcomp, sub_self, ModuleObjCat.hom_zero,
    AddMonObj.comp_zero]

end Ring

section Commutative

variable {R : C} [CommRingObj R] {M M' N N' P : ModuleObjCat R}

example (f : M ⟶ N) :
    (ModuleObjCat.linearHomModulePrecomp f P).hom = ModuleObjCat.precomp f P :=
  ModuleObjCat.linearHomModulePrecomp_hom f P

example (f : N ⟶ P) :
    (ModuleObjCat.linearHomModulePostcomp M f).hom = ModuleObjCat.postcomp f :=
  ModuleObjCat.linearHomModulePostcomp_hom M f

example (f : M ⟶ N) {A : C} (c : A ⟶ R) (φ : A ⟶ ModuleObjCat.linearHom N P) :
    (lift c φ ≫ ModuleObjCat.linearHomSMul N P) ≫ ModuleObjCat.precomp f P =
      lift c (φ ≫ ModuleObjCat.precomp f P) ≫ ModuleObjCat.linearHomSMul M P :=
  ModuleObjCat.linearHomSMul_precomp f P c φ

example (f : N ⟶ P) {A : C} (c : A ⟶ R) (φ : A ⟶ ModuleObjCat.linearHom M N) :
    (lift c φ ≫ ModuleObjCat.linearHomSMul M N) ≫ ModuleObjCat.postcomp f =
      lift c (φ ≫ ModuleObjCat.postcomp f) ≫ ModuleObjCat.linearHomSMul M P :=
  ModuleObjCat.linearHomSMul_postcomp M f c φ

example : (ModuleObjCat.linearHomModuleFunctor.obj (Opposite.op M)).obj N =
    ModuleObjCat.linearHomModule M N :=
  ModuleObjCat.linearHomModuleFunctor_obj_obj (Opposite.op M) N

example (g : N ⟶ P) : (ModuleObjCat.linearHomModuleFunctor.obj (Opposite.op M)).map g =
    ModuleObjCat.linearHomModulePostcomp M g :=
  ModuleObjCat.linearHomModuleFunctor_obj_map (Opposite.op M) g

example (f : M ⟶ N) : (ModuleObjCat.linearHomModuleFunctor.map f.op).app P =
    ModuleObjCat.linearHomModulePrecomp f P :=
  ModuleObjCat.linearHomModuleFunctor_map_app f.op P

example : (ModuleObjCat.linearHomModuleFunctor.obj (Opposite.op M)).Additive :=
  ModuleObjCat.linearHomModuleFunctor_obj_additive (Opposite.op M)

example : (ModuleObjCat.linearHomModuleFunctor.flip.obj P).Additive :=
  ModuleObjCat.linearHomModuleFunctor_flip_obj_additive P

example (f g : N ⟶ P) :
    (ModuleObjCat.linearHomModuleFunctor.obj (Opposite.op M)).map (f + g) =
      (ModuleObjCat.linearHomModuleFunctor.obj (Opposite.op M)).map f +
        (ModuleObjCat.linearHomModuleFunctor.obj (Opposite.op M)).map g :=
  Functor.map_add _

example (f g : M ⟶ N) :
    (ModuleObjCat.linearHomModuleFunctor.flip.obj P).map (f.op + g.op) =
      (ModuleObjCat.linearHomModuleFunctor.flip.obj P).map f.op +
        (ModuleObjCat.linearHomModuleFunctor.flip.obj P).map g.op :=
  Functor.map_add _

example (f g : M ⟶ N) :
    ModuleObjCat.linearHomModulePrecomp (f + g) P =
      ModuleObjCat.linearHomModulePrecomp f P + ModuleObjCat.linearHomModulePrecomp g P :=
  ModuleObjCat.linearHomModulePrecomp_add f g P

example (f g : N ⟶ P) :
    ModuleObjCat.linearHomModulePostcomp M (f + g) =
      ModuleObjCat.linearHomModulePostcomp M f + ModuleObjCat.linearHomModulePostcomp M g :=
  ModuleObjCat.linearHomModulePostcomp_add M f g

/-- The source and target changes commute as module maps. -/
example (f : M' ⟶ M) (g : N ⟶ N') :
    ModuleObjCat.linearHomModulePrecomp f N ≫ ModuleObjCat.linearHomModulePostcomp M' g =
      ModuleObjCat.linearHomModulePostcomp M g ≫ ModuleObjCat.linearHomModulePrecomp f N' := by
  have h := (ModuleObjCat.linearHomModuleFunctor.map f.op).naturality g
  simpa using h.symm

example :
    (ModuleObjCat.linearHomModuleFunctorObjForgetIso M).hom.app N = 𝟙 _ := rfl

example :
    (ModuleObjCat.linearHomModuleFunctorObjForgetIso M).inv.app N = 𝟙 _ := rfl

example :
    (ModuleObjCat.linearHomModuleFunctorFlipObjForgetIso N).hom.app (Opposite.op M) = 𝟙 _ := rfl

example :
    (ModuleObjCat.linearHomModuleFunctorFlipObjForgetIso N).inv.app (Opposite.op M) = 𝟙 _ := rfl

example (g : N ⟶ P) :
    (ModuleObjCat.forget R).map ((ModuleObjCat.linearHomModuleFunctor.obj (Opposite.op M)).map g) =
      ModuleObjCat.postcomp g := rfl

example (e : M ≅ M') (d : N ≅ N') :
    (ModuleObjCat.linearHomModuleCongrIso e d).hom.hom =
      ModuleObjCat.precomp e.inv N ≫ ModuleObjCat.postcomp d.hom :=
  ModuleObjCat.linearHomModuleCongrIso_hom_hom e d

example (e : M ≅ M') (d : N ≅ N') :
    (ModuleObjCat.linearHomModuleCongrIso e d).inv.hom =
      ModuleObjCat.postcomp d.inv ≫ ModuleObjCat.precomp e.hom N :=
  ModuleObjCat.linearHomModuleCongrIso_inv_hom e d

example (e : M ≅ M') (d : N ≅ N') :
    (ModuleObjCat.forget R).mapIso (ModuleObjCat.linearHomModuleCongrIso e d) =
      ModuleObjCat.linearHomCongrIso e d :=
  Iso.ext rfl

example (e : M ≅ M') (d : N ≅ N') :
    (ModuleObjCat.linearHomModuleCongrIso e d).inv ≫
      (ModuleObjCat.linearHomModuleCongrIso e d).hom = 𝟙 _ :=
  Iso.inv_hom_id _

/-- The module comparison retains the simultaneous evaluation equation. -/
example (e : M ≅ M') (d : N ≅ N') :
    (e.hom.hom ⊗ₘ (ModuleObjCat.linearHomModuleCongrIso e d).hom.hom) ≫
        ModuleObjCat.evaluation M' N' =
      ModuleObjCat.evaluation M N ≫ d.hom.hom :=
  ModuleObjCat.linearHomCongrIso_evaluation e d

end Commutative

end LinearHomModuleFunctorTest

namespace LinearHomModuleFixedMapsTest

open ModuleObjCat

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R]

section FixedPostcomposition

variable (M : ModuleObjCat R) {N P : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (lawLhs M N) (lawRhs M N)] [HasEqualizer (lawLhs M P) (lawRhs M P)]

example (f : N ⟶ P) : (linearHomModulePostcomp M f).hom = postcomp f := rfl

example (f : N ⟶ P) :
    (linearHomModulePostcomp M f).hom ≫ linearHomι M P =
      linearHomι M N ≫ (ihom M.X).map f.hom := postcomp_linearHomι f

/-- Fixed postcomposition needs no closedness for `N.X` or `P.X`. -/
example (f : N ⟶ P) {A : C} (x : A ⟶ M.X) (φ : A ⟶ linearHom M N) :
    evaluationPoints M P x (φ ≫ (linearHomModulePostcomp M f).hom) =
      evaluationPoints M N x φ ≫ f.hom := evaluationPoints_postcomp f x φ

example (f g : N ⟶ P) :
    linearHomModulePostcomp M (f + g) =
      linearHomModulePostcomp M f + linearHomModulePostcomp M g :=
  linearHomModulePostcomp_add M f g

example (f : N ⟶ P) {A : C} (c : A ⟶ R) (φ : A ⟶ linearHom M N) :
    (lift c φ ≫ linearHomSMul M N) ≫ (linearHomModulePostcomp M f).hom =
      lift c (φ ≫ (linearHomModulePostcomp M f).hom) ≫ linearHomSMul M P :=
  linearHomSMul_postcomp M f c φ

end FixedPostcomposition

section FixedPrecomposition

variable {M N : ModuleObjCat R} (P : ModuleObjCat R)
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [HasEqualizer (lawLhs N P) (lawRhs N P)] [HasEqualizer (lawLhs M P) (lawRhs M P)]

example (f : M ⟶ N) : (linearHomModulePrecomp f P).hom = precomp f P := rfl

example (f : M ⟶ N) :
    (linearHomModulePrecomp f P).hom ≫ linearHomι M P =
      linearHomι N P ≫ (MonoidalClosed.pre f.hom).app P.X := precomp_linearHomι f P

example (f : M ⟶ N) {A : C} (x : A ⟶ M.X) (φ : A ⟶ linearHom N P) :
    evaluationPoints M P x (φ ≫ (linearHomModulePrecomp f P).hom) =
      evaluationPoints N P (x ≫ f.hom) φ := evaluationPoints_precomp f P x φ

example (f g : M ⟶ N) :
    linearHomModulePrecomp (f + g) P = linearHomModulePrecomp f P + linearHomModulePrecomp g P :=
  linearHomModulePrecomp_add f g P

example (f : M ⟶ N) {A : C} (c : A ⟶ R) (φ : A ⟶ linearHom N P) :
    (lift c φ ≫ linearHomSMul N P) ≫ (linearHomModulePrecomp f P).hom =
      lift c (φ ≫ (linearHomModulePrecomp f P).hom) ≫ linearHomSMul M P :=
  linearHomSMul_precomp f P c φ

end FixedPrecomposition

section FixedCongruence

variable {M M' N N' : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed M'.X] [Closed (M'.X ⊗ M'.X)] [Closed (R ⊗ M'.X)]
  [HasEqualizer (lawLhs M N) (lawRhs M N)]
  [HasEqualizer (lawLhs M' N) (lawRhs M' N)] [HasEqualizer (lawLhs M' N') (lawRhs M' N')]

/-- The congruence needs only its three actual carriers, not the unused `(M,N')` equalizer. -/
example (e : M ≅ M') (d : N ≅ N') :
    (linearHomModuleCongrIso e d).inv.hom = postcomp d.inv ≫ precomp e.hom N := rfl

example (e : M ≅ M') (d : N ≅ N') :
    (forget R).mapIso (linearHomModuleCongrIso e d) = linearHomCongrIso e d := Iso.ext rfl

end FixedCongruence

end LinearHomModuleFixedMapsTest
