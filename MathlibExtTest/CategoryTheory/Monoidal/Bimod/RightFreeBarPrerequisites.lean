/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Bimod.RightFree
import MathlibExt.CategoryTheory.Monoidal.Bimod.Opposite
import MathlibExt.CategoryTheory.Monoidal.Bimod.TensorFunctor
import MathlibExt.CategoryTheory.Monoidal.Mod.RightLeftTensor
import MathlibExt.CategoryTheory.Monad.AdjunctionLeftModule
import MathlibExt.CategoryTheory.Monoidal.Mod
import MathlibExt.AlgebraicTopology.SpectraSource.CategoryTheory.Monoidal.Mod.Comap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

open CategoryTheory MonoidalCategory MonoidalOpposite MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (A B : Mon C) (N : Mod C A.X) (P : Bimod A B)

example : (Bimod.rightFreeObject A B N).X = N.X ⊗ B.X :=
  Bimod.rightFreeObject_X A B N

example : (Bimod.rightFreeObject A B N).actRight =
    (α_ N.X B.X B.X).hom ≫ N.X ◁ μ[B.X] :=
  Bimod.rightFreeObject_actRight A B N

example (f : N ⟶ Bimod.toLeftModule P) :
    (Bimod.rightFreeExtend A B N P f).hom = (f.hom ▷ B.X) ≫ P.actRight :=
  Bimod.rightFreeExtend_hom A B N P f

example (f : Bimod.rightFreeObject A B N ⟶ P) :
    Bimod.rightFreeExtend A B N P
        (Bimod.rightFreeGenerator A B N ≫ (Bimod.leftModuleFunctor A B).map f) = f :=
  (Bimod.rightFreeHomEquiv A B N P).left_inv f

example (f : N ⟶ Bimod.toLeftModule P) :
    Bimod.rightFreeGenerator A B N ≫
        (Bimod.leftModuleFunctor A B).map (Bimod.rightFreeExtend A B N P f) = f :=
  (Bimod.rightFreeHomEquiv A B N P).right_inv f

example (U V : C) :
    (Mod.AmbientTensor.rightAssociateIso A.X U V N).hom.hom = (α_ N.X U V).hom :=
  Mod.AmbientTensor.rightAssociateIso_hom A.X U V N

example {U V : C} (a : U ⟶ V) {N N' : Mod C A.X} (f : N ⟶ N') :
    (Mod.AmbientTensor.rightMap A.X a f).hom = f.hom ⊗ₘ a :=
  Mod.AmbientTensor.rightMap_hom A.X a f

example : Bimod.unmopBimodule A B (Bimod.mopBimodule P) = P :=
  Bimod.unmop_mopBimodule P

example {P P' : Bimod A B} (f : P ⟶ P') :
    (Bimod.mopBimoduleMap f).hom = f.hom.mop :=
  Bimod.mopBimoduleMap_hom f

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

example (R : RightModuleFree.Carrier B.X) (X : C) :
    (Mod.RightLeftTensor.rightMonad R).action.app X =
      (α_ R.X B.X X).inv ≫ (R.mod.smul ▷ X) :=
  Mod.RightLeftTensor.rightMonad_action R X

example :
    (Monad.adjLeftModule (Bimod.rightFreeForgetAdjunction A B)).action.app P =
      (Bimod.leftModuleFunctor A B).map
        ((Bimod.rightFreeForgetAdjunction A B).counit.app P) :=
  Monad.adjLeftModule_action_app (Bimod.rightFreeForgetAdjunction A B) P

section CanonicalComap

universe uAct vAct

variable {D : Type uAct} [Category.{vAct} D] [MonoidalLeftAction C D]
  (f : A.X ⟶ B.X) (g : B.X ⟶ A.X) [IsMonHom f] [IsMonHom g]
  (h : g ≫ f = 𝟙 B.X) (X : Mod D B.X)

example : (Mod.comapCompIso f g h X).hom.hom = 𝟙 X.X :=
  Mod.comapCompIso_hom_hom f g h X

example : (Mod.comapCompIso f g h X).inv.hom = 𝟙 X.X :=
  Mod.comapCompIso_inv_hom f g h X

end CanonicalComap
