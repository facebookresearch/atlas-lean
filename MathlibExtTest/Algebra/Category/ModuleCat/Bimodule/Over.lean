/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Bimodule.Over.Morita
public import MathlibExt.LinearAlgebra.TensorProduct.Balanced.Contraction

/-!
# Ground-action and inverse-contraction clients

The native k-enveloping tensor functor preserves original coefficient
composition and ground scalar actions. The inverse contraction client retains
the original balanced tensor point.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulOpposite
open scoped TensorProduct

universe u r s p q v b c

namespace ModuleCat.Bimodule.OverPublicApi

variable (k : Type u) [CommRing k]
  (R : Type r) [Ring R] [Algebra k R] (S : Type s) [Ring S] [Algebra k S]
  (P : Type p) [AddCommGroup P] [Module k P]
  [Module R P] [Module Sᵐᵒᵖ P] [SMulCommClass R Sᵐᵒᵖ P]
  [IsScalarTower k R P] [IsScalarTower k Sᵐᵒᵖ P]
  (Q : Type q) [AddCommGroup Q] [Module k Q]
  [Module S Q] [Module Rᵐᵒᵖ Q] [SMulCommClass S Rᵐᵒᵖ Q]
  [IsScalarTower k S Q] [IsScalarTower k Rᵐᵒᵖ Q]

example {X Y Z : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (q : Q) (x : X) (p : P) :
    (((Over.Morita.tensorFunctor k R S P Q).map f) ≫
      ((Over.Morita.tensorFunctor k R S P Q).map g)).hom
        (Over.Morita.tensorMk k R S P Q X q x p) =
      Over.Morita.tensorMk k R S P Q Z q ((f ≫ g).hom x) p := by
  let F := Over.Morita.tensorFunctor k R S P Q
  have h := congrArg
    (fun h : F.obj X ⟶ F.obj Z => h.hom (Over.Morita.tensorMk k R S P Q X q x p))
    (F.map_comp f g)
  exact h.symm.trans (Over.Morita.tensorMap_mk k R S P Q (f ≫ g) q x p)

example {X Y : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)} (f : X ⟶ Y) (a : k)
    (z : Over.Morita.tensorObj k R S P Q X) :
    (Over.Morita.tensorMap k R S P Q f).hom
        ((Over.Morita.tensorObj k R S P Q X).isModule.smul
          (algebraMap k (S ⊗[k] Sᵐᵒᵖ) a) z) =
      (Over.Morita.tensorObj k R S P Q Y).isModule.smul
        (algebraMap k (S ⊗[k] Sᵐᵒᵖ) a) ((Over.Morita.tensorMap k R S P Q f).hom z) :=
  (Over.Morita.tensorMap k R S P Q f).hom.map_smul _ z

example (X : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)) (a : k) (r : R)
    (t : Rᵐᵒᵖ) (x : X) :
    (Over.leftModule k R X).smul (a • r) ((Over.rightModule k R X).smul t x) =
      (Over.groundModule k R X).smul a
        ((Over.leftModule k R X).smul r ((Over.rightModule k R X).smul t x)) := by
  let := Over.groundModule k R X
  let := Over.leftModule k R X
  let := Over.leftTower k R X
  exact smul_assoc a r ((Over.rightModule k R X).smul t x)

section Inverse

variable (C : Type c) (B : Type b) [AddCommGroup C] [AddCommGroup B]
  [Module k C] [Module k B] [Module Rᵐᵒᵖ C] [Module R B]
  [IsScalarTower k Rᵐᵒᵖ C] [IsScalarTower k R B]
  (e : B ≃ₗ[k] R) (he : ∀ (r : R) (b : B), e (r • b) = r * e b)

example (c : C) (b : B) :
    (TensorProduct.Balanced.Over.rightContraction k R C B e he).symm (op (e b) • c) =
      TensorProduct.Balanced.mk k R C B c b := by
  let E := TensorProduct.Balanced.Over.rightContraction k R C B e he
  apply E.injective
  exact (E.apply_symm_apply (op (e b) • c)).trans
    (TensorProduct.Balanced.Over.rightContraction_mk k R C B e he c b).symm

end Inverse

end ModuleCat.Bimodule.OverPublicApi
