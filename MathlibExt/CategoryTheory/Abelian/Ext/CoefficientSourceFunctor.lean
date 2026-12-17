/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientTargetFunctor

/-!
# Source-variable maps in coefficient module-valued Ext

Let $\mathcal C$ be a category, $\mathcal D$ abelian, $F:\mathcal C\to\mathcal D$ arbitrary
and $\theta:A\to\operatorname{End}(F)$ a ring map. For $f:X'\to X$, original
precomposition by $F(f)$ is linear over $A^{\mathrm{op}}$: the necessary equality is
the naturality of the original coefficient endomorphism $\theta(a)$ at $f$.

These maps are natural in the Ext target and compose contravariantly in $X$. Together
with the existing scalar-restricted target functors, they give the module-valued Ext
bifunctor. This uses $F$ on its original objects and morphisms, without exactness of $F$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v u' v' uA

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (n : ℕ)

/-- **The original coefficient-linear source map.** Let $F$ be an arbitrary functor
from a category to an abelian category and $\theta:A\to\operatorname{End}(F)$ a ring map.
For $f:X'\to X$, precomposition by $F(f)$ is an actual $A^{\mathrm{op}}$-linear map
of the scalar-restricted Ext modules at every target $Y$.

Source: derived here.
-/
def coefficientExtSourceMap {X X' : C} (f : X' ⟶ X) (Y : D) :
    (F.coefficientExtTargetFunctor θ X n).obj Y ⟶
      (F.coefficientExtTargetFunctor θ X' n).obj Y :=
  ModuleCat.ofHom
    { toFun := fun ξ => (Ext.mk₀ (F.map f)).comp ξ (zero_add n)
      map_add' := fun ξ ζ => Ext.comp_add _ _ _ _
      map_smul' := fun a ξ => by
        change (Ext.mk₀ (F.map f)).comp
            (a • (show (F.coefficientExtTargetFunctor θ X n).obj Y from ξ)) (zero_add n) =
          a • (show (F.coefficientExtTargetFunctor θ X' n).obj Y from
            (Ext.mk₀ (F.map f)).comp ξ (zero_add n))
        rw [coefficientExtTargetFunctor_smul, coefficientExtTargetFunctor_smul]
        rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc,
          (θ a.unop).asHom.naturality f] }

/-- **The original source component is retained.** For an arbitrary coefficient
functor $F$ and ring map $\theta$, the coefficient-linear source map of $f:X'\to X$
sends $\xi\in\operatorname{Ext}^n(F(X),Y)$ to original precomposition by $F(f)$.

Source: derived here.
-/
@[simp] theorem coefficientExtSourceMap_apply {X X' : C} (f : X' ⟶ X) (Y : D)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtSourceMap θ n f Y ξ =
      (Ext.mk₀ (F.map f)).comp (show Ext.{w} (F.obj X) Y n from ξ) (zero_add n) := rfl

/-- **Original target naturality.** For a functor $F$ into an abelian category and
$\theta:A\to\operatorname{End}(F)$, the original coefficient-linear source map of
$f:X'\to X$ is natural in $Y$, retaining every original target morphism.

Source: derived here.
-/
def coefficientExtSourceNatTrans {X X' : C} (f : X' ⟶ X) :
    F.coefficientExtTargetFunctor θ X n ⟶ F.coefficientExtTargetFunctor θ X' n where
  app Y := F.coefficientExtSourceMap θ n f Y
  naturality {Y Y'} g := by
    ext ξ
    change (Ext.mk₀ (F.map f)).comp (ξ.comp (Ext.mk₀ g) (add_zero n)) (zero_add n) =
      ((Ext.mk₀ (F.map f)).comp ξ (zero_add n)).comp (Ext.mk₀ g) (add_zero n)
    exact (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (F.map f)) ξ (Ext.mk₀ g)
      (zero_add n)).symm

/-- **The coefficient module-valued Ext bifunctor.** Let $\mathcal C$ be a category,
$\mathcal D$ abelian, $F:\mathcal C\to\mathcal D$ arbitrary and
$\theta:A\to\operatorname{End}(F)$ a ring map. The original source and target maps
give $\mathcal C^{\mathrm{op}}\to\mathcal D\to A^{\mathrm{op}}\text{-}\mathrm{Mod}$
with underlying groups $\operatorname{Ext}^n(F(X),Y)$ and no exactness hypothesis on $F$.

Source: derived here.
-/
def coefficientExtFunctor : Cᵒᵖ ⥤ D ⥤ ModuleCat.{w} Aᵐᵒᵖ where
  obj X := F.coefficientExtTargetFunctor θ X.unop n
  map f := F.coefficientExtSourceNatTrans θ n f.unop
  map_id X := by
    ext Y ξ
    change (Ext.mk₀ (F.map (𝟙 X.unop))).comp ξ (zero_add n) = ξ
    rw [F.map_id, Ext.mk₀_id_comp]
  map_comp {X Y Z} f g := by
    ext M ξ
    change (Ext.mk₀ (F.map (g.unop ≫ f.unop))).comp ξ (zero_add n) =
      (Ext.mk₀ (F.map g.unop)).comp
        ((Ext.mk₀ (F.map f.unop)).comp ξ (zero_add n)) (zero_add n)
    rw [F.map_comp]
    exact (Ext.mk₀_comp_mk₀_assoc (F.map g.unop) (F.map f.unop) ξ).symm

/-- **The original module-valued target is retained.** The coefficient Ext
bifunctor of an arbitrary $F$ and ring map $\theta$ has exactly the scalar-restricted
intrinsic source-End target functor at each original object $F(X)$.

Source: derived here.
-/
@[simp] theorem coefficientExtFunctor_obj (X : Cᵒᵖ) :
    (F.coefficientExtFunctor θ n).obj X = F.coefficientExtTargetFunctor θ X.unop n := rfl

end CategoryTheory.Functor
