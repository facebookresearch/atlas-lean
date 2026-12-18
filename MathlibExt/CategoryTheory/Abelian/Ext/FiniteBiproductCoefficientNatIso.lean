/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteBiproductMatrixComposition
public import Mathlib.Algebra.Category.Grp.Basic

/-!
**Coefficient naturality of the finite source-biproduct Ext reader.**

Let $C$ be abelian with $\operatorname{Ext}^n$ in universe $w$, and let
$X_i$ be a finite family indexed by a type in universe $u_I$. For a
supplied bilimit bicone $B_X$, the original reader identifies
$\operatorname{Ext}^n(B_X,Y)$ with $\prod_i\operatorname{Ext}^n(X_i,Y)$
naturally in every coefficient object and every coefficient arrow.

The target group has universe $\max(w,u_I)$. The source is placed in this
same group category by the native universe-lift functor. Thus the index
universe remains independent of the small Ext universe, and the isomorphism
is constructed from the original reader, rather than supplied as a premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped BigOperators

namespace CategoryTheory.Ext

universe uC vC w uI

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {I : Type uI} [Fintype I] (X : I → C)

/-- **The coefficient functor of finite original Ext rows.**

For natural degree $n$, the group at $Y$ is
$\prod_i\operatorname{Ext}^n(X_i,Y)$. Each coefficient arrow acts
componentwise by the existing native Ext coefficient functors.

Source: derived here.
-/
def finiteExtRowFunctor (n : ℕ) : C ⥤ AddCommGrpCat.{max w uI} where
  obj Y := AddCommGrpCat.of ((i : I) → Ext.{w} (X i) Y n)
  map {Y Z} f := AddCommGrpCat.ofHom
    { toFun := fun e i => ((CategoryTheory.extFunctorObj (X i) n).map f).hom (e i)
      map_zero' := by
        funext i
        exact ((CategoryTheory.extFunctorObj (X i) n).map f).hom.map_zero
      map_add' := by
        intro e e'
        funext i
        exact ((CategoryTheory.extFunctorObj (X i) n).map f).hom.map_add (e i) (e' i) }
  map_id Y := by
    apply AddCommGrpCat.ext
    intro e
    funext i
    change ((CategoryTheory.extFunctorObj (X i) n).map (𝟙 Y)).hom (e i) = e i
    rw [Functor.map_id]
    rfl
  map_comp {Y Z T} f g := by
    apply AddCommGrpCat.ext
    intro e
    funext i
    change ((CategoryTheory.extFunctorObj (X i) n).map (f ≫ g)).hom (e i) =
      ((CategoryTheory.extFunctorObj (X i) n).map g).hom
        (((CategoryTheory.extFunctorObj (X i) n).map f).hom (e i))
    rw [Functor.map_comp]
    rfl

/-- **A coefficient arrow has the original rowwise Yoneda formula.**

For $f:Y\to Z$, its action on the $i$th component is
$e_i\circledast[f]$ at the original natural degree $n$.

Source: derived here.
-/
theorem finiteExtRowFunctor_map_apply (n : ℕ) {Y Z : C} (f : Y ⟶ Z)
    (e : (i : I) → Ext.{w} (X i) Y n) (i : I) :
    (((finiteExtRowFunctor X n).map f).hom e) i =
      (e i).comp (Ext.mk₀ f) (add_zero n) := rfl

variable {X} {BX : Bicone X} (hX : BX.IsBilimit)

/-- **The finite source-biproduct reader is a genuine coefficient-natural group isomorphism.**

For every $n\ge0$, the native lifted functor
$Y\mapsto\operatorname{Ext}^n(B_X,Y)$ is naturally isomorphic to
$Y\mapsto\prod_i\operatorname{Ext}^n(X_i,Y)$. The forward map is
pullback along each original inclusion, and the inverse is the finite
sum of pullbacks along the original projections.

Source: derived here.
-/
def finiteBiproductSourceExtNatIso (n : ℕ) :
    CategoryTheory.extFunctorObj BX.pt n ⋙ AddCommGrpCat.uliftFunctor.{uI, w} ≅
      finiteExtRowFunctor X n :=
  NatIso.ofComponents (fun Y =>
    (((AddEquiv.ulift : ULift.{uI, w} (Ext.{w} BX.pt Y n) ≃+ Ext.{w} BX.pt Y n).trans
      (Ext.biproductAddEquiv hX Y n)).toAddCommGrpIso)) (fun {Y Z} f => by
        apply AddCommGrpCat.ext
        intro e
        funext i
        change (Ext.mk₀ (BX.ι i)).comp (e.down.comp (Ext.mk₀ f) (add_zero n))
            (zero_add n) =
          ((Ext.mk₀ (BX.ι i)).comp e.down (zero_add n)).comp
            (Ext.mk₀ f) (add_zero n)
        exact mk₀_source_comp (BX.ι i) e.down (Ext.mk₀ f) (add_zero n))

/-- **The constructed forward natural isomorphism reads every original inclusion.**

For lifted $e\in\operatorname{Ext}^n(B_X,Y)$, the $i$th output
is the original pullback $\iota_i^*e$.

Source: derived here.
-/
theorem finiteBiproductSourceExtNatIso_hom_apply (n : ℕ) (Y : C)
    (e : ULift.{uI, w} (Ext.{w} BX.pt Y n)) (i : I) :
    (((finiteBiproductSourceExtNatIso hX n).hom.app Y).hom e) i =
      (Ext.mk₀ (BX.ι i)).comp e.down (zero_add n) := rfl

/-- **The constructed inverse natural isomorphism retains the original finite projection sum.**

For entries $e_i\in\operatorname{Ext}^n(X_i,Y)$, the inverse
is the native universe lift of $\sum_i\pi_i^*e_i$.

Source: derived here.
-/
theorem finiteBiproductSourceExtNatIso_inv_apply (n : ℕ) (Y : C)
    (e : (i : I) → Ext.{w} (X i) Y n) :
    ((finiteBiproductSourceExtNatIso hX n).inv.app Y).hom e =
      ULift.up (∑ i : I, (Ext.mk₀ (BX.π i)).comp (e i) (zero_add n)) := rfl

/-- **Arbitrary integer coefficients commute with the original forward Ext reader.**

For $z\in\mathbb Z$, the $i$th component of the reader of $ze$
is $z$ times the original $i$th component. This includes the original
negative signs in every natural Ext degree.

Source: derived here.
-/
theorem finiteBiproductSourceExtNatIso_hom_zsmul (n : ℕ) (Y : C) (z : ℤ)
    (e : ULift.{uI, w} (Ext.{w} BX.pt Y n)) (i : I) :
    (((finiteBiproductSourceExtNatIso hX n).hom.app Y).hom (z • e)) i =
      z • (((finiteBiproductSourceExtNatIso hX n).hom.app Y).hom e) i := by
  exact congrFun (((finiteBiproductSourceExtNatIso hX n).hom.app Y).hom.map_zsmul e z) i

/-- **Arbitrary integer coefficients commute with the original inverse projection sum.**

For $z\in\mathbb Z$, reconstructing the entries $ze_i$ gives
$z$ times their original finite reconstruction, in the same lifted universe.

Source: derived here.
-/
theorem finiteBiproductSourceExtNatIso_inv_zsmul (n : ℕ) (Y : C) (z : ℤ)
    (e : (i : I) → Ext.{w} (X i) Y n) :
    ((finiteBiproductSourceExtNatIso hX n).inv.app Y).hom (z • e) =
      z • ((finiteBiproductSourceExtNatIso hX n).inv.app Y).hom e :=
  ((finiteBiproductSourceExtNatIso hX n).inv.app Y).hom.map_zsmul e z

end CategoryTheory.Ext
