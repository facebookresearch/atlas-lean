/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Homogeneous Yoneda actions on Ext functors

A class in Ext^p(X,Y) acts by precomposition as a natural transformation
Ext^q(Y,-) → Ext^(p+q)(X,-). A class in Ext^q(Y,Z) acts by postcomposition
as a natural transformation Ext^p(-,Y) → Ext^(p+q)(-,Z).

These actions are additive in the acting class. Their composition is the
Yoneda product with its original order, and the source and coefficient
actions commute across the corresponding homogeneous square.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z T : C} {p q r : ℕ}

/-- A homogeneous source class acts on the coefficient-variable Ext functor. -/
def yonedaPrecomp (α : Ext X Y p) (h : p + q = r) :
    extFunctorObj Y q ⟶ extFunctorObj X r where
  app Z := AddCommGrpCat.ofHom (α.precomp Z h)
  naturality {Z Z'} g := by
    apply AddCommGrpCat.ext
    intro β
    exact (comp_assoc_of_third_deg_zero α β (mk₀ g) h).symm

/-- The source action is the original Yoneda product on every coefficient. -/
@[simp]
theorem yonedaPrecomp_app (α : Ext X Y p) (h : p + q = r) (Z : C) (β : Ext Y Z q) :
    ((yonedaPrecomp α h).app Z).hom β = α.comp β h := rfl

/-- Homogeneous source action is additive in the acting Ext class. -/
def yonedaPrecompAddHom (X Y : C) (p q r : ℕ) (h : p + q = r) :
    Ext.{w} X Y p →+ (extFunctorObj Y q ⟶ extFunctorObj X r) where
  toFun α := yonedaPrecomp α h
  map_zero' := by
    apply NatTrans.ext
    intro Z
    apply AddCommGrpCat.ext
    intro β
    change (0 : Ext X Y p).comp β h = 0
    simp
  map_add' α α' := by
    apply NatTrans.ext
    intro Z
    apply AddCommGrpCat.ext
    intro β
    change (α + α').comp β h = α.comp β h + α'.comp β h
    simp

/-- Successive source actions compose in the order of their Yoneda product. -/
theorem yonedaPrecomp_comp {a b c ab bc abc : ℕ}
    (α : Ext X Y a) (β : Ext Y Z b)
    (hab : a + b = ab) (hbc : b + c = bc) (h : a + b + c = abc) :
    yonedaPrecomp β hbc ≫ yonedaPrecomp α (show a + bc = abc by omega) =
      yonedaPrecomp (α.comp β hab) (show ab + c = abc by omega) := by
  apply NatTrans.ext
  intro T
  apply AddCommGrpCat.ext
  intro γ
  exact (comp_assoc α β γ hab hbc h).symm

/-- The degree-zero identity class gives the identity source action. -/
@[simp]
theorem yonedaPrecomp_id (X : C) (n : ℕ) :
    yonedaPrecomp (mk₀ (𝟙 X)) (zero_add n) = 𝟙 (extFunctorObj X n) := by
  apply NatTrans.ext
  intro Y
  apply AddCommGrpCat.ext
  intro α
  exact mk₀_id_comp α

/-- A homogeneous coefficient class acts on the contravariant Ext functor. -/
def yonedaPostcomp (β : Ext Y Z q) (h : p + q = r) :
    (extFunctor p).flip.obj Y ⟶ (extFunctor r).flip.obj Z where
  app X := AddCommGrpCat.ofHom (β.postcomp X.unop h)
  naturality {X X'} f := by
    apply AddCommGrpCat.ext
    intro α
    exact comp_assoc (mk₀ f.unop) α β (zero_add p) h (by omega)

/-- The coefficient action is the original Yoneda product on every source. -/
@[simp]
theorem yonedaPostcomp_app (β : Ext Y Z q) (h : p + q = r) (X : C) (α : Ext X Y p) :
    ((yonedaPostcomp β h).app (Opposite.op X)).hom α = α.comp β h := rfl

/-- Homogeneous coefficient action is additive in the acting Ext class. -/
def yonedaPostcompAddHom (Y Z : C) (p q r : ℕ) (h : p + q = r) :
    Ext.{w} Y Z q →+ ((extFunctor p).flip.obj Y ⟶ (extFunctor r).flip.obj Z) where
  toFun β := yonedaPostcomp β h
  map_zero' := by
    apply NatTrans.ext
    intro X
    apply AddCommGrpCat.ext
    intro α
    change α.comp (0 : Ext Y Z q) h = 0
    simp
  map_add' β β' := by
    apply NatTrans.ext
    intro X
    apply AddCommGrpCat.ext
    intro α
    change α.comp (β + β') h = α.comp β h + α.comp β' h
    simp

/-- Successive coefficient actions compose in the order of their Yoneda product. -/
theorem yonedaPostcomp_comp {a b c ab bc abc : ℕ}
    (β : Ext Y Z b) (γ : Ext Z T c)
    (hab : a + b = ab) (hbc : b + c = bc) (h : a + b + c = abc) :
    yonedaPostcomp β hab ≫ yonedaPostcomp γ (show ab + c = abc by omega) =
      yonedaPostcomp (β.comp γ hbc) (show a + bc = abc by omega) := by
  apply NatTrans.ext
  intro X
  apply AddCommGrpCat.ext
  intro α
  exact comp_assoc α β γ hab hbc h

/-- The degree-zero identity class gives the identity coefficient action. -/
@[simp]
theorem yonedaPostcomp_id (Y : C) (n : ℕ) :
    yonedaPostcomp (mk₀ (𝟙 Y)) (add_zero n) = 𝟙 ((extFunctor n).flip.obj Y) := by
  apply NatTrans.ext
  intro X
  apply AddCommGrpCat.ext
  intro α
  exact comp_mk₀_id α

/-- Source and coefficient Yoneda actions commute through the homogeneous
square. Both sides act on the same intermediate Ext group. -/
theorem yonedaActions_commute {a b c ab bc abc : ℕ}
    (α : Ext X Y a) (γ : Ext Z T c)
    (hab : a + b = ab) (hbc : b + c = bc) (h : a + b + c = abc) :
    (yonedaPrecomp α hab).app Z ≫
        (yonedaPostcomp γ (show ab + c = abc by omega)).app (Opposite.op X) =
      (yonedaPostcomp γ hbc).app (Opposite.op Y) ≫
        (yonedaPrecomp α (show a + bc = abc by omega)).app T := by
  apply AddCommGrpCat.ext
  intro β
  exact comp_assoc α β γ hab hbc h

end CategoryTheory.Abelian.Ext
