/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, Avocado
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import MathlibExt.CategoryTheory.Abelian.Ext.SizeEquiv
public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Derived comparison from an ordinary Hom representation

Let `C` be abelian with enough injectives and let its Ext groups admit carriers in `w`.
An additive functor `G : C ⥤ AddCommGrpCat.{w}` represented by `Z : C` in degree zero
has natural isomorphisms `Extⁿ_w(Z,-) ≅ RⁿG` for every natural degree.

The Hom groups of `C` lie in the independent universe `v`. Both the Hom functor and `G`
are first lifted to `max v w`. Ext-size transport and the canonical derived Coyoneda
comparison give a natural isomorphism after that lift. Native full faithfulness of the
coefficient lift then removes it. The only representation input is an ordinary natural
Hom equivalence; no Ext-to-derived comparison is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe w₁ w₂ w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{w₁} C] [HasExt.{w₂} C]

/-- Ext carrier transport is natural after lifting both carrier universes to their maximum.
The category object and morphism universes are independent of both Ext universes. -/
def uliftSizeIso (Z : C) (n : ℕ) :
    extFunctorObj.{w₁, v, u} Z n ⋙ AddCommGrpCat.uliftFunctor.{w₂, w₁} ≅
      extFunctorObj.{w₂, v, u} Z n ⋙ AddCommGrpCat.uliftFunctor.{w₁, w₂} := by
  letI : HasDerivedCategory.{max u v} C := HasDerivedCategory.standard C
  refine NatIso.ofComponents (fun Q =>
    (AddEquiv.ulift.trans
      ((sizeEquiv.{max u v, w₁, w₂, v, u} Z Q n).trans
        AddEquiv.ulift.symm)).toAddCommGrpIso) ?_
  intro Q Q' f
  apply AddCommGrpCat.ext
  intro x
  rcases x with ⟨x⟩
  change ULift.up
      (sizeEquiv.{max u v, w₁, w₂, v, u} Z Q' n
        (x.comp (mk₀.{w₁, v, u} f) (add_zero n))) =
    ULift.up ((sizeEquiv.{max u v, w₁, w₂, v, u} Z Q n x).comp
      (mk₀.{w₂, v, u} f) (add_zero n))
  apply congrArg ULift.up
  rw [sizeEquiv_comp.{max u v, w₁, w₂, v, u},
    sizeEquiv_mk₀.{max u v, w₁, w₂, v, u}]

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Lift an ordinary natural additive Hom representation to the common coefficient universe.
No derived functor or Ext comparison occurs in the input. -/
def homRepresentationUliftIso (Z : C) (G : C ⥤ AddCommGrpCat.{w})
    (a : ∀ Q : C, (Z ⟶ Q) ≃+ G.obj Q)
    (ha : ∀ {Q Q' : C} (f : Q ⟶ Q') (g : Z ⟶ Q),
      a Q' (g ≫ f) = G.map f (a Q g)) :
    preadditiveCoyoneda.obj (op Z) ⋙ AddCommGrpCat.uliftFunctor.{w, v} ≅
      G ⋙ AddCommGrpCat.uliftFunctor.{v, w} := by
  refine NatIso.ofComponents (fun Q =>
    (AddEquiv.ulift.trans ((a Q).trans AddEquiv.ulift.symm)).toAddCommGrpIso) ?_
  intro Q Q' f
  apply AddCommGrpCat.ext
  intro x
  rcases x with ⟨x⟩
  change ULift.up (a Q' (x ≫ f)) = ULift.up (G.map f (a Q x))
  exact congrArg ULift.up (ha f x)

variable [EnoughInjectives C] [HasExt.{w} C]

/-- Derive a degree-zero Hom representation and transport Ext to the coefficient universe.
The comparison is natural before the common universe lift is canceled. -/
def derivedHomUliftIso (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    (a : preadditiveCoyoneda.obj (op Z) ⋙ AddCommGrpCat.uliftFunctor.{w, v} ≅
      G ⋙ AddCommGrpCat.uliftFunctor.{v, w}) (n : ℕ) :
    extFunctorObj.{w, v, u} Z n ⋙ AddCommGrpCat.uliftFunctor.{v, w} ≅
      G.rightDerived n ⋙ AddCommGrpCat.uliftFunctor.{v, w} := by
  letI : HasExt.{v} C := hasExt_of_enoughInjectives C
  let P : C ⥤ AddCommGrpCat.{v} := preadditiveCoyoneda.obj (op Z)
  let U : AddCommGrpCat.{v} ⥤ AddCommGrpCat.{max v w} :=
    AddCommGrpCat.uliftFunctor.{w, v}
  let V : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{max v w} :=
    AddCommGrpCat.uliftFunctor.{v, w}
  exact Ext.uliftSizeIso.{w, v, v, u} Z n ≪≫
    Functor.isoWhiskerRight (rightDerivedCoyonedaIsoExtFunctorObj Z n).symm U ≪≫
    (P.rightDerivedCompIso U n).symm ≪≫
    Functor.rightDerivedIsoOfNatIso a n ≪≫
    G.rightDerivedCompIso V n

/-- An ordinary Hom representation yields the Ext-to-derived natural isomorphism.
The common coefficient lift is removed by its native full faithfulness. -/
def derivedHomIso (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    (a : preadditiveCoyoneda.obj (op Z) ⋙ AddCommGrpCat.uliftFunctor.{w, v} ≅
      G ⋙ AddCommGrpCat.uliftFunctor.{v, w}) (n : ℕ) :
    extFunctorObj.{w, v, u} Z n ≅ G.rightDerived n :=
  Functor.fullyFaithfulCancelRight AddCommGrpCat.uliftFunctor.{v, w}
    (derivedHomUliftIso Z G a n)

/-- Lifting the constructed comparison recovers the actual lifted Ext-size/derived chain. -/
@[simp]
theorem derivedHomIso_hom_app_map (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    (a : preadditiveCoyoneda.obj (op Z) ⋙ AddCommGrpCat.uliftFunctor.{w, v} ≅
      G ⋙ AddCommGrpCat.uliftFunctor.{v, w}) (n : ℕ) (Q : C) :
    AddCommGrpCat.uliftFunctor.{v, w}.map ((derivedHomIso Z G a n).hom.app Q) =
      (derivedHomUliftIso Z G a n).hom.app Q := by
  simp only [derivedHomIso, Functor.fullyFaithfulCancelRight_hom_app,
    Functor.map_preimage]

/-- The comparison on coefficient objects uses the same small Ext carrier as `G`. -/
def derivedHomAddEquiv (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    (a : preadditiveCoyoneda.obj (op Z) ⋙ AddCommGrpCat.uliftFunctor.{w, v} ≅
      G ⋙ AddCommGrpCat.uliftFunctor.{v, w}) (Q : C) (n : ℕ) :
    Ext.{w} Z Q n ≃+ (G.rightDerived n).obj Q :=
  ((derivedHomIso Z G a n).app Q).addCommGroupIsoToAddEquiv

/-- Naturality in the coefficient map preserves the canonical Ext postcomposition order. -/
theorem derivedHomAddEquiv_naturality (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    (a : preadditiveCoyoneda.obj (op Z) ⋙ AddCommGrpCat.uliftFunctor.{w, v} ≅
      G ⋙ AddCommGrpCat.uliftFunctor.{v, w}) {Q Q' : C} (f : Q ⟶ Q') (n : ℕ)
    (x : Ext.{w} Z Q n) :
    derivedHomAddEquiv Z G a Q' n (x.comp (Ext.mk₀.{w, v, u} f) (add_zero n)) =
      (G.rightDerived n).map f (derivedHomAddEquiv Z G a Q n x) := by
  let e : extFunctorObj.{w, v, u} Z n ≅ G.rightDerived n := derivedHomIso Z G a n
  change e.hom.app Q' (x.comp (Ext.mk₀.{w, v, u} f) (add_zero n)) =
    (G.rightDerived n).map f (e.hom.app Q x)
  exact ConcreteCategory.congr_hom (e.hom.naturality f) x

/-- A family of ordinary Hom equivalences constructs the derived natural comparison. -/
def derivedHomIsoOfHomEquiv (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    (a : ∀ Q : C, (Z ⟶ Q) ≃+ G.obj Q)
    (ha : ∀ {Q Q' : C} (f : Q ⟶ Q') (g : Z ⟶ Q),
      a Q' (g ≫ f) = G.map f (a Q g)) (n : ℕ) :
    extFunctorObj.{w, v, u} Z n ≅ G.rightDerived n :=
  derivedHomIso Z G (homRepresentationUliftIso Z G a ha) n

/-- The Hom-equivalence construction gives the corresponding pointwise additive equivalence. -/
def derivedHomAddEquivOfHomEquiv (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    (a : ∀ Q : C, (Z ⟶ Q) ≃+ G.obj Q)
    (ha : ∀ {Q Q' : C} (f : Q ⟶ Q') (g : Z ⟶ Q),
      a Q' (g ≫ f) = G.map f (a Q g)) (Q : C) (n : ℕ) :
    Ext.{w} Z Q n ≃+ (G.rightDerived n).obj Q :=
  derivedHomAddEquiv Z G (homRepresentationUliftIso Z G a ha) Q n

/-- The pointwise Hom-equivalence construction is natural in every coefficient map. -/
theorem derivedHomAddEquivOfHomEquiv_naturality
    (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    (a : ∀ Q : C, (Z ⟶ Q) ≃+ G.obj Q)
    (ha : ∀ {Q Q' : C} (f : Q ⟶ Q') (g : Z ⟶ Q),
      a Q' (g ≫ f) = G.map f (a Q g)) {Q Q' : C} (f : Q ⟶ Q') (n : ℕ)
    (x : Ext.{w} Z Q n) :
    derivedHomAddEquivOfHomEquiv Z G a ha Q' n
        (x.comp (Ext.mk₀.{w, v, u} f) (add_zero n)) =
      (G.rightDerived n).map f (derivedHomAddEquivOfHomEquiv Z G a ha Q n x) :=
  derivedHomAddEquiv_naturality Z G (homRepresentationUliftIso Z G a ha) f n x

end CategoryTheory.Abelian

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C]
  [EnoughInjectives C] [HasExt.{w} C]
  {F : AddCommGrpCat.{w} ⥤ C} {G : C ⥤ AddCommGrpCat.{w}} [F.Additive]

/-- An adjunction supplies the Hom representation from its unit/counit data and integer
evaluation. This constructs the derived comparison without a supplied comparison isomorphism. -/
def extRightDerivedIso (adj : F ⊣ G) (n : ℕ) :
    letI : G.Additive := adj.right_adjoint_additive
    Abelian.extFunctorObj.{w, v, u} (F.obj (AddCommGrpCat.of (ULift.{w} ℤ))) n ≅
      G.rightDerived n := by
  letI : G.Additive := adj.right_adjoint_additive
  let Z : C := F.obj (AddCommGrpCat.of (ULift.{w} ℤ))
  let a : ∀ Q : C, (Z ⟶ Q) ≃+ G.obj Q := fun Q =>
    (adj.homAddEquiv (AddCommGrpCat.of (ULift.{w} ℤ)) Q).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv (G.obj Q))
  have ha : ∀ {Q Q' : C} (f : Q ⟶ Q') (g : Z ⟶ Q),
      a Q' (g ≫ f) = G.map f (a Q g) := by
    intro Q Q' f g
    dsimp only [a, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply]
    rw [adj.homEquiv_naturality_right]
    rfl
  exact Abelian.derivedHomIsoOfHomEquiv Z G a ha n

/-- Every coefficient object in the adjunction has the induced additive Ext comparison. -/
def extRightDerivedAddEquiv (adj : F ⊣ G) (Q : C) (n : ℕ) :
    letI : G.Additive := adj.right_adjoint_additive
    Abelian.Ext.{w} (F.obj (AddCommGrpCat.of (ULift.{w} ℤ))) Q n ≃+
      (G.rightDerived n).obj Q := by
  letI : G.Additive := adj.right_adjoint_additive
  exact ((adj.extRightDerivedIso n).app Q).addCommGroupIsoToAddEquiv

end CategoryTheory.Adjunction
