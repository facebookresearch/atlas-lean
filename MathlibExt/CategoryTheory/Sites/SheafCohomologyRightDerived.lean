/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.Grp.Zero
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NatIso
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ResolutionComparison
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension

/-!
# Ordinary derived global sections and sheaf cohomology

Let `J` be a topology on a category in object universe `u`, and let
abelian sheaves have coefficients in universe `w`. Their morphisms
may live in `max u w`. The integral constant sheaf represents global
sections, with the coefficient values lifted to that larger universe.

Exactness of the additive-group universe lift and the derived
Coyoneda comparison identify the lifted ordinary right-derived
global sections with sheaf cohomology. Faithfulness of the lift
then identifies their uniform upper-vanishing conditions. No
nonzero value in the upper-bound degree is required.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace CategoryTheory.Sheaf

variable {S : Type u} [Category.{v} S] (J : GrothendieckTopology S)
  [HasSheafify J AddCommGrpCat.{w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]


/-- Global sections are additive, as the right adjoint of the additive constant-sheaf functor. -/
instance globalSections_additive : (Sheaf.Γ J AddCommGrpCat.{w}).Additive :=
  (constantSheafΓAdj J AddCommGrpCat.{w}).right_adjoint_additive

/-- A morphism from the integral constant sheaf is its global section given by the integral generator. -/
def gammaIntegralHomAddEquiv (Q : (Sheaf J AddCommGrpCat.{w})) : (((constantSheaf J AddCommGrpCat.{w}).obj
      (AddCommGrpCat.of (ULift.{w} ℤ))) ⟶ Q) ≃+ (Sheaf.Γ J AddCommGrpCat.{w}).obj Q :=
  ((constantSheafΓAdj J AddCommGrpCat.{w}).homAddEquiv
    (AddCommGrpCat.of (ULift.{w} ℤ)) Q).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv ((Sheaf.Γ J AddCommGrpCat.{w}).obj Q))

/-- The integral-generator comparison is natural in the coefficient sheaf. -/
theorem gammaIntegralHomAddEquiv_naturality
    {Q Q' : (Sheaf J AddCommGrpCat.{w})} (f : ((constantSheaf J AddCommGrpCat.{w}).obj
      (AddCommGrpCat.of (ULift.{w} ℤ))) ⟶ Q) (g : Q ⟶ Q') :
    gammaIntegralHomAddEquiv J Q' (f ≫ g) =
      (Sheaf.Γ J AddCommGrpCat.{w}).map g (gammaIntegralHomAddEquiv J Q f) := by
  dsimp only [gammaIntegralHomAddEquiv, AddEquiv.trans_apply,
    Adjunction.homAddEquiv_apply]
  rw [(constantSheafΓAdj J AddCommGrpCat.{w}).homEquiv_naturality_right]
  rfl

/-- The integral Hom functor agrees with global sections after the required universe lift. -/
def gammaIntegralHomIso :
    preadditiveCoyoneda.obj (op ((constantSheaf J AddCommGrpCat.{w}).obj
      (AddCommGrpCat.of (ULift.{w} ℤ)))) ≅ (Sheaf.Γ J AddCommGrpCat.{w}) ⋙ (AddCommGrpCat.uliftFunctor.{u, w}) :=
  NatIso.ofComponents
    (fun Q => ((gammaIntegralHomAddEquiv J Q).trans
      (AddEquiv.ulift.symm : (Sheaf.Γ J AddCommGrpCat.{w}).obj Q ≃+ ULift.{u} ((Sheaf.Γ J AddCommGrpCat.{w}).obj Q))).toAddCommGrpIso)
    (fun {Q Q'} g => by
      apply AddCommGrpCat.hom_ext
      ext f
      change ULift.up (gammaIntegralHomAddEquiv J Q' (f ≫ g)) =
        ULift.up ((Sheaf.Γ J AddCommGrpCat.{w}).map g (gammaIntegralHomAddEquiv J Q f))
      exact congrArg ULift.up (gammaIntegralHomAddEquiv_naturality J f g))

variable [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{w})] [HasExt.{max u w} (Sheaf J AddCommGrpCat.{w})]

/-- Lifted ordinary right-derived global sections are the sheaf-cohomology functors.
The Ext universe is the sheaf Hom universe, while the coefficient universe remains `w`. -/
def gammaRightDerivedIsoSheafCohomology (n : ℕ) :
    (Sheaf.Γ J AddCommGrpCat.{w}).rightDerived n ⋙ (AddCommGrpCat.uliftFunctor.{u, w}) ≅
      (Sheaf.functorH J n : (Sheaf J AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{max u w}) :=
  (Functor.rightDerivedCompIso (Sheaf.Γ J AddCommGrpCat.{w}) (AddCommGrpCat.uliftFunctor.{u, w}) n).symm ≪≫
    (NatIso.rightDerived (gammaIntegralHomIso J) n).symm ≪≫
      Abelian.rightDerivedCoyonedaIsoExtFunctorObj ((constantSheaf J AddCommGrpCat.{w}).obj
      (AddCommGrpCat.of (ULift.{w} ℤ))) n

/-- Ordinary derived coefficient maps commute with the sheaf-cohomology comparison. -/
@[reassoc]
theorem gammaRightDerivedIsoSheafCohomology_naturality
    {Q Q' : (Sheaf J AddCommGrpCat.{w})} (g : Q ⟶ Q') (n : ℕ) :
    (AddCommGrpCat.uliftFunctor.{u, w}).map (((Sheaf.Γ J AddCommGrpCat.{w}).rightDerived n).map g) ≫
        (gammaRightDerivedIsoSheafCohomology J n).hom.app Q' =
      (gammaRightDerivedIsoSheafCohomology J n).hom.app Q ≫
        (Sheaf.functorH J n : (Sheaf J AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{max u w}).map g :=
  (gammaRightDerivedIsoSheafCohomology J n).hom.naturality g

/-- A uniform upper bound on sheaf cohomology is exactly the ordinary upper bound on derived global sections.
Faithfulness of the universe lift descends the vanishing to the original coefficient universe. -/
theorem gammaVanishesAbove_iff_sheafCohomology (d : ℕ) :
    FunctorFamily.VanishesAbove (Sheaf.Γ J AddCommGrpCat.{w}).rightDerived d ↔
      FunctorFamily.VanishesAbove
        (fun n => (Sheaf.functorH J n : (Sheaf J AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{max u w})) d := by
  constructor
  · intro h n hn Q
    have hL : IsZero ((AddCommGrpCat.uliftFunctor.{u, w}).obj (((Sheaf.Γ J AddCommGrpCat.{w}).rightDerived n).obj Q)) :=
      Functor.map_isZero (AddCommGrpCat.uliftFunctor.{u, w}) (h n hn Q)
    exact ((gammaRightDerivedIsoSheafCohomology J n).app Q).isZero_iff.mp hL
  · intro h n hn Q
    have hL : IsZero ((AddCommGrpCat.uliftFunctor.{u, w}).obj (((Sheaf.Γ J AddCommGrpCat.{w}).rightDerived n).obj Q)) :=
      ((gammaRightDerivedIsoSheafCohomology J n).app Q).isZero_iff.mpr (h n hn Q)
    rw [IsZero.iff_id_eq_zero (((Sheaf.Γ J AddCommGrpCat.{w}).rightDerived n).obj Q)]
    apply (AddCommGrpCat.uliftFunctor.{u, w}).map_injective
    rw [Functor.map_id, Functor.map_zero]
    exact hL.eq_of_src (𝟙 _) 0

/-- A geometric vanishing hypothesis on the original sheaf-cohomology groups supplies the ordinary derived bound. -/
theorem gammaVanishesAbove_of_cohomology_subsingleton (d : ℕ)
    (h : ∀ n : ℕ, d < n → ∀ Q : (Sheaf J AddCommGrpCat.{w}),
      Subsingleton ((Sheaf.functorH J n : (Sheaf J AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{max u w}).obj Q)) :
    FunctorFamily.VanishesAbove (Sheaf.Γ J AddCommGrpCat.{w}).rightDerived d := by
  apply (gammaVanishesAbove_iff_sheafCohomology J d).mpr
  intro n hn Q
  letI := h n hn Q
  exact AddCommGrpCat.isZero_of_subsingleton _

section SmallCohomology

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]

/-- The same upper bound may be stated using the smaller coefficient-universe
cohomology groups. The native change-of-universe equivalence for Ext transfers
subsingletonness, so the coefficient universe is not enlarged as a hypothesis. -/
theorem gammaVanishesAbove_iff_smallSheafCohomology (d : ℕ) :
    FunctorFamily.VanishesAbove (Sheaf.Γ J AddCommGrpCat.{w}).rightDerived d ↔
      FunctorFamily.VanishesAbove
        (fun n => (Sheaf.functorH J n : (Sheaf J AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w})) d := by
  constructor
  · intro h n hn Q
    let Z := (constantSheaf J AddCommGrpCat.{w}).obj
      (AddCommGrpCat.of (ULift.{w} ℤ))
    let e : Abelian.Ext.{w} Z Q n ≃ Abelian.Ext.{max u w} Z Q n :=
      Abelian.Ext.chgUniv
    have hBig := (gammaVanishesAbove_iff_sheafCohomology J d).mp h n hn Q
    change IsZero (AddCommGrpCat.of (Abelian.Ext.{max u w} Z Q n)) at hBig
    letI : Subsingleton (Abelian.Ext.{max u w} Z Q n) :=
      AddCommGrpCat.subsingleton_of_isZero hBig
    letI : Subsingleton (Abelian.Ext.{w} Z Q n) :=
      ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩
    change IsZero (AddCommGrpCat.of (Abelian.Ext.{w} Z Q n))
    exact AddCommGrpCat.isZero_of_subsingleton _
  · intro h
    apply (gammaVanishesAbove_iff_sheafCohomology J d).mpr
    intro n hn Q
    let Z := (constantSheaf J AddCommGrpCat.{w}).obj
      (AddCommGrpCat.of (ULift.{w} ℤ))
    let e : Abelian.Ext.{w} Z Q n ≃ Abelian.Ext.{max u w} Z Q n :=
      Abelian.Ext.chgUniv
    have hSmall := h n hn Q
    change IsZero (AddCommGrpCat.of (Abelian.Ext.{w} Z Q n)) at hSmall
    letI : Subsingleton (Abelian.Ext.{w} Z Q n) :=
      AddCommGrpCat.subsingleton_of_isZero hSmall
    letI : Subsingleton (Abelian.Ext.{max u w} Z Q n) :=
      ⟨fun x y => e.symm.injective (Subsingleton.elim _ _)⟩
    change IsZero (AddCommGrpCat.of (Abelian.Ext.{max u w} Z Q n))
    exact AddCommGrpCat.isZero_of_subsingleton _

end SmallCohomology

end CategoryTheory.Sheaf
