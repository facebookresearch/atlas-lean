/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientPresentationTransport
public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientLinearComposition
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyPresentationMaps

/-!
# Original-map and composable-functor laws of actual exact presentation transports

Exact coefficient transport is natural on original cycles, then on their actual
boundary quotients. The original two-stage exact-functor law is proved before
quotienting and therefore induces the actual presentation law across three
independent Ext worlds. No expected presentation comparison is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y)

/-- **Actual exact cycle transport is natural for original coefficient complex maps.**
For original `b:S→T`, exact `F,r,m`, the two original middle-vector transports
commute in the actual native cycle modules across the independent source and target worlds.

Source: actual cycle-map middle coordinates and original exact coefficient naturality.
-/
theorem exactCoefficientCycleLinearMap_naturality
    {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)
    (z : coefficientCycles r S m) :
    exactCoefficientCycleLinearMap F r T m ((coefficientCycleMap r b m).hom z) =
      (coefficientCycleMap (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m).hom
        (exactCoefficientCycleLinearMap F r S m z) := by
  apply Subtype.ext
  rw [exactCoefficientCycleLinearMap_val, coefficientCycleMap_apply_val,
    coefficientCycleMap_apply_val, exactCoefficientCycleLinearMap_val]
  exact exactCoefficientLinearMap_naturality F r b.τ₂ m z.val

/-- **Actual exact presentation transport is natural for original coefficient complex maps.**
For original `b:S→T`, exact `F,r,m`,
\(F_P P_C(b)=P_D(Fb)F_P\), using the original cycle representatives of the actual quotients.

Source: earned original cycle naturality and native presentation quotient representatives.
-/
theorem exactCoefficientPresentationLinearMap_naturality
    {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)
    (z : coefficientPresentationModule r S m) :
    exactCoefficientPresentationLinearMap F r T m ((coefficientPresentationMap r b m).hom z) =
      (coefficientPresentationMap (r.map F)
        ((exactCoefficientFunctor F).mapShortComplex.map b) m).hom
        (exactCoefficientPresentationLinearMap F r S m z) := by
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk
      (exactCoefficientCycleLinearMap F r T m ((coefficientCycleMap r b m).hom x)) =
    Submodule.Quotient.mk
      ((coefficientCycleMap (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m).hom
        (exactCoefficientCycleLinearMap F r S m x))
  exact congrArg Submodule.Quotient.mk (exactCoefficientCycleLinearMap_naturality F r b m x)

/-- **Actual independent-world lifted presentation maps retain the original complex-map square.**
For original `b:S→T`, exact `F,r,m`, the native common-universe presentation maps
commute with the lifted source and target original presentation functor maps.

Source: actual raw presentation naturality and native module ULift readers.
-/
theorem jointExactCoefficientPresentationMap_naturality
    {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ) :
    (ModuleCat.uliftFunctor.{wD, wC} A).map (coefficientPresentationMap r b m) ≫
        jointExactCoefficientPresentationMap F r T m =
      jointExactCoefficientPresentationMap F r S m ≫
        (ModuleCat.uliftFunctor.{wC, wD} A).map (coefficientPresentationMap (r.map F)
          ((exactCoefficientFunctor F).mapShortComplex.map b) m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ULift.ext
  exact exactCoefficientPresentationLinearMap_naturality F r b m z.down

variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Composed exact coefficient transports retain the original cycle-vector law.**
For original `F:C→D`, `G:D→E`, `S,r,m,z`,
\((GF)_Z(z)=G_Z(F_Z(z))\), in the actual three independent Ext worlds.

Source: the original exact coefficient linear composition law on middle vectors.
-/
theorem exactCoefficientCycleLinearMap_comp
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)
    (z : coefficientCycles r S m) :
    exactCoefficientCycleLinearMap (F ⋙ G) r S m z =
      exactCoefficientCycleLinearMap G (r.map F) (S.map (exactCoefficientFunctor F)) m
        (exactCoefficientCycleLinearMap F r S m z) := by
  apply Subtype.ext
  exact exactCoefficientLinearMap_comp (r := r) (F := F) (G := G) (S := S.X₂) m z.val

/-- **Composed exact coefficient transports retain the actual presentation quotient law.**
For original `F,G,S,r,m`, \((GF)_P=G_PF_P\), proved on the original cycle
representatives before the actual native boundary quotient.

Source: earned original cycle composition and native quotient representatives.
-/
theorem exactCoefficientPresentationLinearMap_comp
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)
    (z : coefficientPresentationModule r S m) :
    exactCoefficientPresentationLinearMap (F ⋙ G) r S m z =
      exactCoefficientPresentationLinearMap G (r.map F) (S.map (exactCoefficientFunctor F)) m
        (exactCoefficientPresentationLinearMap F r S m z) := by
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk (exactCoefficientCycleLinearMap (F ⋙ G) r S m x) =
    Submodule.Quotient.mk (exactCoefficientCycleLinearMap G (r.map F)
      (S.map (exactCoefficientFunctor F)) m (exactCoefficientCycleLinearMap F r S m x))
  exact congrArg Submodule.Quotient.mk
    (exactCoefficientCycleLinearMap_comp (F := F) (r := r) (G := G) S m x)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
