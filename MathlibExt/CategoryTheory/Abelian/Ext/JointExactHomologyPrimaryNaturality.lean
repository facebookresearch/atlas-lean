/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyTwoStageCycleCriteria

/-!
# Original-map naturality of the actual primary projection

The actual left target homology map preserves the original left comparison
image by exact naturality, hence descends to the left cokernel. Primary
projection commutes with the original joint quotient map on actual target
representatives. The left cokernel maps retain identity and composition.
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
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **Original complex maps induce the actual left homology cokernel map.**
For coefficient ring `A`, actual `F:C→D`, native `r:X ⊂ Y`, and `b:S→T,m`,
left target homology transport preserves the original comparison image using one source witness.

Source: actual raw exact comparison naturality and native image-quotient mapping.
-/
def jointExactHomologyLeftCokernelMap :
    ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ⧸
      (exactCoefficientHomologyLinearMap F r S m).range) →ₗ[A]
    ((coefficientHomologyFunctor (r.map F) m).obj (T.map (exactCoefficientFunctor F)) ⧸
      (exactCoefficientHomologyLinearMap F r T m).range) :=
  (exactCoefficientHomologyLinearMap F r S m).range.mapQ _
    ((coefficientHomologyFunctor (r.map F) m).map
      ((exactCoefficientFunctor F).mapShortComplex.map b)).hom (by
        rintro x ⟨h, rfl⟩
        exact ⟨((coefficientHomologyFunctor r m).map b).hom h,
          exactCoefficientHomologyLinearMap_naturality F r S m b h⟩)

/-- **The actual left cokernel map retains original left target representatives.**
For coefficient ring `A`, actual `F,r,b:S→T,m,x`, the image of `[x]` is the
class of its actual left target homology image modulo the original comparison image.

Source: native original left image-quotient representative equation.
-/
theorem jointExactHomologyLeftCokernelMap_mk
    (x : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F))) :
    jointExactHomologyLeftCokernelMap F r b m (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (((coefficientHomologyFunctor (r.map F) m).map
        ((exactCoefficientFunctor F).mapShortComplex.map b)).hom x) := rfl

/-- **The actual primary projection is natural for original complex maps.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,q`, projecting the original
joint quotient image is the actual left cokernel image of the source primary projection.

Source: actual target product projection and native original quotient representatives.
-/
theorem jointExactHomologyPrimaryProjection_naturality
    (q : ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) :
    jointExactHomologyPrimaryProjection F G r T m (jointExactHomologyCokernelMap F G r b m q) =
      jointExactHomologyLeftCokernelMap F r b m
        (jointExactHomologyPrimaryProjection F G r S m q) := by
  refine Quotient.inductionOn' q ?_
  intro p
  rfl

/-- **The actual left cokernel map retains the original identity.**
For coefficient ring `A`, actual `F,r,m,S,q`, the original identity target
homology map fixes every actual left cokernel representative.

Source: native exact-image/target homology identities and original quotient representatives.
-/
theorem jointExactHomologyLeftCokernelMap_id
    (S : ShortComplex (CoefficientObstructionDiagram C A))
    (q : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ⧸
      (exactCoefficientHomologyLinearMap F r S m).range) :
    jointExactHomologyLeftCokernelMap F r (𝟙 S) m q = q := by
  refine Quotient.inductionOn' q ?_
  intro x
  change Submodule.Quotient.mk (((coefficientHomologyFunctor (r.map F) m).map
    ((exactCoefficientFunctor F).mapShortComplex.map (𝟙 S))).hom x) = Submodule.Quotient.mk x
  rw [Functor.map_id, Functor.map_id] <;> rfl

/-- **The actual left cokernel maps retain original ordered composition.**
For coefficient ring `A`, actual `F,r,b:S→T,c:T→U,m,q`, the original left
target homology representative follows first `b` and then `c` in the native quotient.

Source: native exact-image/target homology composition and original quotient representatives.
-/
theorem jointExactHomologyLeftCokernelMap_comp
    {U : ShortComplex (CoefficientObstructionDiagram C A)} (c : T ⟶ U)
    (q : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ⧸
      (exactCoefficientHomologyLinearMap F r S m).range) :
    jointExactHomologyLeftCokernelMap F r (b ≫ c) m q =
      jointExactHomologyLeftCokernelMap F r c m (jointExactHomologyLeftCokernelMap F r b m q) := by
  refine Quotient.inductionOn' q ?_
  intro x
  change Submodule.Quotient.mk (((coefficientHomologyFunctor (r.map F) m).map
    ((exactCoefficientFunctor F).mapShortComplex.map (b ≫ c))).hom x) =
      Submodule.Quotient.mk (((coefficientHomologyFunctor (r.map F) m).map
        ((exactCoefficientFunctor F).mapShortComplex.map c)).hom
          (((coefficientHomologyFunctor (r.map F) m).map
            ((exactCoefficientFunctor F).mapShortComplex.map b)).hom x))
  rw [Functor.map_comp, Functor.map_comp] <;> rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
