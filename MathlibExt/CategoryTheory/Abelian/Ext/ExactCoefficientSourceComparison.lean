/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactCoefficientModuleTransport
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionSourceNaturality

/-!
# Original source-retract coherence of exact coefficient transport

Native exact Ext transport commutes with the actual source-kernel comparison,
by its original Yoneda product and degree-zero map. The original quotient source
comparison retains this equality on killed-class representatives. Native module
ULift then gives the actual independent-world coefficient source square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} (a : RetractArrow f g)

/-- **Native exact transport commutes with the original source-kernel comparison.**
For exact `F`, actual `a`, degree `n`, and original source-kernel class `k`,
\(F_*T(a)(k)=T(Fa)F_*(k)\), retaining the original Yoneda source factor.

Source: native exact Ext product/degree-zero map transport on the actual source comparison.
-/
theorem sourceKernelMapExactFunctor_comparison {Z : C} (n : ℕ)
    (k : sourceKernel a.right n Z) :
    sourceKernelMapExactFunctor F a.left n (sourceKernelComparison a n k) =
      sourceKernelComparison (a.map F) n (sourceKernelMapExactFunctor F a.right n k) := by
  apply Subtype.ext
  change ((mk₀ g).comp k.val (zero_add n)).mapExactFunctor F =
    (mk₀ (F.map g)).comp (k.val.mapExactFunctor F) (zero_add n)
  rw [mapExactFunctor_comp, mapExactFunctor_mk₀] <;> rfl

/-- **The actual original source quotient comparison commutes with exact transport.**
For exact `F`, actual `a`, original paired diagram `S`, and degree `m`,
\(F_Q Q(a)=Q(Fa)F_Q\), on the original native independent-world quotient groups.

Source: actual original quotient representatives and earned source-kernel exact coherence.
-/
theorem exactQuotientMap_source (S : KernelObstructionDiagram C) (m : ℕ)
    (z : (quotientFunctor a.right m).obj S) :
    exactQuotientMap F a.left S m (sourceQuotientMap a S m z) =
      sourceQuotientMap (a.map F) (exactDiagram F S) m (exactQuotientMap F a.right S m z) := by
  refine Quotient.inductionOn' z ?_
  intro k
  rw [sourceQuotientMap_mk, exactQuotientMap_mk, exactQuotientMap_mk, sourceQuotientMap_mk]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  exact sourceKernelMapExactFunctor_comparison F a m k.val

/-- **Actual exact coefficient linear maps retain the original source module square.**
For original `F,a,S,m,z`, the exact coefficient transport after the original source
map equals the mapped-source module map after exact transport.

Source: actual quotient source/exact coherence and the original coefficient linear refinements.
-/
theorem exactCoefficientLinearMap_source
    (S : CoefficientObstructionDiagram C A) (m : ℕ) (z : coefficientObject a.right S m) :
    exactCoefficientLinearMap F a.left S m ((sourceModuleMap a S m).hom z) =
      (sourceModuleMap (a.map F) (exactCoefficientObject F S) m).hom
        (exactCoefficientLinearMap F a.right S m z) :=
  exactQuotientMap_source F a S.diagram m z

/-- **The original source square holds for the actual independent-world lifted module maps.**
For original `F,a,S,m`, the common-universe exact module comparison commutes with
the native lifts of the actual source module comparisons.

Source: earned original source/exact coefficient linear coherence and native ULift readers.
-/
theorem jointExactCoefficientMap_source
    (S : CoefficientObstructionDiagram C A) (m : ℕ) :
    (ModuleCat.uliftFunctor.{wD, wC} A).map (sourceModuleMap a S m) ≫
        jointExactCoefficientMap F a.left S m =
      jointExactCoefficientMap F a.right S m ≫
        (ModuleCat.uliftFunctor.{wC, wD} A).map
          (sourceModuleMap (a.map F) (exactCoefficientObject F S) m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ULift.ext
  exact exactCoefficientLinearMap_source F a S m z.down

/-- **The actual source/exact module comparisons commute as original natural transformations.**
For exact `F`, actual `a`, and degree `m`, the two independent-world module functor
paths retain the original source comparison and exact coefficient action.

Source: the earned original lifted source square at every actual coefficient diagram.
-/
theorem jointExactCoefficientTransformation_source (m : ℕ) :
    Functor.whiskerRight (sourceModuleTransformation (A := A) a m)
        (ModuleCat.uliftFunctor.{wD, wC} A) ≫ jointExactCoefficientTransformation F a.left m =
      jointExactCoefficientTransformation F a.right m ≫
        Functor.whiskerLeft (exactCoefficientFunctor F)
          (Functor.whiskerRight (sourceModuleTransformation (a.map F) m)
            (ModuleCat.uliftFunctor.{wC, wD} A)) := by
  apply NatTrans.ext
  funext S
  exact jointExactCoefficientMap_source F a S m

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
