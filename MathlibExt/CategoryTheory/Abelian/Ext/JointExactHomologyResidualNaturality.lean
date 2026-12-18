/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualExact

/-!
# Actual original-map transport of the right residual quotient

An original complex map preserves the actual left kernel by exact comparison
naturality. The right images of those same source vectors are transported by
the actual right target homology map. Native quotient descent then gives the
residual quotient map and the right-coordinate class-map square, before any
pointwise left cycle-lifting assumption is introduced.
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

/-- **The original source homology map preserves the actual left-comparison kernel.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m`, source homology transport
corestricts to the target left kernel by the original exact comparison square.

Source: actual original source homology map and earned left exact-comparison naturality.
-/
def jointExactHomologyLeftKernelMap :
    (exactCoefficientHomologyLinearMap F r S m).ker →ₗ[A]
      (exactCoefficientHomologyLinearMap F r T m).ker :=
  LinearMap.codRestrict _
    (((coefficientHomologyFunctor r m).map b).hom.comp
      (exactCoefficientHomologyLinearMap F r S m).ker.subtype)
    (fun h => by
      change exactCoefficientHomologyLinearMap F r T m
        (((coefficientHomologyFunctor r m).map b).hom h.val) = 0
      rw [exactCoefficientHomologyLinearMap_naturality, h.property, map_zero])

/-- **Original right target maps preserve the actual restricted right image.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m`, one source left-kernel witness
is transported by the actual source map; its right image follows the original right square.

Source: actual left-kernel transport and earned right exact-comparison naturality.
-/
theorem jointExactHomologyRightKernelImage_map :
    jointExactHomologyRightKernelImage F G r S m ≤
      (jointExactHomologyRightKernelImage F G r T m).comap
        ((coefficientHomologyFunctor (r.map G) m).map
          ((exactCoefficientFunctor G).mapShortComplex.map b)).hom := by
  rintro y ⟨h, rfl⟩
  refine ⟨jointExactHomologyLeftKernelMap F r b m h, ?_⟩
  change exactCoefficientHomologyLinearMap G r T m
    (((coefficientHomologyFunctor r m).map b).hom h.val) =
      ((coefficientHomologyFunctor (r.map G) m).map
        ((exactCoefficientFunctor G).mapShortComplex.map b)).hom
          (exactCoefficientHomologyLinearMap G r S m h.val)
  exact exactCoefficientHomologyLinearMap_naturality G r S m b h.val

/-- **Original complex maps induce the actual residual quotient transport.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m`, native quotient mapping uses
the right target homology map and the proved original restricted-image containment.

Source: earned original right-image containment and native `Submodule.mapQ`.
-/
def jointExactHomologyResidualMap :
    ((coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) →ₗ[A]
    ((coefficientHomologyFunctor (r.map G) m).obj (T.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r T m) :=
  (jointExactHomologyRightKernelImage F G r S m).mapQ _
    ((coefficientHomologyFunctor (r.map G) m).map
      ((exactCoefficientFunctor G).mapShortComplex.map b)).hom
    (jointExactHomologyRightKernelImage_map F G r b m)

/-- **The actual residual quotient map retains each original right target vector.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,y`, the image of `[y]` is the
class of its actual right target homology image, with the original restricted images retained.

Source: native quotient map representative formula for the actual right target map.
-/
theorem jointExactHomologyResidualMap_mk
    (y : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyResidualMap F G r b m (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        (((coefficientHomologyFunctor (r.map G) m).map
          ((exactCoefficientFunctor G).mapShortComplex.map b)).hom y) := rfl

/-- **The actual right-coordinate class map commutes with original joint quotient transport.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,y`, the actual left target map
preserves zero and the right target map transports `y`, giving the native quotient square.

Source: original product homology map and native right-coordinate quotient representatives.
-/
theorem jointExactHomologyRightClassMap_naturality
    (y : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyCokernelMap F G r b m (jointExactHomologyRightClassMap F G r S m y) =
      jointExactHomologyRightClassMap F G r T m
        (((coefficientHomologyFunctor (r.map G) m).map
          ((exactCoefficientFunctor G).mapShortComplex.map b)).hom y) := by
  change (jointExactHomologyLinearMap F G r T m).range.mkQ
    (jointExactHomologyTargetMap F G r b m (0, y)) =
      (jointExactHomologyLinearMap F G r T m).range.mkQ
        (0, ((coefficientHomologyFunctor (r.map G) m).map
          ((exactCoefficientFunctor G).mapShortComplex.map b)).hom y)
  congr 1
  apply Prod.ext
  · exact map_zero ((coefficientHomologyFunctor (r.map F) m).map
      ((exactCoefficientFunctor F).mapShortComplex.map b)).hom
  · rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
