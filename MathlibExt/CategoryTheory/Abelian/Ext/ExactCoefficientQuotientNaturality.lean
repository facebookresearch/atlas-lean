/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientDiagramFunctor
public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionExactFunctorComposition

/-!
# Native exact-functor naturality of original obstruction quotient maps

The published exact quotient map is natural for the original paired-diagram
maps. The proof retains the original killed-class representatives and uses the
native exact-functor/source-kernel coefficient square. Independent source and
target Ext worlds are kept throughout; no expected comparison map is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y)

/-- **The actual exact quotient map is natural for every original paired-diagram morphism.**
For exact `F`, original `b:S→T`, source retract `r`, and degree `m`,
\(F_Q Q_C(b)=Q_D(Fb)F_Q\), using the actual native source and target quotient groups.

Source: original quotient representative maps and native exact-functor coefficient naturality.
-/
theorem exactQuotientMap_naturality {S T : KernelObstructionDiagram C}
    (b : S ⟶ T) (m : ℕ) (z : (quotientFunctor r m).obj S) :
    exactQuotientMap F r T m (((quotientFunctor r m).map b).hom z) =
      ((quotientFunctor (r.map F) m).map (exactDiagramMap F b)).hom
        (exactQuotientMap F r S m z) := by
  refine Quotient.inductionOn' z ?_
  intro k
  change exactQuotientMap F r T m
      (SourceKernelObstruction.quotientSequenceMap r S.i S.p S.j S.q T.i T.p T.j T.q
        S.ip S.jq T.ip T.jq b.val.1 b.val.2 b.property S.firstExact T.firstExact m
        (QuotientAddGroup.mk k)) =
    SourceKernelObstruction.quotientSequenceMap (r.map F)
      (F.map S.i) (F.map S.p) (F.map S.j) (F.map S.q)
      (F.map T.i) (F.map T.p) (F.map T.j) (F.map T.q)
      (exactDiagram F S).ip (exactDiagram F S).jq
      (exactDiagram F T).ip (exactDiagram F T).jq
      (F.mapShortComplex.map b.val.1) (F.mapShortComplex.map b.val.2)
      (exactDiagramMap F b).property
      (exactDiagram F S).firstExact (exactDiagram F T).firstExact m
      (exactQuotientMap F r S m (QuotientAddGroup.mk k))
  rw [SourceKernelObstruction.quotientSequenceMap_mk, exactQuotientMap_mk,
    exactQuotientMap_mk, SourceKernelObstruction.quotientSequenceMap_mk]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  change sourceKernelMapExactFunctor F r m
      (sourceKernelCoefficient r m b.val.1.τ₂ k.val) =
    sourceKernelCoefficient (r.map F) m (F.map b.val.1.τ₂)
      (sourceKernelMapExactFunctor F r m k.val)
  exact sourceKernelMapExactFunctor_coefficient F r m b.val.1.τ₂ k.val

/-- **Exact quotient transport retains the actual composite original diagram map.**
For original `b:S→T`, `c:T→U`, the image of `Q_C(c)(Q_C(b)(z))` is the two actual
target quotient maps applied to `F_Q(z)`, in native composition order.

Source: the earned original-map exact quotient naturality twice.
-/
theorem exactQuotientMap_naturality_comp {S T U : KernelObstructionDiagram C}
    (b : S ⟶ T) (c : T ⟶ U) (m : ℕ) (z : (quotientFunctor r m).obj S) :
    exactQuotientMap F r U m
        (((quotientFunctor r m).map c).hom (((quotientFunctor r m).map b).hom z)) =
      ((quotientFunctor (r.map F) m).map (exactDiagramMap F c)).hom
        (((quotientFunctor (r.map F) m).map (exactDiagramMap F b)).hom
          (exactQuotientMap F r S m z)) := by
  rw [exactQuotientMap_naturality, exactQuotientMap_naturality]

/-- **Actual exact quotient transport keeps the original coefficient action square.**
For original `ρ:A→End S`, exact `F`, and `a:A`,
\(F_Q(\rho(a)z)=F_*(\rho(a))F_Q(z)\) on the actual independent Ext-world quotient groups.

Source: earned exact quotient naturality at the original coefficient endomorphism.
-/
theorem exactQuotientMap_coefficient {A : Type*} [Ring A]
    (S : CoefficientObstructionDiagram C A) (m : ℕ) (a : A)
    (z : coefficientObject r S m) :
    exactQuotientMap F r S.diagram m
        (quotientCoefficient r S.diagram S.coefficient m a z) =
      quotientCoefficient (r.map F) (exactCoefficientObject F S).diagram
        (exactCoefficientObject F S).coefficient m a (exactQuotientMap F r S.diagram m z) :=
  exactQuotientMap_naturality F r (S.coefficient a).asHom m z

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
