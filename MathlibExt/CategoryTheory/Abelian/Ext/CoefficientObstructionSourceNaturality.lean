/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionKernelCokernel
public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionSourceRetractMaps

/-!
# Source-retract naturality of actual coefficient obstruction modules

The published source quotient map is natural for every original compatible
diagram map. This is proved on the original killed-class representatives by the
native source-kernel coefficient square. Specializing to the actual ring action
then earns linearity and a module-valued natural transformation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} (a : RetractArrow f g)

/-- **The actual source quotient comparison is natural for original diagram maps.**
For an actual source retract arrow `a`, original diagram map `b:S→T`, and degree
`m`, the two original maps satisfy \(Q_{a.left}(b)Q(a)_S=Q(a)_TQ_{a.right}(b)\).

Source: the native source-kernel coefficient square on original representatives.
-/
theorem sourceQuotientMap_naturality {S T : KernelObstructionDiagram C}
    (b : S ⟶ T) (m : ℕ) (z : (quotientFunctor a.right m).obj S) :
    sourceQuotientMap a T m (((quotientFunctor a.right m).map b).hom z) =
      ((quotientFunctor a.left m).map b).hom (sourceQuotientMap a S m z) := by
  refine Quotient.inductionOn' z ?_
  intro k
  change sourceQuotientMap a T m
      (SourceKernelObstruction.quotientSequenceMap a.right S.i S.p S.j S.q
        T.i T.p T.j T.q S.ip S.jq T.ip T.jq b.val.1 b.val.2 b.property
        S.firstExact T.firstExact m (QuotientAddGroup.mk k)) =
    SourceKernelObstruction.quotientSequenceMap a.left S.i S.p S.j S.q
      T.i T.p T.j T.q S.ip S.jq T.ip T.jq b.val.1 b.val.2 b.property
      S.firstExact T.firstExact m (sourceQuotientMap a S m (QuotientAddGroup.mk k))
  rw [SourceKernelObstruction.quotientSequenceMap_mk, sourceQuotientMap_mk,
    sourceQuotientMap_mk, SourceKernelObstruction.quotientSequenceMap_mk]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  change sourceKernelComparison a m
      (sourceKernelCoefficient a.right m b.val.1.τ₂ k.val) =
    sourceKernelCoefficient a.left m b.val.1.τ₂ (sourceKernelComparison a m k.val)
  exact (sourceKernelComparison_coefficient a m b.val.1.τ₂ k.val).symm

/-- **Actual source quotient comparisons form an additive-group natural transformation.**
For a source retract arrow `a`, its components are the published original maps
\(Q_{a.right}^m(S)\to Q_{a.left}^m(S)\).

Source: the original source quotient map and its diagram naturality.
-/
def sourceQuotientTransformation (m : ℕ) :
    quotientFunctor a.right m ⟶ quotientFunctor a.left m where
  app S := AddCommGrpCat.ofHom (sourceQuotientMap a S m)
  naturality b := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact sourceQuotientMap_naturality a b m

variable {A : Type uA} [Ring A]

/-- **The original source quotient comparison is linear for the actual coefficient action.**
For an actual coefficient diagram `S` over `A`, source arrow `a`, and degree `m`,
the underlying map is the published \(Q(a)_S\). Its scalar square is the original
diagram naturality at each actual coefficient endomorphism `S.coefficient c`.

Source: the earned source quotient naturality and published coefficient module action.
-/
def sourceModuleMap (S : CoefficientObstructionDiagram C A) (m : ℕ) :
    coefficientObject a.right S m ⟶ coefficientObject a.left S m :=
  ModuleCat.ofHom
    { sourceQuotientMap a S.diagram m with
      map_smul' := fun c z => sourceQuotientMap_naturality a
        (S.coefficient c).asHom m z }

/-- **The actual source module comparison keeps the original quotient representative.**
For an original class `z`, its value is \(Q(a)_S(z)\).

Source: the published source quotient map underlying the native linear refinement.
-/
theorem sourceModuleMap_apply (S : CoefficientObstructionDiagram C A)
    (m : ℕ) (z : coefficientObject a.right S m) :
    (sourceModuleMap a S m).hom z = sourceQuotientMap a S.diagram m z := rfl

/-- **Source module comparisons commute with every original coefficient diagram map.**
For original `b:S→T`, \(Q_{a.left}(b)Q(a)_S=Q(a)_TQ_{a.right}(b)\)
holds as an equality of native `A`-linear morphisms.

Source: actual source quotient naturality on every original quotient class.
-/
theorem sourceModuleMap_naturality {S T : CoefficientObstructionDiagram C A}
    (b : S ⟶ T) (m : ℕ) :
    coefficientMap a.right b m ≫ sourceModuleMap a T m =
      sourceModuleMap a S m ≫ coefficientMap a.left b m := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact sourceQuotientMap_naturality a b.map m

/-- **The actual source comparisons form a module-valued natural transformation.**
For a source retract arrow `a`, degree `m`, and the original coefficient ring `A`,
\(Q_{a.right,A}^m\Rightarrow Q_{a.left,A}^m\) has the actual source quotient components.

Source: original source comparison, coefficient linearity, and diagram naturality.
-/
def sourceModuleTransformation (m : ℕ) :
    coefficientFunctor a.right m ⟶ coefficientFunctor a.left m where
  app S := sourceModuleMap a S m
  naturality b := sourceModuleMap_naturality a b m

/-- **The actual source module comparison commutes with scalar restriction charts.**
For `χ:B→A` and original `S` over `A`, both paths retain the original source
quotient comparison on the same quotient groups.

Source: the native identity-group restriction charts and actual source module map.
-/
theorem sourceModuleMap_restrict {B : Type*} [Ring B] (χ : B →+* A)
    (S : CoefficientObstructionDiagram C A) (m : ℕ) :
    sourceModuleMap a (restrictObject χ S) m ≫
        (restrictModuleIso a.left χ S m).hom =
      (restrictModuleIso a.right χ S m).hom ≫
        (ModuleCat.restrictScalars χ).map (sourceModuleMap a S m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
