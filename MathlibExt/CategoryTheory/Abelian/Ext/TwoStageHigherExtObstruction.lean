/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndHigherLiftFunctorLaws
public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyTwoStageFunctor

/-!
# Higher coefficient Ext obstructions of the actual two-stage sequence

The published two-stage sequence is natively short exact. Its actual extension
class therefore gives the canonical source-End-linear higher boundary and
lift-image quotient. The original Ext degree `m` and higher coefficient Ext
degree `n` are independent. The coefficient-module category has its explicitly
displayed `HasExt` environment; no global dimension, flatness, or expected
comparison isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA wH

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  [HasExt.{wH} (ModuleCat.{max wD wE} A)]
  (M : ModuleCat.{max wD wE} A)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m n : ℕ)

/-- **The actual two-stage extension gives its canonical higher source-End-linear boundary.**
For actual `F,G,r,S,m`, coefficient source `M` in the displayed module category,
and higher degree `n`, the boundary uses the earned native two-stage short exact sequence.

Source: published two-stage short exactness and the canonical native short-exact Ext boundary.
-/
def twoStageHigherExtBoundary :
    SourceEnd.object M n (jointExactHomologyTwoStageSequence F G r S m).X₃ ⟶
      SourceEnd.object M (n + 1) (jointExactHomologyTwoStageSequence F G r S m).X₁ :=
  SourceEnd.shortExactBoundary M (jointExactHomologyTwoStageSequence F G r S m)
    (jointExactHomologyTwoStageSequence_shortExact F G r S m) n

/-- **The actual higher two-stage boundary retains the original extension-class product.**
For actual `F,G,r,M,S,m,n,α`, its value is the native degree-raising Yoneda
product with the earned two-stage sequence's actual extension class.

Source: actual canonical source-End boundary representative formula.
-/
theorem twoStageHigherExtBoundary_apply
    (α : Ext M (jointExactHomologyTwoStageSequence F G r S m).X₃ n) :
    (twoStageHigherExtBoundary F G r M S m n).hom α =
      α.comp (jointExactHomologyTwoStageSequence_shortExact F G r S m).extClass rfl := rfl

/-- **Higher two-stage boundary zero is an actual Ext lift through the primary projection.**
For actual `F,G,r,M,S,m,n,α`, zero means an original degree `n` coefficient Ext
class into the actual joint cokernel module lifts `α` through the native primary arrow.

Source: earned two-stage native short exactness and covariant Ext lifting.
-/
theorem twoStageHigherExtBoundary_zero_iff
    (α : Ext M (jointExactHomologyTwoStageSequence F G r S m).X₃ n) :
    (twoStageHigherExtBoundary F G r M S m n).hom α = 0 ↔
      ∃ β : Ext M (jointExactHomologyTwoStageSequence F G r S m).X₂ n,
        β.comp (Ext.mk₀ (jointExactHomologyTwoStageSequence F G r S m).g) (add_zero n) = α :=
  SourceEnd.shortExactBoundary_zero_iff M (jointExactHomologyTwoStageSequence F G r S m)
    (jointExactHomologyTwoStageSequence_shortExact F G r S m) n α

/-- **Original coefficient-complex maps retain the actual higher two-stage boundary square.**
For actual `F,G,r,M,S,m,n,b:S→T,α`, native sequence-map third and first arrows
give the higher Ext target maps; the boundary square is earned from actual
extension-class naturality.

Source: published native two-stage sequence map and canonical higher boundary naturality.
-/
theorem twoStageHigherExtBoundary_naturality
    {T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T)
    (α : Ext M (jointExactHomologyTwoStageSequence F G r S m).X₃ n) :
    (twoStageHigherExtBoundary F G r M T m n).hom
      (((SourceEnd.functor M n).map (jointExactHomologyTwoStageSequenceMap F G r b m).τ₃).hom α) =
        ((SourceEnd.functor M (n + 1)).map
          (jointExactHomologyTwoStageSequenceMap F G r b m).τ₁).hom
            ((twoStageHigherExtBoundary F G r M S m n).hom α) :=
  SourceEnd.shortExactBoundary_naturality M (jointExactHomologyTwoStageSequence F G r S m)
    (jointExactHomologyTwoStageSequence_shortExact F G r S m) n
    (jointExactHomologyTwoStageSequence_shortExact F G r T m)
    (jointExactHomologyTwoStageSequenceMap F G r b m) α

/-- **Actual higher two-stage lift quotients form a composed original-complex functor.**
For actual `F,G,r,M,m,n`, this is the published two-stage sequence functor
followed by the canonical source-End lift-image quotient-coordinate functor.

Source: actual two-stage sequence functor and earned higher lift quotient functor.
-/
def twoStageHigherExtLiftFunctor :
    ShortComplex (CoefficientObstructionDiagram C A) ⥤ ModuleCat.{wH} (End M)ᵐᵒᵖ :=
  jointExactHomologyTwoStageFunctor F G r m ⋙ SourceEnd.shortExactLiftQuotientFunctor M n

/-- **The actual higher two-stage identity lift quotient detects a section of the primary arrow.**
For actual `F,G,r,S,m`, the degree-zero identity coefficient Ext class is an
actual projection lift exactly when the native primary arrow has a section.

Source: earned native two-stage short exactness and canonical identity lift criterion.
-/
theorem twoStageHigherExtIdentity_zero_iff_section :
    (Submodule.Quotient.mk (Ext.mk₀ (𝟙 (jointExactHomologyTwoStageSequence F G r S m).X₃)) :
      SourceEnd.shortExactLiftQuotient (jointExactHomologyTwoStageSequence F G r S m).X₃
        (jointExactHomologyTwoStageSequence F G r S m) 0) = 0 ↔
      ∃ s : (jointExactHomologyTwoStageSequence F G r S m).X₃ ⟶
          (jointExactHomologyTwoStageSequence F G r S m).X₂,
        s ≫ (jointExactHomologyTwoStageSequence F G r S m).g =
          𝟙 (jointExactHomologyTwoStageSequence F G r S m).X₃ :=
  SourceEnd.shortExactLiftQuotient_identity_zero_iff_section
    (jointExactHomologyTwoStageSequence F G r S m)
    (jointExactHomologyTwoStageSequence_shortExact F G r S m)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
