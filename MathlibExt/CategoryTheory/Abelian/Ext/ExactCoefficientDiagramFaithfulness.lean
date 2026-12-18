/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientDiagramFunctor

/-!
# Faithful exact transport of original coefficient diagrams

Faithfulness of the original exact functor is used only on the six actual
sequence-map components. It gives faithfulness of the whole original paired
diagram and coefficient-diagram functors. No faithfulness of their Ext quotient
maps or homology comparisons is asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC uD vD uA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.Faithful] {A : Type uA} [Ring A]

/-- **Faithful exact transport reflects equality of original paired diagram morphisms.**
For original `b,c:S→T`, equality of their actual exact-diagram images gives equality
of each original sequence component by native `F.map_injective`.

Source: the original six paired-map components and actual functor faithfulness.
-/
instance : (exactDiagramFunctor F).Faithful where
  map_injective {S T} b c h := by
    have h₁ := congrArg (fun f : KernelObstructionDiagram.exactDiagram F S ⟶
      KernelObstructionDiagram.exactDiagram F T => f.val.1) h
    have h₂ := congrArg (fun f : KernelObstructionDiagram.exactDiagram F S ⟶
      KernelObstructionDiagram.exactDiagram F T => f.val.2) h
    apply Subtype.ext
    apply Prod.ext
    · apply ShortComplex.Hom.ext
      · apply F.map_injective; exact congrArg (fun f => f.τ₁) h₁
      · apply F.map_injective; exact congrArg (fun f => f.τ₂) h₁
      · apply F.map_injective; exact congrArg (fun f => f.τ₃) h₁
    · apply ShortComplex.Hom.ext
      · apply F.map_injective; exact congrArg (fun f => f.τ₁) h₂
      · apply F.map_injective; exact congrArg (fun f => f.τ₂) h₂
      · apply F.map_injective; exact congrArg (fun f => f.τ₃) h₂

/-- **Faithful exact coefficient transport reflects the actual original intertwining map.**
For original coefficient diagrams over `A`, their underlying paired-map images are
faithful, so the original coefficient morphisms are determined by the transported maps.

Source: original coefficient-map extensionality and actual paired-diagram faithfulness.
-/
instance : (exactCoefficientFunctor (A := A) F).Faithful where
  map_injective {S T} b c h := by
    apply Hom.ext
    apply (exactDiagramFunctor F).map_injective
    exact congrArg (fun f : exactCoefficientObject F S ⟶ exactCoefficientObject F T => f.map) h

/-- **A nonzero original coefficient morphism stays nonzero under faithful exact transport.**
For original `b:S→T` over `A`, its exact coefficient-diagram image is nonzero
when `b` is nonzero. This is a statement about original diagrams, not Ext quotients.

Source: actual faithful additive coefficient functor on the original maps.
-/
theorem exactCoefficientMap_ne_zero {S T : CoefficientObstructionDiagram C A}
    (b : S ⟶ T) (hb : b ≠ 0) : exactCoefficientMap F b ≠ 0 := by
  intro h
  apply hb
  apply (exactCoefficientFunctor (A := A) F).map_injective
  simpa only [Functor.map_zero] using h

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
