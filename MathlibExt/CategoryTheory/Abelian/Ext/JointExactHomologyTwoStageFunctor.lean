/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyTwoStageSequenceNaturality

/-!
# Actual two-stage short exact-sequence functor

The earned right-residual/joint-cokernel/left-cokernel sequences form a native
short-complex-valued functor on original coefficient complexes. Every object
is short exact by the actual original image/kernel witnesses. The original
complex maps retain both target worlds, with no left-surjective datum or
expected residual-comparison isomorphism supplied to the functor.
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
  {X Y : C} (r : Retract X Y) (m : ℕ)

/-- **Actual two-stage sequences form a native functor on original coefficient complexes.**
For coefficient ring `A`, actual `F,G,r,m`, its objects and maps use the earned
right residual inclusion and primary projection, with the independent target-world charts.

Source: actual native two-stage sequences and proved original identity/composition maps.
-/
def jointExactHomologyTwoStageFunctor :
    ShortComplex (CoefficientObstructionDiagram C A) ⥤ ShortComplex (ModuleCat.{max wD wE} A) where
  obj S := jointExactHomologyTwoStageSequence F G r S m
  map b := jointExactHomologyTwoStageSequenceMap F G r b m
  map_id S := jointExactHomologyTwoStageSequenceMap_id F G r m S
  map_comp b c := jointExactHomologyTwoStageSequenceMap_comp F G r b m c

/-- **Every actual two-stage functor object is a native short exact sequence.**
For coefficient ring `A`, actual `F,G,r,m,S`, this object has the earned
residual inclusion mono, primary projection epi, and their actual image/kernel equality.

Source: the proved original two-stage native short exact-sequence theorem.
-/
theorem jointExactHomologyTwoStageFunctor_shortExact
    (S : ShortComplex (CoefficientObstructionDiagram C A)) :
    ((jointExactHomologyTwoStageFunctor F G r m).obj S).ShortExact :=
  jointExactHomologyTwoStageSequence_shortExact F G r S m

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
