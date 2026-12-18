/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyGraphQuotient
public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyCokernelNaturality

/-!
# Original-map naturality of the actual identity/exact graph quotient

The actual graph difference commutes with original homology maps because the
raw exact comparison is natural. Its earned quotient chart therefore commutes
with the actual joint homology-image quotient map. The identity coordinate is
normalized by the actual identity comparison law, without identifying a target
map by assumption or imposing faithfulness on the second exact functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **The actual graph difference commutes with original source and exact target homology maps.**
For original `G:C→D`, coefficient ring `A`, native `r:X ⊂ Y`, and `b:S→T`,
the difference of the two mapped coordinates is the target map of their original difference.

Source: actual raw exact homology naturality and native target linear subtraction.
-/
theorem jointExactHomologyGraphDifference_naturality
    (p : (coefficientHomologyFunctor r m).obj S ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyGraphDifference G r T m
      (((coefficientHomologyFunctor r m).map b).hom p.1,
        ((coefficientHomologyFunctor (r.map G) m).map
          ((exactCoefficientFunctor G).mapShortComplex.map b)).hom p.2) =
      ((coefficientHomologyFunctor (r.map G) m).map
        ((exactCoefficientFunctor G).mapShortComplex.map b)).hom
          (jointExactHomologyGraphDifference G r S m p) := by
  change ((coefficientHomologyFunctor (r.map G) m).map
    ((exactCoefficientFunctor G).mapShortComplex.map b)).hom p.2 -
      exactCoefficientHomologyLinearMap G r T m
        (((coefficientHomologyFunctor r m).map b).hom p.1) =
    ((coefficientHomologyFunctor (r.map G) m).map
      ((exactCoefficientFunctor G).mapShortComplex.map b)).hom
        (p.2 - exactCoefficientHomologyLinearMap G r S m p.1)
  rw [exactCoefficientHomologyLinearMap_naturality, map_sub]

/-- **The actual identity/exact graph quotient chart is natural for original complex maps.**
For original `G:C→D`, coefficient ring `A`, native `r:X ⊂ Y`, and `b:S→T`,
its earned difference chart intertwines joint quotient transport with the actual
target homology map.

Source: original joint quotient representatives, exact graph difference, and native identity law.
-/
theorem jointExactHomologyGraphQuotientEquiv_naturality
    (q : ((coefficientHomologyFunctor r m).obj S ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap (𝟭 C) G r S m).range) :
    jointExactHomologyGraphQuotientEquiv G r T m
      (jointExactHomologyCokernelMap (𝟭 C) G r b m q) =
        ((coefficientHomologyFunctor (r.map G) m).map
          ((exactCoefficientFunctor G).mapShortComplex.map b)).hom
            (jointExactHomologyGraphQuotientEquiv G r S m q) := by
  refine Quotient.inductionOn' q ?_
  intro p
  change jointExactHomologyGraphQuotientEquiv G r T m
    (Submodule.Quotient.mk (jointExactHomologyTargetMap (𝟭 C) G r b m p)) = _
  rw [jointExactHomologyGraphQuotientEquiv_mk, jointExactHomologyGraphQuotientEquiv_mk]
  have hi := exactCoefficientHomologyLinearMap_naturality (𝟭 C) r S m b p.1
  rw [exactCoefficientHomologyLinearMap_id, exactCoefficientHomologyLinearMap_id] at hi
  change ((coefficientHomologyFunctor (r.map G) m).map
    ((exactCoefficientFunctor G).mapShortComplex.map b)).hom p.2 -
      exactCoefficientHomologyLinearMap G r T m
        (((coefficientHomologyFunctor r m).map
          ((exactCoefficientFunctor (𝟭 C)).mapShortComplex.map b)).hom p.1) = _
  rw [← hi, exactCoefficientHomologyLinearMap_naturality, map_sub]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
