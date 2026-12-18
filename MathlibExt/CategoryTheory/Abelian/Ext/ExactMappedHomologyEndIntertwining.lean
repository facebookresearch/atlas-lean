/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyComposition
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyEndObstruction

/-!
# Actual original End intertwining of raw exact homology maps

The source and exact target coefficient homology functors use the canonical
additive-functor End ring maps on original complex endomorphisms. Actual raw
exact homology naturality intertwines the two operators. Original operator
kernels and noncommutative products/commutators are transported without an
expected target operator or scalar-module factory as input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y) (m : ℕ)

local instance : (coefficientHomologyFunctor (A := A) r m).Additive :=
  coefficientHomologyFunctor_isAdditive r m

local instance : (coefficientHomologyFunctor (A := A) (r.map F) m).Additive :=
  coefficientHomologyFunctor_isAdditive (r.map F) m

local instance : ((exactCoefficientFunctor (A := A) F).mapShortComplex).Additive where
  map_add := by
    intro S T b c
    apply ShortComplex.Hom.ext
    all_goals exact (exactCoefficientFunctor F).map_add

variable (S : ShortComplex (CoefficientObstructionDiagram C A)) (e : End S)

/-- **The actual raw exact homology map intertwines the original canonical End operators.**
For original `F,S,e,r,m,h`, \(F_H(H_C(e)h)=H_D(F(e))F_H(h)\), with both
operators obtained from the native additive-functor End ring maps.

Source: earned original raw exact homology naturality and canonical End operator carriers.
-/
theorem exactCoefficientHomologyLinearMap_End
    (h : (coefficientHomologyFunctor r m).obj S) :
    exactCoefficientHomologyLinearMap F r S m
        (((coefficientHomologyFunctor r m).mapEndRingHom S e).asHom.hom h) =
      (((exactCoefficientFunctor F).mapShortComplex ⋙
        coefficientHomologyFunctor (r.map F) m).mapEndRingHom
         S e).asHom.hom (exactCoefficientHomologyLinearMap F r S m h) :=
  exactCoefficientHomologyLinearMap_naturality F r S m e.asHom h

/-- **The actual raw exact homology map transports original End-kernel vectors.**
For original `F,S,e,r,m,h` with `H_C(e)h=0`, the actual mapped target operator
kills `F_H(h)`. No target kernel membership is a construction hypothesis.

Source: earned canonical End intertwining and native linear-map zero preservation.
-/
theorem exactCoefficientHomologyLinearMap_End_kernel
    (h : (coefficientHomologyFunctor r m).obj S)
    (he : ((coefficientHomologyFunctor r m).mapEndRingHom S e).asHom.hom h = 0) :
    (((exactCoefficientFunctor F).mapShortComplex ⋙
        coefficientHomologyFunctor (r.map F) m).mapEndRingHom
       S e).asHom.hom (exactCoefficientHomologyLinearMap F r S m h) = 0 := by
  rw [← exactCoefficientHomologyLinearMap_End, he, map_zero]

/-- **Actual original End products retain their noncommutative order under exact
homology transport.**
For original `F,S,e,d,r,m,h`, the map intertwines the original product `e*d`,
which acts as `H(e)∘H(d)`, without a commutation hypothesis.

Source: actual End intertwining and canonical additive-functor ring multiplication.
-/
theorem exactCoefficientHomologyLinearMap_End_product (d : End S)
    (h : (coefficientHomologyFunctor r m).obj S) :
    exactCoefficientHomologyLinearMap F r S m
        (((coefficientHomologyFunctor r m).mapEndRingHom S (e * d)).asHom.hom h) =
      (((exactCoefficientFunctor F).mapShortComplex ⋙
        coefficientHomologyFunctor (r.map F) m).mapEndRingHom
         S e).asHom.hom
        ((((exactCoefficientFunctor F).mapShortComplex ⋙
        coefficientHomologyFunctor (r.map F) m).mapEndRingHom
           S d).asHom.hom (exactCoefficientHomologyLinearMap F r S m h)) := by
  rw [exactCoefficientHomologyLinearMap_End, map_mul] <;> rfl

/-- **The actual raw exact homology map intertwines original noncommutative End commutators.**
For original `F,S,e,d,r,m,h`, it carries the source action of `e*d-d*e` to the
actual target commutator action of the two original mapped End operators.

Source: actual End intertwining and canonical native additive-functor ring maps.
-/
theorem exactCoefficientHomologyLinearMap_End_commutator (d : End S)
    (h : (coefficientHomologyFunctor r m).obj S) :
    exactCoefficientHomologyLinearMap F r S m
        (((coefficientHomologyFunctor r m).mapEndRingHom S (e * d - d * e)).asHom.hom h) =
      (((exactCoefficientFunctor F).mapShortComplex ⋙
        coefficientHomologyFunctor (r.map F) m).mapEndRingHom
         S (e * d - d * e)).asHom.hom
        (exactCoefficientHomologyLinearMap F r S m h) :=
  exactCoefficientHomologyLinearMap_End F r m S (e * d - d * e) h

/-- **Actual exact End intertwining retains the original coefficient scalars.**
For original `F,S,e,r,m`, `a:A`, and vector `h`, both End/exact paths give the same
actual target coefficient multiple, by their native linear module maps.

Source: earned original End square and the native coefficient-module scalar laws.
-/
theorem exactCoefficientHomologyLinearMap_End_smul (a : A)
    (h : (coefficientHomologyFunctor r m).obj S) :
    exactCoefficientHomologyLinearMap F r S m
        (((coefficientHomologyFunctor r m).mapEndRingHom S e).asHom.hom (a • h)) =
      a • (((exactCoefficientFunctor F).mapShortComplex ⋙
        coefficientHomologyFunctor (r.map F) m).mapEndRingHom
         S e).asHom.hom (exactCoefficientHomologyLinearMap F r S m h) := by
  rw [map_smul, map_smul, exactCoefficientHomologyLinearMap_End]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
