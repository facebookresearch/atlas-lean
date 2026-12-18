/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientLinearTransport
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Independent-world exact coefficient module transport in a native common universe

The actual exact coefficient linear map has independent source/target Ext
carriers. Native module `uliftFunctor` places both in their common universe.
The resulting module morphism and natural transformation use only the original
linear map and native ULift linear equivalences; no universe equality or desired
module comparison is assumed.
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
  {X Y : C} (r : Retract X Y)

/-- **Independent source/target Ext worlds give their actual native common-universe module map.**
For exact `F`, original coefficient diagram `S` over `A`, source `r`, and degree `m`,
the map \(ULift(Q_C^m(S))\to ULift(Q_D^m(FS))\) uses the original exact coefficient
linear map, with carriers in `max wC wD`.

Source: actual exact coefficient linear transport and native module ULift equivalences.
-/
def jointExactCoefficientMap (S : CoefficientObstructionDiagram C A) (m : ℕ) :
    (ModuleCat.uliftFunctor.{wD, wC} A).obj (coefficientObject r S m) ⟶
      (ModuleCat.uliftFunctor.{wC, wD} A).obj
        (coefficientObject (r.map F) (exactCoefficientObject F S) m) :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((exactCoefficientLinearMap F r S m).comp ULift.moduleEquiv.toLinearMap))

/-- **The common-universe exact module map retains the actual original quotient reader.**
For original `F,S,r,m` and `z`,
\(F_Q^{ULift}(up(z))=up(F_Q(z))\).

Source: native ULift linear equivalences and the actual exact coefficient linear map.
-/
theorem jointExactCoefficientMap_up (S : CoefficientObstructionDiagram C A)
    (m : ℕ) (z : coefficientObject r S m) :
    (jointExactCoefficientMap F r S m).hom (ULift.up z) =
      ULift.up (exactCoefficientLinearMap F r S m z) := rfl

/-- **The actual common-universe map reads down to the native original exact quotient map.**
For original `F,S,r,m` and lifted vector `z`, its output reads
\(down(F_Q^{ULift}(z))=F_Q(down(z))\).

Source: the original exact coefficient reader and native ULift down/up coordinates.
-/
theorem jointExactCoefficientMap_down (S : CoefficientObstructionDiagram C A) (m : ℕ)
    (z : (ModuleCat.uliftFunctor.{wD, wC} A).obj (coefficientObject r S m)) :
    ((jointExactCoefficientMap F r S m).hom z).down =
      exactCoefficientLinearMap F r S m z.down := rfl

/-- **The actual common-universe map commutes with original coefficient-module scalars.**
For original `F,S,r,m`, `a:A`, and lifted original vector `z`,
\(F_Q^{ULift}(a z)=aF_Q^{ULift}(z)\), using the same original coefficient representation.

Source: the earned exact coefficient linear map and native module ULift scalar structure.
-/
theorem jointExactCoefficientMap_smul (S : CoefficientObstructionDiagram C A) (m : ℕ)
    (a : A) (z : (ModuleCat.uliftFunctor.{wD, wC} A).obj (coefficientObject r S m)) :
    (jointExactCoefficientMap F r S m).hom (a • z) =
      a • (jointExactCoefficientMap F r S m).hom z :=
  (jointExactCoefficientMap F r S m).hom.map_smul a z

/-- **The actual common-universe exact coefficient transport is natural for original diagram maps.**
For exact `F`, source `r`, and degree `m`, it is a natural transformation from the
published source coefficient functor followed by native ULift to the exact target
coefficient functor followed by its native ULift. No raw carrier universes are identified.

Source: original exact coefficient quotient naturality and explicit native common-universe lifts.
-/
def jointExactCoefficientTransformation (m : ℕ) :
    coefficientFunctor (A := A) r m ⋙ ModuleCat.uliftFunctor.{wD, wC} A ⟶
      exactCoefficientFunctor F ⋙ coefficientFunctor (r.map F) m ⋙
        ModuleCat.uliftFunctor.{wC, wD} A where
  app S := jointExactCoefficientMap F r S m
  naturality {S T} b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply ULift.ext
    change exactCoefficientLinearMap F r T m ((coefficientMap r b m).hom z.down) =
      (coefficientMap (r.map F) (exactCoefficientMap F b) m).hom
        (exactCoefficientLinearMap F r S m z.down)
    exact exactCoefficientLinearMap_naturality F r b m z.down

/-- **The common-universe original diagram square keeps the actual quotient reader.**
For original `b:S→T`, the two module-category paths agree in the native common
universe, using only the actual source/target quotient maps and exact coefficient transport.

Source: naturality of the actual independent-world module transformation.
-/
theorem jointExactCoefficientMap_naturality
    {S T : CoefficientObstructionDiagram C A} (b : S ⟶ T) (m : ℕ) :
    (ModuleCat.uliftFunctor.{wD, wC} A).map (coefficientMap r b m) ≫
        jointExactCoefficientMap F r T m =
      jointExactCoefficientMap F r S m ≫
        (ModuleCat.uliftFunctor.{wC, wD} A).map
          (coefficientMap (r.map F) (exactCoefficientMap F b) m) :=
  (jointExactCoefficientTransformation F r m).naturality b

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
