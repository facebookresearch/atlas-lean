/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientQuotientNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionSemilinear

/-!
# Actual linear and semilinear exact-functor quotient transports

The native exact quotient map is linear for the actual coefficient representation.
For an original diagram map over a ring homomorphism, its native additive quotient
map followed by exact transport is semilinear across independent Ext worlds.
No desired linear map or isomorphism is an input to either construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA uB

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} {B : Type uB} [Ring A] [Ring B]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y)

/-- **The actual exact quotient transport is linear for its original coefficient module action.**
For exact `F`, original `S` over `A`, source `r`, and degree `m`,
\(Q_C^m(S)\to Q_D^m(FS)\) is the native exact quotient map, linear by the earned
original coefficient square. Source and target Ext universes remain independent.

Source: actual native exact quotient map and its proved coefficient naturality.
-/
def exactCoefficientLinearMap (S : CoefficientObstructionDiagram C A) (m : ℕ) :
    coefficientObject r S m →ₗ[A] coefficientObject (r.map F) (exactCoefficientObject F S) m :=
  { exactQuotientMap F r S.diagram m with
    map_smul' := fun a z => exactQuotientMap_coefficient F r S m a z }

/-- **The linear exact coefficient map retains its original native additive transport.**
For original `F,S,r,m` and `z`, its value is the published actual `exactQuotientMap(z)`.

Source: the actual native additive map underlying the earned linear refinement.
-/
theorem exactCoefficientLinearMap_apply (S : CoefficientObstructionDiagram C A)
    (m : ℕ) (z : coefficientObject r S m) :
    exactCoefficientLinearMap F r S m z = exactQuotientMap F r S.diagram m z := rfl

/-- **The actual linear exact coefficient maps are natural for original intertwining diagrams.**
For original `b:S→T` over `A`, \(F_Q Q_C(b)=Q_D(Fb)F_Q\) as actual linear maps
between the independent source and target coefficient module carriers.

Source: the earned original paired-map exact quotient naturality.
-/
theorem exactCoefficientLinearMap_naturality
    {S T : CoefficientObstructionDiagram C A} (b : S ⟶ T) (m : ℕ)
    (z : coefficientObject r S m) :
    exactCoefficientLinearMap F r T m ((coefficientMap r b m).hom z) =
      (coefficientMap (r.map F) (exactCoefficientMap F b) m).hom
        (exactCoefficientLinearMap F r S m z) :=
  exactQuotientMap_naturality F r b.map m z

/-- **An original ring-change diagram map has its actual semilinear exact transport.**
For `χ:A→B` and original `b:S→Resχ T`, the map is
\(F_Q Q_C(b):Q_C^m(S)\to Q_D^m(FT)\), semilinear over `χ` by the original
coefficient square and the earned exact linear map at `T`.

Source: actual native original quotient mapping followed by exact-functor transport.
-/
def exactCoefficientSemilinearMap (χ : A →+* B)
    {S : CoefficientObstructionDiagram C A} {T : CoefficientObstructionDiagram C B}
    (b : S ⟶ restrictObject χ T) (m : ℕ) :
    coefficientObject r S m →ₛₗ[χ]
      coefficientObject (r.map F) (exactCoefficientObject F T) m :=
  { (exactQuotientMap F r T.diagram m).comp (((quotientFunctor r m).map b.map).hom) with
    map_smul' := fun a z => by
      change exactCoefficientLinearMap F r T m
          ((semilinearMorphism r χ b m).hom (a • z)) = _
      rw [semilinearMorphism_smul]
      exact (exactCoefficientLinearMap F r T m).map_smul (χ a) _ }

/-- **The actual semilinear exact map retains its original ring-change quotient representative.**
For original `F,r,χ,b,m,z`, its value is \(F_Q(Q_C(b)(z))\).

Source: the actual additive quotient composite underlying the semilinear refinement.
-/
theorem exactCoefficientSemilinearMap_apply (χ : A →+* B)
    {S : CoefficientObstructionDiagram C A} {T : CoefficientObstructionDiagram C B}
    (b : S ⟶ restrictObject χ T) (m : ℕ) (z : coefficientObject r S m) :
    exactCoefficientSemilinearMap F r χ b m z =
      exactQuotientMap F r T.diagram m (((quotientFunctor r m).map b.map).hom z) := rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
