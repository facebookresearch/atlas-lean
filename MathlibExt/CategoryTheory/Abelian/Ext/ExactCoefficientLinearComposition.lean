/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientLinearTransport
public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientDiagramComposition

/-!
# Original composition laws for exact coefficient linear and semilinear maps

The actual exact quotient map retains native identity and exact-functor
composition. An original ring-change diagram map can then compose with another
actual ring-change map after exact transport. The mixed law retains the two
native Ext worlds and actual ring homomorphisms; no assumed coefficient map or
composition witness is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA uB uR

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} {B : Type uB} {R : Type uR} [Ring A] [Ring B] [Ring R]
  {X Y : C} (r : Retract X Y)

/-- **Identity exact transport retains the actual original coefficient linear map.**
For original `S` over `A`, source `r`, and degree `m` in one fixed Ext world,
\(F_Q(\mathrm{id})(z)=z\). The general transport keeps independent worlds.

Source: the published native exact quotient identity law.
-/
theorem exactCoefficientLinearMap_id (S : CoefficientObstructionDiagram C A)
    (m : ℕ) (z : coefficientObject r S m) :
    exactCoefficientLinearMap (𝟭 C) r S m z = z :=
  exactQuotientMap_id r S.diagram m z

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Composed exact coefficient linear maps retain the actual three Ext worlds.**
For original `F:C→D`, `G:D→E`, `S,r,m`,
\((G F)_Q(z)=G_Q(F_Q(z))\), with the original transported coefficient representation.

Source: the published native exact quotient composition law and actual coefficient functors.
-/
theorem exactCoefficientLinearMap_comp (S : CoefficientObstructionDiagram C A)
    (m : ℕ) (z : coefficientObject r S m) :
    exactCoefficientLinearMap (F ⋙ G) r S m z =
      exactCoefficientLinearMap G (r.map F) (exactCoefficientObject F S) m
        (exactCoefficientLinearMap F r S m z) :=
  exactQuotientMap_comp (r := r) (S := S.diagram) (F := F) (G := G) m z

/-- **Original scalar restriction retains the actual raw exact coefficient reader.**
For exact `F`, original `S` over `B`, and `χ:A→B`, the source and target scalar
representations change, while the underlying exact quotient reader is unchanged.

Source: the original diagram-dependent native exact quotient map.
-/
theorem exactCoefficientLinearMap_restrict (χ : A →+* B)
    (S : CoefficientObstructionDiagram C B) (m : ℕ)
    (z : coefficientObject r (restrictObject χ S) m) :
    exactCoefficientLinearMap F r (restrictObject χ S) m z =
      exactCoefficientLinearMap F r S m z := rfl

/-- **Actual exact-functor and ring-change maps compose in the original coefficient order.**
For `χ:A→B`, `ψ:B→R`, original `b:S→Resχ T`, and actual
`c:F(T)→Resψ U`, exact transport by `G` of their original composite equals the
two original semilinear exact transports on every actual source quotient vector.

Source: original exact quotient naturality and native paired-map composition.
-/
theorem exactCoefficientSemilinearMap_mixed_comp (χ : A →+* B) (ψ : B →+* R)
    {S : CoefficientObstructionDiagram C A} {T : CoefficientObstructionDiagram C B}
    {U : CoefficientObstructionDiagram D R}
    (b : S ⟶ restrictObject χ T) (c : exactCoefficientObject F T ⟶ restrictObject ψ U)
    (m : ℕ) (z : coefficientObject r S m) :
    exactCoefficientSemilinearMap G (r.map F) (ψ.comp χ)
        (semilinearDiagramComp χ ψ (exactCoefficientMap F b) c) m
        (exactCoefficientLinearMap F r S m z) =
      exactCoefficientSemilinearMap G (r.map F) ψ c m
        (exactCoefficientSemilinearMap F r χ b m z) := by
  change exactQuotientMap G (r.map F) U.diagram m
      (((quotientFunctor (r.map F) m).map
        (exactDiagramMap F b.map ≫ c.map)).hom (exactQuotientMap F r S.diagram m z)) =
    exactQuotientMap G (r.map F) U.diagram m
      (((quotientFunctor (r.map F) m).map c.map).hom
        (exactQuotientMap F r T.diagram m (((quotientFunctor r m).map b.map).hom z)))
  rw [Functor.map_comp]
  change exactQuotientMap G (r.map F) U.diagram m
      (((quotientFunctor (r.map F) m).map c.map).hom
        (((quotientFunctor (r.map F) m).map (exactDiagramMap F b.map)).hom
          (exactQuotientMap F r S.diagram m z))) = _
  rw [exactQuotientMap_naturality]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
