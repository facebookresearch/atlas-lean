/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.InfinitesimalModalities
public import MathlibExt.CategoryTheory.Cohesive.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Infinitesimal adjoint data compatible with cohesive adjoint strings

Let `C` and `R` carry cohesive adjoint strings over the same category `B`, with pieces, discrete
and global-sections functors `Π_C, Δ_C, Γ_C` and `Π_R, Δ_R, Γ_R`, and let `a : U ⊣ I` with
`U : C ⥤ R` and `I : R ⥤ C`. A pieces comparison `p : U ⋙ Π_R ≅ Π_C` transports the composite
adjunction `U ⋙ Π_R ⊣ Δ_R ⋙ I` to an adjunction `Π_C ⊣ Δ_R ⋙ I`, and uniqueness of right adjoints
gives the discrete comparison `Δ_R ⋙ I ≅ Δ_C`. Together with `p` it identifies the functor
`(U ⋙ Π_R) ⋙ (Δ_R ⋙ I)` of the composite monad with the ambient shape functor `Π_C ⋙ Δ_C`, carrying
the composite unit to the shape unit. The resulting comparison
`infinitesimalToShape a p : U ⋙ I ⟶ Π_C ⋙ Δ_C`, with components
`I.map (aR.unit.app (U.obj X))` (for `aR : Π_R ⊣ Δ_R`) followed by that identification, satisfies
`a.unit ≫ infinitesimalToShape a p = (shape C B).η`.

Dually, for `b : I ⊣ V` the composite `Δ_R ⋙ I ⊣ V ⋙ Γ_R`, transported along the discrete
comparison, gives the Gamma comparison `V ⋙ Γ_R ≅ Γ_C`, and
`flatToInfinitesimal a b p : Γ_C ⋙ Δ_C ⟶ V ⋙ I` satisfies
`flatToInfinitesimal a b p ≫ b.counit = (flat C B).ε`.

`InfinitesimalAdjointData L I U V` records an adjoint quadruple `L ⊣ U ⊣ I ⊣ V`, full
faithfulness of `I`, finite-product preservation by `L` and a pieces comparison. The left-exact
modality of `U ⋙ I` and the shape-unit and flat-counit factorizations are derived from these
fields.

This is the ordinary-category form of the comparison in Schreiber, *Differential cohomology in a
cohesive infinity-topos*, arXiv:1310.7930v1, Definitions 3.5.1, 3.5.4 and 3.10.1 and
Proposition 3.10.3. There the identification of the cohesive rows comes from the uniqueness of
global-section geometric morphisms of infinity-toposes (Observation 3.5.3); here the categories
are ordinary categories and the pieces comparison is a hypothesis. No topos or
infinity-categorical structure is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Functor Limits

universe vC vR vB uC uR uB

namespace CategoryTheory.Cohesive

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Category.{vR} R]
  {B : Type uB} [Category.{vB} B] [CohesiveStructure C B] [CohesiveStructure R B]

local notation "ΠA" => CohesiveStructure.π₀ (C := C) (D := B)
local notation "ΔA" => CohesiveStructure.disc (C := C) (D := B)
local notation "ΓA" => CohesiveStructure.Γ (C := C) (D := B)
local notation "ΠR" => CohesiveStructure.π₀ (C := R) (D := B)
local notation "ΔR" => CohesiveStructure.disc (C := R) (D := B)
local notation "ΓR" => CohesiveStructure.Γ (C := R) (D := B)
local notation "aA" => CohesiveStructure.π₀DiscAdj (C := C) (D := B)
local notation "aR" => CohesiveStructure.π₀DiscAdj (C := R) (D := B)
local notation "bA" => CohesiveStructure.discΓAdj (C := C) (D := B)
local notation "bR" => CohesiveStructure.discΓAdj (C := R) (D := B)

namespace InfinitesimalAdjoints

variable {U : C ⥤ R} {I : R ⥤ C}

/-- For `a : U ⊣ I` and a pieces comparison `p : U ⋙ Π_R ≅ Π_C`, the adjunction
`Π_C ⊣ Δ_R ⋙ I` obtained from the composite `a.comp aR : U ⋙ Π_R ⊣ Δ_R ⋙ I` by transporting its
left adjoint along `p` (`Adjunction.ofNatIsoLeft`). Here `Π_C, Δ_C` and `Π_R, Δ_R` are the pieces
and discrete functors of the cohesive strings of `C` and `R` over `B`, and
`aR = CohesiveStructure.π₀DiscAdj : Π_R ⊣ Δ_R`. -/
def matchedPiecesAdjunction (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) : ΠA ⊣ ΔR ⋙ I :=
  (a.comp aR).ofNatIsoLeft p

/-- The discrete comparison `Δ_R ⋙ I ≅ Δ_C`: the uniqueness isomorphism
`(matchedPiecesAdjunction a p).rightAdjointUniq aA` between two right adjoints of the pieces
functor `Π_C` of `C`, where `aA = CohesiveStructure.π₀DiscAdj : Π_C ⊣ Δ_C`. -/
def discreteComparison (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) : ΔR ⋙ I ≅ ΔA :=
  (matchedPiecesAdjunction a p).rightAdjointUniq aA

/-- The component of `(discreteComparison a p).hom` at `Z : B` is the transpose under
`aA : Π_C ⊣ Δ_C` of the counit of `matchedPiecesAdjunction a p` at `Z`. -/
theorem discreteComparison_hom_app (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) (Z : B) :
    (discreteComparison a p).hom.app Z =
      (aA).homEquiv ((ΔR ⋙ I).obj Z) Z ((matchedPiecesAdjunction a p).counit.app Z) := by
  apply ((aA).homEquiv ((ΔR ⋙ I).obj Z) Z).symm.injective
  rw [discreteComparison, Adjunction.homEquiv_symm_rightAdjointUniq_hom_app,
    Equiv.symm_apply_apply]

/-- The component of `(discreteComparison a p).inv` at `Z : B` is the transpose under
`matchedPiecesAdjunction a p` of the counit of `aA : Π_C ⊣ Δ_C` at `Z`. -/
theorem discreteComparison_inv_app (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) (Z : B) :
    (discreteComparison a p).inv.app Z =
      (matchedPiecesAdjunction a p).homEquiv ((ΔA).obj Z) Z ((aA).counit.app Z) := by
  apply ((matchedPiecesAdjunction a p).homEquiv ((ΔA).obj Z) Z).symm.injective
  rw [discreteComparison, Adjunction.rightAdjointUniq_inv_app,
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app, Equiv.symm_apply_apply]

/-- The isomorphism `isoWhiskerRight p (Δ_R ⋙ I) ≪≫ isoWhiskerLeft Π_C (discreteComparison a p)`
from `(U ⋙ Π_R) ⋙ (Δ_R ⋙ I)`, the functor of the monad of `a.comp aR` for
`aR : Π_R ⊣ Δ_R`, to the shape functor `Π_C ⋙ Δ_C` of `C`. -/
def shapeComparisonIso (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) :
    (a.comp aR).toMonad.toFunctor ≅ (shape C B).toFunctor :=
  isoWhiskerRight p (ΔR ⋙ I) ≪≫ isoWhiskerLeft ΠA (discreteComparison a p)

/-- The component of `(shapeComparisonIso a p).hom` at `X` is
`(Δ_R ⋙ I).map (p.hom.app X) ≫ (discreteComparison a p).hom.app (Π_C.obj X)`. -/
theorem shapeComparisonIso_hom_app (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (shapeComparisonIso a p).hom.app X = (ΔR ⋙ I).map (p.hom.app X) ≫
      (discreteComparison a p).hom.app ((ΠA).obj X) := rfl

/-- The component of `(shapeComparisonIso a p).inv` at `X` is
`(discreteComparison a p).inv.app (Π_C.obj X) ≫ (Δ_R ⋙ I).map (p.inv.app X)`. -/
theorem shapeComparisonIso_inv_app (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (shapeComparisonIso a p).inv.app X =
      (discreteComparison a p).inv.app ((ΠA).obj X) ≫ (ΔR ⋙ I).map (p.inv.app X) := rfl

/-- The natural transformation `U ⋙ I ⟶ (U ⋙ Π_R) ⋙ (Δ_R ⋙ I)` with components
`I.map (aR.unit.app (U.obj X))`, where `aR : Π_R ⊣ Δ_R`. -/
def embeddedShapeUnit (a : U ⊣ I) : a.toMonad.toFunctor ⟶ (a.comp aR).toMonad.toFunctor where
  app X := I.map ((aR).unit.app (U.obj X))
  naturality {X Y} f := by
    change I.map (U.map f) ≫ I.map ((aR).unit.app (U.obj Y)) =
      I.map ((aR).unit.app (U.obj X)) ≫ I.map ((ΔR).map ((ΠR).map (U.map f)))
    rw [← I.map_comp, ← I.map_comp]
    exact congrArg I.map ((aR).unit.naturality (U.map f))

omit [CohesiveStructure C B] in
/-- The unit of `a : U ⊣ I` followed by `embeddedShapeUnit a` is the unit of the composite
adjunction `a.comp aR` for `aR : Π_R ⊣ Δ_R`. -/
theorem unit_comp_embeddedShapeUnit (a : U ⊣ I) :
    a.unit ≫ embeddedShapeUnit a = (a.comp aR).unit := by
  ext X
  exact (a.comp_unit_app aR X).symm

/-- The unit of `a.comp aR` (for `aR : Π_R ⊣ Δ_R`) followed by `(shapeComparisonIso a p).hom` is
the shape unit of `C`: `(a.comp aR).unit ≫ (shapeComparisonIso a p).hom = (shape C B).η`. -/
theorem unit_comp_shapeComparisonIso (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) :
    (a.comp aR).unit ≫ (shapeComparisonIso a p).hom = (shape C B).η := by
  ext X
  have h := Adjunction.unit_rightAdjointUniq_hom_app (matchedPiecesAdjunction a p) aA X
  change ((a.comp aR).unit.app X ≫ (ΔR ⋙ I).map (p.hom.app X)) ≫
      (discreteComparison a p).hom.app ((ΠA).obj X) = (aA).unit.app X at h
  change (a.comp aR).unit.app X ≫ ((ΔR ⋙ I).map (p.hom.app X) ≫
      (discreteComparison a p).hom.app ((ΠA).obj X)) = (aA).unit.app X
  exact (Category.assoc _ _ _).symm.trans h

/-- The comparison `U ⋙ I ⟶ Π_C ⋙ Δ_C` from the monad of `a : U ⊣ I` to the shape of `C`:
`embeddedShapeUnit a ≫ (shapeComparisonIso a p).hom`. -/
def infinitesimalToShape (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) :
    a.toMonad.toFunctor ⟶ (shape C B).toFunctor :=
  embeddedShapeUnit a ≫ (shapeComparisonIso a p).hom

/-- The shape unit of `C` factors through the unit of `a : U ⊣ I`:
`a.unit ≫ infinitesimalToShape a p = (shape C B).η`. -/
@[reassoc (attr := simp)]
theorem unit_infinitesimalToShape (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) :
    a.unit ≫ infinitesimalToShape a p = (shape C B).η := by
  ext X
  change a.unit.app X ≫ (I.map ((aR).unit.app (U.obj X)) ≫
      (shapeComparisonIso a p).hom.app X) = (aA).unit.app X
  have h₁ := (a.comp_unit_app aR X).symm
  have h₂ := congr_app (unit_comp_shapeComparisonIso a p) X
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k ↦ k ≫ (shapeComparisonIso a p).hom.app X) h₁).trans h₂)

/-- The component of `infinitesimalToShape a p` at `X` is
`I.map (aR.unit.app (U.obj X)) ≫ (Δ_R ⋙ I).map (p.hom.app X) ≫
(discreteComparison a p).hom.app (Π_C.obj X)`, where `aR : Π_R ⊣ Δ_R`. -/
theorem infinitesimalToShape_app (a : U ⊣ I) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (infinitesimalToShape a p).app X = I.map ((aR).unit.app (U.obj X)) ≫
      (ΔR ⋙ I).map (p.hom.app X) ≫ (discreteComparison a p).hom.app ((ΠA).obj X) := rfl

variable {V : C ⥤ R}

/-- For `a : U ⊣ I`, `b : I ⊣ V` and `p : U ⋙ Π_R ≅ Π_C`, the adjunction `Δ_C ⊣ V ⋙ Γ_R` obtained
from the composite `bR.comp b : Δ_R ⋙ I ⊣ V ⋙ Γ_R` by transporting its left adjoint along
`discreteComparison a p` (`Adjunction.ofNatIsoLeft`). Here `Γ_R` is the global-sections functor
of `R` and `bR = CohesiveStructure.discΓAdj : Δ_R ⊣ Γ_R`. -/
def matchedGammaAdjunction (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) :
    ΔA ⊣ V ⋙ ΓR :=
  ((bR).comp b).ofNatIsoLeft (discreteComparison a p)

/-- The Gamma comparison `V ⋙ Γ_R ≅ Γ_C`: the uniqueness isomorphism
`(matchedGammaAdjunction a b p).rightAdjointUniq bA` between two right adjoints of the discrete
functor `Δ_C` of `C`, where `bA = CohesiveStructure.discΓAdj : Δ_C ⊣ Γ_C`. -/
def gammaComparison (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) : V ⋙ ΓR ≅ ΓA :=
  (matchedGammaAdjunction a b p).rightAdjointUniq bA

/-- The component of `(gammaComparison a b p).hom` at `X` is the transpose under
`bA : Δ_C ⊣ Γ_C` of the counit of `matchedGammaAdjunction a b p` at `X`. -/
theorem gammaComparison_hom_app (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (gammaComparison a b p).hom.app X =
      (bA).homEquiv ((V ⋙ ΓR).obj X) X ((matchedGammaAdjunction a b p).counit.app X) := by
  apply ((bA).homEquiv ((V ⋙ ΓR).obj X) X).symm.injective
  rw [gammaComparison, Adjunction.homEquiv_symm_rightAdjointUniq_hom_app,
    Equiv.symm_apply_apply]

/-- The component of `(gammaComparison a b p).inv` at `X` is the transpose under
`matchedGammaAdjunction a b p` of the counit of `bA : Δ_C ⊣ Γ_C` at `X`. -/
theorem gammaComparison_inv_app (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (gammaComparison a b p).inv.app X =
      (matchedGammaAdjunction a b p).homEquiv ((ΓA).obj X) X ((bA).counit.app X) := by
  apply ((matchedGammaAdjunction a b p).homEquiv ((ΓA).obj X) X).symm.injective
  rw [gammaComparison, Adjunction.rightAdjointUniq_inv_app,
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app, Equiv.symm_apply_apply]

/-- The isomorphism
`isoWhiskerRight (gammaComparison a b p) (Δ_R ⋙ I) ≪≫ isoWhiskerLeft Γ_C (discreteComparison a p)`
from `(V ⋙ Γ_R) ⋙ (Δ_R ⋙ I)`, the functor of the comonad of `bR.comp b` for `bR : Δ_R ⊣ Γ_R`,
to the flat functor `Γ_C ⋙ Δ_C` of `C`. -/
def flatComparisonIso (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) :
    ((bR).comp b).toComonad.toFunctor ≅ (flat C B).toFunctor :=
  isoWhiskerRight (gammaComparison a b p) (ΔR ⋙ I) ≪≫
    isoWhiskerLeft ΓA (discreteComparison a p)

/-- The component of `(flatComparisonIso a b p).hom` at `X` is
`(Δ_R ⋙ I).map ((gammaComparison a b p).hom.app X) ≫ (discreteComparison a p).hom.app (Γ_C.obj X)`.
-/
theorem flatComparisonIso_hom_app (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (flatComparisonIso a b p).hom.app X = (ΔR ⋙ I).map ((gammaComparison a b p).hom.app X) ≫
      (discreteComparison a p).hom.app ((ΓA).obj X) := rfl

/-- The component of `(flatComparisonIso a b p).inv` at `X` is
`(discreteComparison a p).inv.app (Γ_C.obj X) ≫ (Δ_R ⋙ I).map ((gammaComparison a b p).inv.app X)`.
-/
theorem flatComparisonIso_inv_app (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (flatComparisonIso a b p).inv.app X = (discreteComparison a p).inv.app ((ΓA).obj X) ≫
      (ΔR ⋙ I).map ((gammaComparison a b p).inv.app X) := rfl

/-- The natural transformation `(V ⋙ Γ_R) ⋙ (Δ_R ⋙ I) ⟶ V ⋙ I` with components
`I.map (bR.counit.app (V.obj X))`, where `bR : Δ_R ⊣ Γ_R`. -/
def embeddedFlatCounit (b : I ⊣ V) :
    ((bR).comp b).toComonad.toFunctor ⟶ b.toComonad.toFunctor where
  app X := I.map ((bR).counit.app (V.obj X))
  naturality {X Y} f := by
    change I.map ((ΔR).map ((ΓR).map (V.map f))) ≫ I.map ((bR).counit.app (V.obj Y)) =
      I.map ((bR).counit.app (V.obj X)) ≫ I.map (V.map f)
    rw [← I.map_comp, ← I.map_comp]
    exact congrArg I.map ((bR).counit.naturality (V.map f))

omit [CohesiveStructure C B] in
/-- `embeddedFlatCounit b` followed by the counit of `b : I ⊣ V` is the counit of the composite
adjunction `bR.comp b` for `bR : Δ_R ⊣ Γ_R`. -/
theorem embeddedFlatCounit_comp_counit (b : I ⊣ V) :
    embeddedFlatCounit b ≫ b.counit = ((bR).comp b).counit := by
  ext X
  exact ((bR).comp_counit_app b X).symm

/-- The flat comparison carries the counit of `bR.comp b` to the flat counit of `C`:
`(flatComparisonIso a b p).hom ≫ (flat C B).ε = (bR.comp b).counit` for `bR : Δ_R ⊣ Γ_R`. -/
theorem flatComparisonIso_hom_comp_counit (a : U ⊣ I) (b : I ⊣ V)
    (p : U ⋙ ΠR ≅ ΠA) :
    (flatComparisonIso a b p).hom ≫ (flat C B).ε = ((bR).comp b).counit := by
  ext X
  have h := Adjunction.rightAdjointUniq_hom_app_counit (matchedGammaAdjunction a b p) bA X
  change (ΔA).map ((gammaComparison a b p).hom.app X) ≫ (bA).counit.app X =
      (discreteComparison a p).inv.app ((V ⋙ ΓR).obj X) ≫ ((bR).comp b).counit.app X at h
  change ((ΔR ⋙ I).map ((gammaComparison a b p).hom.app X) ≫
      (discreteComparison a p).hom.app ((ΓA).obj X)) ≫ (bA).counit.app X = _
  calc
    _ = (discreteComparison a p).hom.app ((V ⋙ ΓR).obj X) ≫
        ((ΔA).map ((gammaComparison a b p).hom.app X) ≫ (bA).counit.app X) := by
      rw [(discreteComparison a p).hom.naturality, Category.assoc]
    _ = (discreteComparison a p).hom.app ((V ⋙ ΓR).obj X) ≫
        ((discreteComparison a p).inv.app ((V ⋙ ΓR).obj X) ≫
          ((bR).comp b).counit.app X) := congrArg (fun k ↦ _ ≫ k) h
    _ = _ := by rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

/-- `(flatComparisonIso a b p).inv ≫ (bR.comp b).counit = (flat C B).ε` for
`bR : Δ_R ⊣ Γ_R`. -/
theorem flatComparisonIso_inv_comp_counit (a : U ⊣ I) (b : I ⊣ V)
    (p : U ⋙ ΠR ≅ ΠA) :
    (flatComparisonIso a b p).inv ≫ ((bR).comp b).counit = (flat C B).ε := by
  ext X
  have h := congr_app (flatComparisonIso_hom_comp_counit a b p) X
  change (flatComparisonIso a b p).inv.app X ≫ ((bR).comp b).counit.app X = _
  change (flatComparisonIso a b p).hom.app X ≫ (flat C B).ε.app X = _ at h
  rw [← h, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- The comparison `Γ_C ⋙ Δ_C ⟶ V ⋙ I` from the flat functor of `C` to the comonad of
`b : I ⊣ V`: `(flatComparisonIso a b p).inv ≫ embeddedFlatCounit b`. -/
def flatToInfinitesimal (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) :
    (flat C B).toFunctor ⟶ b.toComonad.toFunctor :=
  (flatComparisonIso a b p).inv ≫ embeddedFlatCounit b

/-- The component of `flatToInfinitesimal a b p` at `X` is
`(flatComparisonIso a b p).inv.app X ≫ I.map (bR.counit.app (V.obj X))`, where
`bR : Δ_R ⊣ Γ_R`. -/
theorem flatToInfinitesimal_app (a : U ⊣ I) (b : I ⊣ V) (p : U ⋙ ΠR ≅ ΠA) (X : C) :
    (flatToInfinitesimal a b p).app X =
      (flatComparisonIso a b p).inv.app X ≫ I.map ((bR).counit.app (V.obj X)) := rfl

/-- The flat counit of `C` factors through the counit of `b : I ⊣ V`:
`flatToInfinitesimal a b p ≫ b.counit = (flat C B).ε`. -/
@[reassoc (attr := simp)]
theorem flatToInfinitesimal_comp_counit (a : U ⊣ I) (b : I ⊣ V)
    (p : U ⋙ ΠR ≅ ΠA) :
    flatToInfinitesimal a b p ≫ b.counit = (flat C B).ε := by
  ext X
  change ((flatComparisonIso a b p).inv.app X ≫ I.map ((bR).counit.app (V.obj X))) ≫
      b.counit.app X = _
  have h₁ := ((bR).comp_counit_app b X).symm
  have h₂ := congr_app (flatComparisonIso_inv_comp_counit a b p) X
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k ↦ (flatComparisonIso a b p).inv.app X ≫ k) h₁).trans h₂)

end InfinitesimalAdjoints

/-- An adjoint quadruple `L ⊣ U ⊣ I ⊣ V` with `L I : R ⥤ C` and `U V : C ⥤ R`, in which `I` is
fully faithful and `L` preserves finite products, together with an isomorphism
`U ⋙ Π_R ≅ Π_C` between the pieces functors of the cohesive strings of `R` and `C` over `B`. -/
structure InfinitesimalAdjointData (L I : R ⥤ C) (U V : C ⥤ R) where
  /-- The adjoint quadruple `L ⊣ U ⊣ I ⊣ V`. -/
  adjunctions : Adjunction.Quadruple L U I V
  /-- `I` is fully faithful; full faithfulness of `L` follows. -/
  rightFullyFaithful : I.FullyFaithful
  /-- `L` preserves finite products. -/
  leftPreservesFiniteProducts : PreservesFiniteProducts L
  /-- The pieces comparison `U ⋙ Π_R ≅ Π_C`. -/
  piecesComparison : U ⋙ ΠR ≅ ΠA

namespace InfinitesimalAdjointData

variable {L I : R ⥤ C} {U V : C ⥤ R} (d : InfinitesimalAdjointData (B := B) L I U V)

/-- The left-exact modality `d.adjunctions.infinitesimalModality`, with functor `U ⋙ I` and unit
`d.adjunctions.adj₂.unit`. -/
def modality : LeftExactModality C := by
  have : I.Full := d.rightFullyFaithful.full
  have : I.Faithful := d.rightFullyFaithful.faithful
  exact d.adjunctions.infinitesimalModality

/-- The unit of `d.modality` is `d.adjunctions.adj₂.unit`. -/
@[simp]
theorem modality_unit : d.modality.unit = d.adjunctions.adj₂.unit := rfl

/-- The reduction functor `U ⋙ L` preserves finite products. -/
theorem reduction_preservesFiniteProducts :
    PreservesFiniteProducts d.adjunctions.infinitesimalReduction.toFunctor := by
  have : PreservesFiniteProducts L := d.leftPreservesFiniteProducts
  exact d.adjunctions.infinitesimalReductionPreservesFiniteProducts

/-- The comparison `InfinitesimalAdjoints.infinitesimalToShape d.adjunctions.adj₂
d.piecesComparison : U ⋙ I ⟶ Π_C ⋙ Δ_C`. -/
def toShape : d.adjunctions.infinitesimalShape.toFunctor ⟶ (shape C B).toFunctor :=
  InfinitesimalAdjoints.infinitesimalToShape d.adjunctions.adj₂ d.piecesComparison

/-- `d.adjunctions.adj₂.unit ≫ d.toShape = (shape C B).η`. -/
@[reassoc (attr := simp)]
theorem unit_toShape : d.adjunctions.adj₂.unit ≫ d.toShape = (shape C B).η :=
  InfinitesimalAdjoints.unit_infinitesimalToShape d.adjunctions.adj₂ d.piecesComparison

/-- The comparison `InfinitesimalAdjoints.flatToInfinitesimal d.adjunctions.adj₂
d.adjunctions.adj₃ d.piecesComparison : Γ_C ⋙ Δ_C ⟶ V ⋙ I`. -/
def fromFlat : (flat C B).toFunctor ⟶ d.adjunctions.infinitesimalFlat.toFunctor :=
  InfinitesimalAdjoints.flatToInfinitesimal d.adjunctions.adj₂ d.adjunctions.adj₃
    d.piecesComparison

/-- `d.fromFlat ≫ d.adjunctions.adj₃.counit = (flat C B).ε`. -/
@[reassoc (attr := simp)]
theorem fromFlat_counit : d.fromFlat ≫ d.adjunctions.adj₃.counit = (flat C B).ε :=
  InfinitesimalAdjoints.flatToInfinitesimal_comp_counit d.adjunctions.adj₂ d.adjunctions.adj₃
    d.piecesComparison

end InfinitesimalAdjointData

end CategoryTheory.Cohesive
