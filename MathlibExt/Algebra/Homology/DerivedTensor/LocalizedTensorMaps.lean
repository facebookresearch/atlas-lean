/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.LocalizedTensor
public import Mathlib.Algebra.Homology.BifunctorHomotopy

/-!
# Maps and actual homotopies of localized fixed-tensor functors

Every actual map of fixed K-flat complexes induces a natural map of their full derived
coefficient functors. Native localization gives identity and composition coherence.
Actual homotopic maps give the same localized transformation, because native tensor total
preserves their actual homotopies for every unbounded coefficient complex.

An actual homotopy equivalence of fixed complexes gives a comparison isomorphism. Its tensor
inverse is proved using the supplied homotopies; no acyclicity-preservation assertion for
arbitrary flat complexes is used to invent a comparison.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- The actual native fixed-complex map, natural in every cochain coefficient complex. -/
abbrev tensorTotalLeftMap {K K' : Complex R} (f : K ⟶ K') :
    tensorTotalLeft K ⟶ tensorTotalLeft K' :=
  (curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.map f

/-- Native tensor total preserves an actual homotopy equivalence in the fixed factor for
all arbitrary unbounded coefficient complexes. Both inverse homotopies are transported. -/
def tensorHomotopyEquivLeft {K K' : Complex R} (e : HomotopyEquiv K K') (L : Complex R) :
    HomotopyEquiv (K ⊗ L) (K' ⊗ L) where
  hom := e.hom ▷ L
  inv := e.inv ▷ L
  homotopyHomInvId := by
    have h := HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyHomInvId (𝟙 L)
      (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)
    change Homotopy ((e.hom ≫ e.inv) ▷ L) (𝟙 K ▷ L) at h
    simpa only [comp_whiskerRight, id_whiskerRight] using h
  homotopyInvHomId := by
    have h := HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyInvHomId (𝟙 L)
      (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)
    change Homotopy ((e.inv ≫ e.hom) ▷ L) (𝟙 K' ▷ L) at h
    simpa only [comp_whiskerRight, id_whiskerRight] using h

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- An actual fixed-complex map descends naturally to every derived coefficient object. -/
def localizedTensorMap {K K' : Complex R} [IsKFlat K] [IsKFlat K'] (f : K ⟶ K') :
    localizedTensorLeft K ⟶ localizedTensorLeft K' :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (tensorTotalLeft K ⋙ DerivedCategory.Q) (tensorTotalLeft K' ⋙ DerivedCategory.Q)
    (localizedTensorLeft K) (localizedTensorLeft K')
    (whiskerRight (tensorTotalLeftMap f) DerivedCategory.Q)

/-- The descended map is computed by the actual tensor map on every unbounded representative. -/
theorem localizedTensorMap_app {K K' : Complex R} [IsKFlat K] [IsKFlat K']
    (f : K ⟶ K') (L : Complex R) :
    (localizedTensorMap f).app (DerivedCategory.Q.obj L) =
      (localizedTensorComputationObj K L).hom ≫ DerivedCategory.Q.map (f ▷ L) ≫
        (localizedTensorComputationObj K' L).inv :=
  Localization.liftNatTrans_app DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) _ _ _ _ _ L

/-- Fixed-complex maps preserve the identity transformation after localization. -/
theorem localizedTensorMap_id (K : Complex R) [IsKFlat K] :
    localizedTensorMap (𝟙 K) = 𝟙 (localizedTensorLeft K) := by
  simp only [localizedTensorMap, tensorTotalLeftMap, Functor.map_id, whiskerRight_id,
    Localization.liftNatTrans_id]

/-- Fixed-complex composition is respected, using native localization of transformations. -/
theorem localizedTensorMap_comp {K K' K'' : Complex R}
    [IsKFlat K] [IsKFlat K'] [IsKFlat K''] (f : K ⟶ K') (g : K' ⟶ K'') :
    localizedTensorMap (f ≫ g) = localizedTensorMap f ≫ localizedTensorMap g := by
  simpa only [localizedTensorMap, tensorTotalLeftMap, Functor.map_comp, whiskerRight_comp] using
    (Localization.comp_liftNatTrans DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) _ _ _ _ _ _
      (whiskerRight (tensorTotalLeftMap f) DerivedCategory.Q)
      (whiskerRight (tensorTotalLeftMap g) DerivedCategory.Q)).symm

/-- The actual coefficient-unit comparison respects every fixed-complex map. -/
theorem localizedTensorCoefficientUnitIso_naturality
    {K K' : Complex R} [IsKFlat K] [IsKFlat K'] (f : K ⟶ K') :
    (localizedTensorMap f).app (DerivedCategory.Q.obj (𝟙_ (Complex R))) ≫
        (localizedTensorCoefficientUnitIso K').hom =
      (localizedTensorCoefficientUnitIso K).hom ≫ DerivedCategory.Q.map f := by
  change (localizedTensorMap f).app (DerivedCategory.Q.obj (𝟙_ (Complex R))) ≫
      ((localizedTensorComputationObj K' (𝟙_ (Complex R))).hom ≫
        DerivedCategory.Q.map (ρ_ K').hom) =
    ((localizedTensorComputationObj K (𝟙_ (Complex R))).hom ≫
      DerivedCategory.Q.map (ρ_ K).hom) ≫ DerivedCategory.Q.map f
  rw [localizedTensorMap_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, rightUnitor_naturality, Functor.map_comp]

/-- Actual homotopic fixed-complex maps induce the same transformation on the full derived
category. Tensoring the homotopy uses no support bound on the coefficient complex. -/
theorem localizedTensorMap_eq_of_homotopy {K K' : Complex R}
    [IsKFlat K] [IsKFlat K'] {f g : K ⟶ K'} (h : Homotopy f g) :
    localizedTensorMap f = localizedTensorMap g := by
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
  intro L
  have ht := HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 L)
    (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)
  change Homotopy (f ▷ L) (g ▷ L) at ht
  rw [localizedTensorMap_app, localizedTensorMap_app,
    DerivedCategory.Q_map_eq_of_homotopy ht]

/-- The actual tensor homotopy equivalence gives a coefficientwise comparison before
localization of the coefficient category. Its components are genuine tensor QIs. -/
def tensorHomotopyEquivQNatIso {K K' : Complex R} (e : HomotopyEquiv K K') :
    tensorTotalLeft K ⋙ DerivedCategory.Q ≅ tensorTotalLeft K' ⋙ DerivedCategory.Q :=
  NatIso.ofComponents
    (fun L => by
      letI : QuasiIso (e.hom ▷ L) := (tensorHomotopyEquivLeft e L).quasiIso_hom
      exact asIso (DerivedCategory.Q.map (e.hom ▷ L)))
    (fun {L L'} f => (whiskerRight (tensorTotalLeftMap e.hom) DerivedCategory.Q).naturality f)

/-- An actual fixed-factor homotopy equivalence gives an isomorphism on every derived
coefficient object. The tensor inverse is earned from actual homotopies. -/
def localizedTensorHomotopyEquivIso {K K' : Complex R} [IsKFlat K] [IsKFlat K']
    (e : HomotopyEquiv K K') : localizedTensorLeft K ≅ localizedTensorLeft K' :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) _ _ _ _
    (tensorHomotopyEquivQNatIso e)

/-- The comparison map is the actual descended fixed-factor map, not a new compatibility input. -/
theorem localizedTensorHomotopyEquivIso_hom {K K' : Complex R} [IsKFlat K] [IsKFlat K']
    (e : HomotopyEquiv K K') :
    (localizedTensorHomotopyEquivIso e).hom = localizedTensorMap e.hom := rfl

/-- Every derived coefficient morphism commutes with the descended fixed-factor map. -/
theorem localizedTensorMap_naturality {K K' : Complex R} [IsKFlat K] [IsKFlat K']
    (f : K ⟶ K') {X Y : DerivedCategory (ModuleCat.{u} R)} (g : X ⟶ Y) :
    (localizedTensorLeft K).map g ≫ (localizedTensorMap f).app Y =
      (localizedTensorMap f).app X ≫ (localizedTensorLeft K').map g :=
  (localizedTensorMap f).naturality g

end ModuleCat.DerivedTensor
