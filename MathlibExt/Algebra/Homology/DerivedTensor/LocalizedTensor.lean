/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UniformBoundedProjectiveKFlat
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Fixed K-flat tensor on the full derived category

The native tensor total with a fixed K-flat complex inverts every coefficient
quasi-isomorphism after native derived localization. The native localization universal
property therefore constructs a functor on the full derived category, with arbitrary
unbounded coefficient complexes. Its computation isomorphism and coefficient-roof map
formula are earned from that universal property and the actual tensor maps.

The bounded-projective constructor supplies K-flatness from the proved uniform theorem.
No global unbounded replacement functor or proposed output isomorphism is an input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- Fix the first complex in the existing native tensor-total bifunctor. -/
abbrev tensorTotalLeft (K : Complex R) : Complex R ⥤ Complex R :=
  (curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- Actual uniform K-flatness makes the fixed tensor functor invert every coefficient QI
under native derived localization. The coefficients are allowed to be unbounded. -/
theorem tensorTotalLeftQ_inverts (K : Complex R) [IsKFlat K] :
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).IsInvertedBy
      (tensorTotalLeft K ⋙ DerivedCategory.Q) := by
  intro L L' f hf
  letI : QuasiIso f := hf
  change IsIso (DerivedCategory.Q.map (K ◁ f))
  infer_instance

/-- The native localized fixed-tensor functor on the full derived category. -/
def localizedTensorLeft (K : Complex R) [IsKFlat K] :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  Localization.lift (tensorTotalLeft K ⋙ DerivedCategory.Q) (tensorTotalLeftQ_inverts K)
    DerivedCategory.Q

instance localizedTensorLeft_lifting (K : Complex R) [IsKFlat K] :
    Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
      (tensorTotalLeft K ⋙ DerivedCategory.Q) (localizedTensorLeft K) :=
  Localization.liftingLift _ _ _

/-- Native localization computes the full fixed-tensor functor on every actual cochain
representative. This is a natural isomorphism of coefficient-complex functors. -/
def localizedTensorComputation (K : Complex R) [IsKFlat K] :
    DerivedCategory.Q ⋙ localizedTensorLeft K ≅ tensorTotalLeft K ⋙ DerivedCategory.Q :=
  Localization.fac (tensorTotalLeft K ⋙ DerivedCategory.Q) (tensorTotalLeftQ_inverts K)
    DerivedCategory.Q

/-- Every unbounded cochain coefficient is computed by its actual tensor total. -/
abbrev localizedTensorComputationObj (K : Complex R) [IsKFlat K] (L : Complex R) :
    (localizedTensorLeft K).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (K ⊗ L) := (localizedTensorComputation K).app L

/-- An actual coefficient-complex map is computed by its actual localized tensor map. -/
theorem localizedTensorComputation_map (K : Complex R) [IsKFlat K]
    {L L' : Complex R} (f : L ⟶ L') :
    (localizedTensorLeft K).map (DerivedCategory.Q.map f) =
      (localizedTensorComputationObj K L).hom ≫ DerivedCategory.Q.map (K ◁ f) ≫
        (localizedTensorComputationObj K L').inv := by
  apply (cancel_mono (localizedTensorComputationObj K L').hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (localizedTensorComputation K).hom.naturality f

private theorem localizedTensorComputation_inverse (K : Complex R) [IsKFlat K]
    {L A : Complex R} (q : L ⟶ A) [QuasiIso q] :
    (localizedTensorLeft K).map (inv (DerivedCategory.Q.map q)) =
      (localizedTensorComputationObj K A).hom ≫ inv (DerivedCategory.Q.map (K ◁ q)) ≫
        (localizedTensorComputationObj K L).inv := by
  apply (cancel_epi ((localizedTensorLeft K).map (DerivedCategory.Q.map q))).1
  rw [← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id,
    localizedTensorComputation_map K q]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc,
    Iso.hom_inv_id]

/-- A coefficient roof A ← L → B is computed by the actual tensor roof.
Only the left roof arrow is required to be an actual QI; all complexes may be unbounded. -/
theorem localizedTensorComputation_roof (K : Complex R) [IsKFlat K]
    {L A B : Complex R} (q : L ⟶ A) [QuasiIso q] (f : L ⟶ B) :
    (localizedTensorLeft K).map (inv (DerivedCategory.Q.map q) ≫ DerivedCategory.Q.map f) =
      (localizedTensorComputationObj K A).hom ≫ inv (DerivedCategory.Q.map (K ◁ q)) ≫
        DerivedCategory.Q.map (K ◁ f) ≫ (localizedTensorComputationObj K B).inv := by
  rw [Functor.map_comp, localizedTensorComputation_inverse K q,
    localizedTensorComputation_map K f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Actual bounded-above projective data construct a full-derived fixed tensor functor.
The required uniform K-flatness is proved, including arbitrary unbounded coefficients. -/
def boundedProjectiveLocalizedTensor (K : Complex R) (d : ℤ)
    [K.IsStrictlyLE d] [∀ i : ℤ, Projective (K.X i)] :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) := by
  letI := boundedProjective_uniform_isKFlat K d
  exact localizedTensorLeft K

/-- Tensoring with the actual native cochain unit descends to the identity functor. -/
def localizedTensorUnitIso : localizedTensorLeft (𝟙_ (Complex R)) ≅
    𝟭 (DerivedCategory (ModuleCat.{u} R)) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (tensorTotalLeft (𝟙_ (Complex R)) ⋙ DerivedCategory.Q) DerivedCategory.Q _ _
    (Functor.isoWhiskerRight (NatIso.ofComponents (fun L : Complex R => λ_ L)
      (fun {L L'} f => leftUnitor_naturality f)) DerivedCategory.Q ≪≫
      Functor.leftUnitor DerivedCategory.Q)

/-- The actual coefficient unit computes the localized fixed complex itself. -/
def localizedTensorCoefficientUnitIso (K : Complex R) [IsKFlat K] :
    (localizedTensorLeft K).obj (DerivedCategory.Q.obj (𝟙_ (Complex R))) ≅
      DerivedCategory.Q.obj K :=
  localizedTensorComputationObj K (𝟙_ (Complex R)) ≪≫ DerivedCategory.Q.mapIso (ρ_ K)

end ModuleCat.DerivedTensor
