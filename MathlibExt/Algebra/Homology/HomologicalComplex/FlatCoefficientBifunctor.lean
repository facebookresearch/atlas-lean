/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.FlatCoefficientNaturality
public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ProjectiveFlatCertificates
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The arbitrary-coefficient homology comparison as a bifunctor

Actual nonnegative complexes with flat terms and flat native homology
form a full subcategory. Tensoring their native homology and taking
homology after coefficient tensoring give naturally isomorphic
bifunctors. Both variable maps are the existing native tensor and
homology maps.

Projective-flat complexes enter this category using the actual
projective-to-flat theorem. Its defining property contains no chosen
comparison or desired output structure.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.FlatCoefficient

variable (R : Type u) [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Out" => ModuleCat.{max u v w} R
local notation "Ch" => ChainComplex MC ℕ
local notation "T" => ModuleCat.tensorBifunctorAt.{u, w, max u v} R

/-- The original pure-complex hypotheses on the actual terms and native homology. -/
def eligible : ObjectProperty Ch := fun K =>
  (∀ n : ℕ, Module.Flat R (K.X n)) ∧ (∀ n : ℕ, Module.Flat R (K.homology n))

/-- The full native category of the actual eligible complexes. -/
abbrev Eligible := (eligible R).FullSubcategory

/-- Actual projective terms and flat native homology earn eligibility. -/
def ofProjectiveTerms (K : Ch) (hP : ∀ n : ℕ, Projective (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n)) : Eligible R :=
  ⟨K, HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective K hP, hH⟩

/-- The native coefficient tensor followed by the native degree homology functor. -/
def coefficientHomologyFunctor (M : ModuleCat.{w} R) (n : ℕ) : Eligible R ⥤ Out :=
  (eligible R).ι ⋙ (T.obj M).mapHomologicalComplex (.down ℕ) ⋙
    HomologicalComplex.homologyFunctor Out (.down ℕ) n

/-- Homology of actual coefficient tensors, functorial in both actual variables. -/
def coefficientHomologyBifunctor (n : ℕ) :
    ModuleCat.{w} R ⥤ Eligible R ⥤ Out where
  obj M := coefficientHomologyFunctor R M n
  map {M N} g :=
    { app K := homologyMap (complexMap g K.obj) n
      naturality {K L} f := by
        change homologyMap (((T.obj M).mapHomologicalComplex (.down ℕ)).map f.hom) n ≫
            homologyMap (complexMap g L.obj) n =
          homologyMap (complexMap g K.obj) n ≫
            homologyMap (((T.obj N).mapHomologicalComplex (.down ℕ)).map f.hom) n
        rw [← homologyMap_comp, ← homologyMap_comp]
        exact congrArg (fun h => homologyMap h n) (complexMap_naturality g f.hom) }
  map_id M := by
    ext K
    change homologyMap (complexMap (𝟙 M) K.obj) n = 𝟙 _
    rw [complexMap_id, homologyMap_id]
  map_comp g h := by
    ext K
    change homologyMap (complexMap (g ≫ h) K.obj) n =
      homologyMap (complexMap g K.obj) n ≫ homologyMap (complexMap h K.obj) n
    rw [complexMap_comp, homologyMap_comp]

/-- The native heterogeneous tensor of the coefficient with the original native homology. -/
def tensorHomologyBifunctor (n : ℕ) : ModuleCat.{w} R ⥤ Eligible R ⥤ Out :=
  T ⋙ (Functor.whiskeringLeft (Eligible R) MC Out).obj
    ((eligible R).ι ⋙ HomologicalComplex.homologyFunctor MC (.down ℕ) n)

/-- The actual pure-complex homology comparison is a natural isomorphism of bifunctors. -/
def comparisonNatIso (n : ℕ) :
    coefficientHomologyBifunctor R n ≅ tensorHomologyBifunctor R n :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents
      (fun K => flatCoefficientHomologyIso K.obj K.property.1 K.property.2 M n)
      (fun {K L} f => flatCoefficientHomologyIso_naturality
        K.property.1 K.property.2 M L.property.1 L.property.2 f.hom n))
    (fun {M N} g => by
      ext K
      exact homologyIso_coefficient_naturality K.obj K.property.1 K.property.2 g n)

/-- The component remains the existing native coefficient-homology isomorphism. -/
@[simp] theorem comparisonNatIso_app (M : ModuleCat.{w} R) (K : Eligible R) (n : ℕ) :
    ((comparisonNatIso R n).app M).app K =
      flatCoefficientHomologyIso K.obj K.property.1 K.property.2 M n := rfl

/-- The actual coefficient-map square of the bifunctor is the canonical comparison square. -/
@[reassoc]
theorem comparisonNatIso_coefficient_naturality {M N : ModuleCat.{w} R}
    (g : M ⟶ N) (K : Eligible R) (n : ℕ) :
    ((coefficientHomologyBifunctor R n).map g).app K ≫
        (((comparisonNatIso R n).app N).app K).hom =
      (((comparisonNatIso R n).app M).app K).hom ≫
        ((tensorHomologyBifunctor R n).map g).app K :=
  congrArg (fun τ => τ.app K) ((comparisonNatIso R n).hom.naturality g)

/-- The actual complex-map square retains the same coefficient module. -/
@[reassoc]
theorem comparisonNatIso_complex_naturality (M : ModuleCat.{w} R)
    {K L : Eligible R} (f : K ⟶ L) (n : ℕ) :
    ((coefficientHomologyBifunctor R n).obj M).map f ≫
        (((comparisonNatIso R n).app M).app L).hom =
      (((comparisonNatIso R n).app M).app K).hom ≫
        ((tensorHomologyBifunctor R n).obj M).map f :=
  ((comparisonNatIso R n).app M).hom.naturality f

end HomologicalComplex.FlatCoefficient
