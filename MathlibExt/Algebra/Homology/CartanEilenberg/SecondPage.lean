/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Codex
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Homology.Embedding.Restriction

/-!
# The signed row-homology computation for Cartan--Eilenberg spectral sequences

Taking homology in one direction of a bicomplex commutes with an additive
functor when the actual complexes in that direction are split. The
comparison is natural without compatibility assumptions on the splittings.

For an integer bicomplex whose first coordinate is the resolution degree,
the differential inherited from the original total is `q.negOnePow` times
the resolution differential. Its normalization in degree `p` multiplies
by `(p * q).negOnePow`. A supplied actual projective resolution of the
horizontal homology then computes the ordinary derived functor. No
spectral-sequence page comparison or derived-object isomorphism is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v uD vD u₁ u₂

section MapHomology

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [CategoryWithHomology D]
  {I₁ : Type u₁} {I₂ : Type u₂}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}

/-- The actual vertical homology complex commutes with an additive functor
when each actual vertical complex is split. -/
def verticalHomologyComplexMapFunctorIso
    (B : HomologicalComplex₂ C c₁ c₂) (q : I₂)
    (s : ∀ p : I₁, Splitting (B.X p))
    (F : C ⥤ D) [F.Additive] :
    (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj B)
        .verticalHomologyComplexOfShapes q ≅
      (F.mapHomologicalComplex c₁).obj (B.verticalHomologyComplexOfShapes q) :=
  HomologicalComplex.Hom.isoOfComponents (fun p => (s p).mapHomologyIso F q)
    (fun p p' _ => ((s p).mapHomologyIso_naturality (s p') (B.d p p') F q).symm)

/-- The complex comparison retains the earned native homology maps. -/
@[simp]
theorem verticalHomologyComplexMapFunctorIso_hom_f
    (B : HomologicalComplex₂ C c₁ c₂) (q : I₂)
    (s : ∀ p : I₁, Splitting (B.X p))
    (F : C ⥤ D) [F.Additive] (p : I₁) :
    (verticalHomologyComplexMapFunctorIso B q s F).hom.f p =
      ((s p).mapHomologyIso F q).hom := rfl

/-- The actual inverse comparison retains the inverse homology maps. -/
@[simp]
theorem verticalHomologyComplexMapFunctorIso_inv_f
    (B : HomologicalComplex₂ C c₁ c₂) (q : I₂)
    (s : ∀ p : I₁, Splitting (B.X p))
    (F : C ⥤ D) [F.Additive] (p : I₁) :
    (verticalHomologyComplexMapFunctorIso B q s F).inv.f p =
      ((s p).mapHomologyIso F q).inv := rfl

/-- Taking homology in a split direction gives a natural comparison on the
actual bicomplex maps. Source and target splittings are independent. -/
@[reassoc]
theorem verticalHomologyComplexMapFunctorIso_naturality
    {B B' : HomologicalComplex₂ C c₁ c₂}
    (s : ∀ p : I₁, Splitting (B.X p))
    (s' : ∀ p : I₁, Splitting (B'.X p))
    (f : B ⟶ B') (q : I₂) (F : C ⥤ D) [F.Additive] :
    verticalHomologyComplexMapOfShapes
        (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).map f) q ≫
        (verticalHomologyComplexMapFunctorIso B' q s' F).hom =
      (verticalHomologyComplexMapFunctorIso B q s F).hom ≫
        (F.mapHomologicalComplex c₁).map (verticalHomologyComplexMapOfShapes f q) := by
  ext p
  exact (s p).mapHomologyIso_naturality (s' p) (f.f p) F q

end MapHomology

section SignedIntegerRows

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]

private def signIso (X : C) (n : ℤ) : X ≅ X where
  hom := n.negOnePow • 𝟙 X
  inv := n.negOnePow • 𝟙 X
  hom_inv_id := by
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp,
      smul_smul, Int.units_mul_self, one_smul]
  inv_hom_id := by
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp,
      smul_smul, Int.units_mul_self, one_smul]

/-- The row-homology complex with the resolution differential inherited
from the original total, whose other coordinate is `q`. -/
def signedVerticalHomologyComplex
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (q : ℤ) : ChainComplex C ℤ :=
  { B.verticalHomologyComplexOfShapes q with
    d := fun p p' => q.negOnePow • (B.verticalHomologyComplexOfShapes q).d p p'
    shape := fun p p' h => by
      change q.negOnePow • (B.verticalHomologyComplexOfShapes q).d p p' = 0
      rw [(B.verticalHomologyComplexOfShapes q).shape p p' h]
      exact smul_zero _
    d_comp_d' := fun p p' p'' _ _ => by
      change (q.negOnePow • (B.verticalHomologyComplexOfShapes q).d p p') ≫
        (q.negOnePow • (B.verticalHomologyComplexOfShapes q).d p' p'') = 0
      rw [Linear.units_smul_comp, Linear.comp_units_smul,
        HomologicalComplex.d_comp_d, smul_zero, smul_zero] }

/-- A bicomplex morphism induces its actual homology components on the
signed row-homology complexes. -/
def signedVerticalHomologyComplexMap
    {B B' : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    (f : B ⟶ B') (q : ℤ) :
    signedVerticalHomologyComplex B q ⟶ signedVerticalHomologyComplex B' q where
  f := (verticalHomologyComplexMapOfShapes f q).f
  comm' p p' _ := by
    change (verticalHomologyComplexMapOfShapes f q).f p ≫
        (q.negOnePow • (B'.verticalHomologyComplexOfShapes q).d p p') =
      (q.negOnePow • (B.verticalHomologyComplexOfShapes q).d p p') ≫
         (verticalHomologyComplexMapOfShapes f q).f p'
    rw [Linear.comp_units_smul, Linear.units_smul_comp]
    exact congrArg (fun g => q.negOnePow • g)
      ((verticalHomologyComplexMapOfShapes f q).comm p p')

@[simp]
theorem signedVerticalHomologyComplexMap_id
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)) (q : ℤ) :
    signedVerticalHomologyComplexMap (𝟙 B) q = 𝟙 _ := by
  ext p
  exact HomologicalComplex.congr_hom (verticalHomologyComplexMapOfShapes_id B q) p

@[simp]
theorem signedVerticalHomologyComplexMap_comp
    {B B' B'' : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    (f : B ⟶ B') (g : B' ⟶ B'') (q : ℤ) :
    signedVerticalHomologyComplexMap (f ≫ g) q =
      signedVerticalHomologyComplexMap f q ≫ signedVerticalHomologyComplexMap g q := by
  ext p
  exact HomologicalComplex.congr_hom (verticalHomologyComplexMapOfShapes_comp f g q) p

/-- The inherited signed resolution differential normalizes to the actual
row-homology resolution differential in every integer degree. -/
def signedVerticalHomologyComplexIso
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (q : ℤ) :
    signedVerticalHomologyComplex B q ≅ B.verticalHomologyComplexOfShapes q :=
  HomologicalComplex.Hom.isoOfComponents (fun p => signIso _ (p * q)) (fun p p' hp => by
    obtain rfl : p' + 1 = p := hp
    change (((p' + 1) * q).negOnePow • 𝟙 _) ≫
        (B.verticalHomologyComplexOfShapes q).d (p' + 1) p' =
      (q.negOnePow • (B.verticalHomologyComplexOfShapes q).d (p' + 1) p') ≫
        ((p' * q).negOnePow • 𝟙 _)
    simp only [Linear.units_smul_comp, Linear.comp_units_smul,
      Category.id_comp, Category.comp_id, smul_smul,
      add_mul, one_mul, Int.negOnePow_add, mul_comm])

/-- The normalization has the literal all-integer sign `(-1)^(p*q)`. -/
@[simp]
theorem signedVerticalHomologyComplexIso_hom_f
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (q p : ℤ) :
    (signedVerticalHomologyComplexIso B q).hom.f p =
      (p * q).negOnePow • 𝟙 ((B.X p).homology q) := rfl

/-- The inverse normalization has the same all-integer sign. -/
@[simp]
theorem signedVerticalHomologyComplexIso_inv_f
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (q p : ℤ) :
    (signedVerticalHomologyComplexIso B q).inv.f p =
      (p * q).negOnePow • 𝟙 ((B.X p).homology q) := rfl

/-- The all-integer sign normalization commutes with the actual homology
maps induced by bicomplex morphisms. -/
@[reassoc]
theorem signedVerticalHomologyComplexIso_naturality
    {B B' : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
    (f : B ⟶ B') (q : ℤ) :
    signedVerticalHomologyComplexMap f q ≫ (signedVerticalHomologyComplexIso B' q).hom =
      (signedVerticalHomologyComplexIso B q).hom ≫ verticalHomologyComplexMapOfShapes f q := by
  ext p
  change homologyMap (f.f p) q ≫ ((p * q).negOnePow • 𝟙 _) =
    ((p * q).negOnePow • 𝟙 _) ≫ homologyMap (f.f p) q
  simp only [Linear.comp_units_smul, Linear.units_smul_comp,
    Category.comp_id, Category.id_comp]

end SignedIntegerRows

section DerivedFunctor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasProjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- An actual projective resolution of the horizontal homology computes
the homology of the signed mapped row-homology complex. Its native
resolution comparison, rather than a supplied derived-object isomorphism,
identifies this with the ordinary derived functor. -/
def signedVerticalHomologyLeftDerivedIso
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (q : ℤ) (s : ∀ p : ℤ, Splitting (B.X p))
    (F : C ⥤ D) [F.Additive]
    {X : C} (R : ProjectiveResolution X)
    (hR : R.complex =
      (ComplexShape.embeddingDownNatToInt.restrictionFunctor C).obj
        (B.verticalHomologyComplexOfShapes q))
    (n : ℕ) :
    ((ComplexShape.embeddingDownNatToInt.restrictionFunctor D).obj
      (signedVerticalHomologyComplex
        (((F.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
          (ComplexShape.down ℤ)).obj B) q)).homology n ≅
      (F.leftDerived n).obj X := by
  let G := ComplexShape.embeddingDownNatToInt.restrictionFunctor D
  let e₁ := G.mapIso (signedVerticalHomologyComplexIso
    (((F.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
      (ComplexShape.down ℤ)).obj B) q)
  let e₂ := G.mapIso (verticalHomologyComplexMapFunctorIso B q s F)
  let e₃ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).mapIso (eqToIso hR).symm
  exact (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).mapIso
      (e₁ ≪≫ e₂ ≪≫ e₃) ≪≫ (R.isoLeftDerivedObj F n).symm

end DerivedFunctor

end HomologicalComplex₂

end
