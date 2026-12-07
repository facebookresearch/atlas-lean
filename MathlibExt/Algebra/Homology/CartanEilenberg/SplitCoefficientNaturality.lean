/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.SecondPage

/-!
# Coefficient naturality of split-direction Cartan–Eilenberg homology

The split-direction homology comparison commutes with a natural
transformation between additive functors. This is obtained from the
represented homology data of the split complex. No exactness hypothesis
on either functor is used.

For integer bicomplexes, the same coefficient map commutes with the sign
normalization of the row-homology complex. Together these equations give
the coefficient square needed before identifying a second page with
ordinary derived functors.
-/

@[expose] public noncomputable section

universe u v uD vD u₁ u₂

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [CategoryWithHomology D]
  {I : Type u₁} {c : ComplexShape I}
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The split-complex homology chart preserves a change of additive functor. -/
@[reassoc]
lemma Splitting.mapHomologyIso_coefficient_naturality
    {K : HomologicalComplex C c} (s : Splitting K) (τ : F ⟶ G) (i : I) :
    homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i ≫
        (s.mapHomologyIso G i).hom =
      (s.mapHomologyIso F i).hom ≫ τ.app (K.homology i) := by
  letI := s.preservesLeftHomologyOf F i
  letI := s.preservesRightHomologyOf F i
  letI := s.preservesLeftHomologyOf G i
  letI := s.preservesRightHomologyOf G i
  change ShortComplex.homologyMap ((K.sc i).mapNatTrans τ) ≫
      ((K.sc i).mapHomologyIso G).hom =
    ((K.sc i).mapHomologyIso F).hom ≫ τ.app (K.sc i).homology
  rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [CategoryWithHomology D]
  {I₁ : Type u₁} {I₂ : Type u₂}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- A change of coefficient functor acts on both component directions. -/
def mapBicomplexCoefficient (B : HomologicalComplex₂ C c₁ c₂) (τ : F ⟶ G) :
    (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj B) ⟶
      (((G.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj B) :=
  (NatTrans.mapHomologicalComplex (NatTrans.mapHomologicalComplex τ c₂) c₁).app B

@[simp]
lemma mapBicomplexCoefficient_f_f (B : HomologicalComplex₂ C c₁ c₂)
    (τ : F ⟶ G) (p : I₁) (q : I₂) :
    ((mapBicomplexCoefficient B τ).f p).f q = τ.app ((B.X p).X q) := rfl

@[simp]
lemma mapBicomplexCoefficient_id (B : HomologicalComplex₂ C c₁ c₂) :
    mapBicomplexCoefficient B (𝟙 F) = 𝟙 _ := by
  ext p q
  rfl

@[simp]
lemma mapBicomplexCoefficient_comp (B : HomologicalComplex₂ C c₁ c₂)
    (τ : F ⟶ G) (σ : G ⟶ H) :
    mapBicomplexCoefficient B (τ ≫ σ) =
      mapBicomplexCoefficient B τ ≫ mapBicomplexCoefficient B σ := by
  ext p q
  rfl

/-- Coefficient change after taking homology in the second direction. -/
def mappedVerticalHomologyCoefficientMap (B : HomologicalComplex₂ C c₁ c₂)
    (τ : F ⟶ G) (q : I₂) :
    verticalHomologyComplexOfShapes
        (((F.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj B) q ⟶
      verticalHomologyComplexOfShapes
        (((G.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj B) q :=
  verticalHomologyComplexMapOfShapes (mapBicomplexCoefficient B τ) q

@[simp]
lemma mappedVerticalHomologyCoefficientMap_f
    (B : HomologicalComplex₂ C c₁ c₂) (τ : F ⟶ G) (q : I₂) (p : I₁) :
    (mappedVerticalHomologyCoefficientMap B τ q).f p =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex τ c₂).app (B.X p)) q := rfl

/-- The second-direction comparison keeps the induced coefficient map. -/
@[reassoc]
lemma verticalHomologyComplexMapFunctorIso_coefficient_naturality
    (B : HomologicalComplex₂ C c₁ c₂) (q : I₂)
    (s : ∀ p : I₁, HomologicalComplex.Splitting (B.X p)) (τ : F ⟶ G) :
    mappedVerticalHomologyCoefficientMap B τ q ≫
        (verticalHomologyComplexMapFunctorIso B q s G).hom =
      (verticalHomologyComplexMapFunctorIso B q s F).hom ≫
        (NatTrans.mapHomologicalComplex τ c₁).app
          (B.verticalHomologyComplexOfShapes q) := by
  ext p
  exact (s p).mapHomologyIso_coefficient_naturality τ q

@[simp]
lemma mappedVerticalHomologyCoefficientMap_id
    (B : HomologicalComplex₂ C c₁ c₂) (q : I₂) :
    mappedVerticalHomologyCoefficientMap B (𝟙 F) q = 𝟙 _ := by
  rw [mappedVerticalHomologyCoefficientMap, mapBicomplexCoefficient_id,
    verticalHomologyComplexMapOfShapes_id]

@[simp]
lemma mappedVerticalHomologyCoefficientMap_comp
    (B : HomologicalComplex₂ C c₁ c₂) (τ : F ⟶ G) (σ : G ⟶ H) (q : I₂) :
    mappedVerticalHomologyCoefficientMap B (τ ≫ σ) q =
      mappedVerticalHomologyCoefficientMap B τ q ≫
        mappedVerticalHomologyCoefficientMap B σ q := by
  rw [mappedVerticalHomologyCoefficientMap, mapBicomplexCoefficient_comp,
    verticalHomologyComplexMapOfShapes_comp]

section SignedRows

variable (B : HomologicalComplex₂ C (.down ℤ) (.down ℤ))
  (q : ℤ) (s : ∀ p : ℤ, HomologicalComplex.Splitting (B.X p))

/-- The signed mapped row is compared with the image of the original
row-homology complex by sign normalization and split homology. -/
def mappedSignedVerticalHomologyIso (F : C ⥤ D) [F.Additive] :
    signedVerticalHomologyComplex
        (((F.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj B) q ≅
      (F.mapHomologicalComplex (.down ℤ)).obj (B.verticalHomologyComplexOfShapes q) :=
  signedVerticalHomologyComplexIso
      (((F.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj B) q ≪≫
    verticalHomologyComplexMapFunctorIso B q s F

/-- The coefficient map uses the same signed row differential. -/
def mappedSignedVerticalHomologyCoefficientMap (τ : F ⟶ G) :
    signedVerticalHomologyComplex
        (((F.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj B) q ⟶
      signedVerticalHomologyComplex
        (((G.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj B) q :=
  signedVerticalHomologyComplexMap (mapBicomplexCoefficient B τ) q

/-- Sign normalization and represented homology commute with coefficient change. -/
@[reassoc]
lemma mappedSignedVerticalHomologyIso_coefficient_naturality (τ : F ⟶ G) :
    mappedSignedVerticalHomologyCoefficientMap B q τ ≫
        (mappedSignedVerticalHomologyIso B q s G).hom =
      (mappedSignedVerticalHomologyIso B q s F).hom ≫
        (NatTrans.mapHomologicalComplex τ (.down ℤ)).app
          (B.verticalHomologyComplexOfShapes q) := by
  let BF := ((F.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj B
  let BG := ((G.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj B
  let a := (signedVerticalHomologyComplexIso BF q).hom
  let b := (signedVerticalHomologyComplexIso BG q).hom
  let c := (verticalHomologyComplexMapFunctorIso B q s F).hom
  let d := (verticalHomologyComplexMapFunctorIso B q s G).hom
  let m := mappedSignedVerticalHomologyCoefficientMap B q τ
  let n := mappedVerticalHomologyCoefficientMap B τ q
  let t := (NatTrans.mapHomologicalComplex τ (.down ℤ)).app
    (B.verticalHomologyComplexOfShapes q)
  have hs : m ≫ b = a ≫ n :=
    signedVerticalHomologyComplexIso_naturality (mapBicomplexCoefficient B τ) q
  have hc : n ≫ d = c ≫ t :=
    verticalHomologyComplexMapFunctorIso_coefficient_naturality B q s τ
  change m ≫ (b ≫ d) = (a ≫ c) ≫ t
  exact (Category.assoc m b d).symm.trans
    ((congrArg (fun z => z ≫ d) hs).trans
      ((Category.assoc a n d).trans
        ((congrArg (fun z => a ≫ z) hc).trans (Category.assoc a c t).symm)))

end SignedRows

end HomologicalComplex₂
