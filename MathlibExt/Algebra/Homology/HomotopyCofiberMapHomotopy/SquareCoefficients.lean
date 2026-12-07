/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.SquareWitness
public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.Coefficients
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.HomotopyCoefficients

/-!
# Additive naturality of a square-witness change

An additive functor maps both square homotopies and their second witness.
Their signed boundary condition is preserved. The resulting homotopy of
the mapped cofiber maps is exactly the additive image of the original
map homotopy, transported by the two native coefficient isomorphisms.
No flatness or exactness condition is required.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w

namespace HomologicalComplex.homotopyCofiber.MapHomotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' : HomologicalComplex C c} {φ : F ⟶ G} {ψ : F' ⟶ G'}
  [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]
  {a : F ⟶ F'} {b : G ⟶ G'}
  (H₁ H₂ : Homotopy (φ ≫ b) (a ≫ ψ))
  (Z : SecondSourceData F G')
  (hZ : ∀ i j (hji : c.Rel j i), H₁.hom i j = boundary Z i j hji + H₂.hom i j)
  (J : C ⥤ D) [J.Additive]
  [HasHomotopyCofiber ((J.mapHomologicalComplex c).map φ)]
  [HasHomotopyCofiber ((J.mapHomologicalComplex c).map ψ)]

/-- The actual second-witness condition is preserved by additive coefficient change. -/
theorem coefficient_square_condition (i j : ι) (hji : c.Rel j i) :
    (mapSquareHomotopy J H₁).hom i j = boundary (mapCoefficients J Z) i j hji +
      (mapSquareHomotopy J H₂).hom i j := by
  simpa only [mapSquareHomotopy_hom, boundary_mapCoefficients, Functor.map_add] using
    congrArg (fun z => J.map z) (hZ i j hji)

private theorem coefficient_squareMap_eq
    (H : Homotopy (φ ≫ b) (a ≫ ψ)) :
    coefficientMap φ J (mapOfHomotopyAnyShape H) ≫ (mapHomologicalComplexObjIso ψ J).hom =
      mapOfHomotopyAnyShape (mapSquareHomotopy J H) := by
  rw [coefficientMap, Category.assoc, mapOfHomotopyAnyShape_mapHomologicalComplexObjIso_hom]
  simp

/-- Map the original map homotopy and transport its endpoints through the
actual source and target cofiber coefficient isomorphisms. -/
def coefficientSquareWitnessHomotopy :
    Homotopy (mapOfHomotopyAnyShape (mapSquareHomotopy J H₁))
      (mapOfHomotopyAnyShape (mapSquareHomotopy J H₂)) :=
  (Homotopy.ofEq (coefficient_squareMap_eq J H₁).symm).trans
    ((((J.mapHomotopy (homotopyOfSquareWitnessChange H₁ H₂ Z hZ)).compLeft
      (mapHomologicalComplexObjIso φ J).inv).compRight
        (mapHomologicalComplexObjIso ψ J).hom).trans
      (Homotopy.ofEq (coefficient_squareMap_eq J H₂)))

private theorem coefficientSquareWitnessHomotopy_hom (i j : ι) :
    (coefficientSquareWitnessHomotopy H₁ H₂ Z hZ J).hom i j =
      (mapHomologicalComplexObjIso φ J).inv.f i ≫
        J.map ((homotopyOfSquareWitnessChange H₁ H₂ Z hZ).hom i j) ≫
          (mapHomologicalComplexObjIso ψ J).hom.f j := by
  simp [coefficientSquareWitnessHomotopy, Homotopy.trans, Homotopy.ofEq, Category.assoc]

/-- The map homotopy constructed from the mapped second witness is the
actual transported additive image of the original map homotopy. -/
theorem squareWitnessChange_mapCoefficients :
    homotopyOfSquareWitnessChange (mapSquareHomotopy J H₁) (mapSquareHomotopy J H₂)
      (mapCoefficients J Z) (coefficient_square_condition H₁ H₂ Z hZ J) =
        coefficientSquareWitnessHomotopy H₁ H₂ Z hZ J := by
  ext i j
  by_cases hji : c.Rel j i
  · by_cases hi : c.Rel i (c.next i)
    · apply ext_from_X ((J.mapHomologicalComplex c).map φ) (c.next i) i hi
      · rw [inlX_homotopyOfSquareWitnessChange_hom,
          coefficientSquareWitnessHomotopy_hom]
        change J.map (Z (c.next i) j ⟨i, hji, hi⟩) ≫
            inrX ((J.mapHomologicalComplex c).map ψ) j =
          inlX ((J.mapHomologicalComplex c).map φ) (c.next i) i hi ≫
            (mapHomologicalComplexObjXIso φ J i).inv ≫
              J.map ((homotopyOfSquareWitnessChange H₁ H₂ Z hZ).hom i j) ≫
                (mapHomologicalComplexObjXIso ψ J j).hom
        rw [inlX_mapHomologicalComplexObjXIso_inv_assoc,
          ← Functor.map_comp_assoc, inlX_homotopyOfSquareWitnessChange_hom,
          Functor.map_comp, Category.assoc, map_inrX_mapHomologicalComplexObjXIso_hom]
      · rw [inrX_homotopyOfSquareWitnessChange_hom,
          coefficientSquareWitnessHomotopy_hom]
        change 0 = inrX ((J.mapHomologicalComplex c).map φ) i ≫
          (mapHomologicalComplexObjXIso φ J i).inv ≫
            J.map ((homotopyOfSquareWitnessChange H₁ H₂ Z hZ).hom i j) ≫
              (mapHomologicalComplexObjXIso ψ J j).hom
        rw [inrX_mapHomologicalComplexObjXIso_inv_assoc,
          ← Functor.map_comp_assoc, inrX_homotopyOfSquareWitnessChange_hom,
          Functor.map_zero, zero_comp]
    · apply ext_from_X' ((J.mapHomologicalComplex c).map φ) i hi
      rw [inrX_homotopyOfSquareWitnessChange_hom,
        coefficientSquareWitnessHomotopy_hom]
      change 0 = inrX ((J.mapHomologicalComplex c).map φ) i ≫
        (mapHomologicalComplexObjXIso φ J i).inv ≫
          J.map ((homotopyOfSquareWitnessChange H₁ H₂ Z hZ).hom i j) ≫
            (mapHomologicalComplexObjXIso ψ J j).hom
      rw [inrX_mapHomologicalComplexObjXIso_inv_assoc,
        ← Functor.map_comp_assoc, inrX_homotopyOfSquareWitnessChange_hom,
        Functor.map_zero, zero_comp]
  · simp only [Homotopy.zero _ _ _ hji]

end HomologicalComplex.homotopyCofiber.MapHomotopy
