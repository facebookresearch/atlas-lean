/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.Constructor
public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.DataNaturality

/-!
# Additive coefficient change of cofiber-map homotopies

The native coefficient isomorphism transports both the supplied target
homotopy and the second source data. The resulting map homotopy is
exactly the additive image of the original homotopy, precomposed with
that isomorphism. The statement concerns actual complexes and requires
no exactness assumption on the additive functor.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w

namespace HomologicalComplex.homotopyCofiber.MapHomotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G K : HomologicalComplex C c} (φ : F ⟶ G) [HasHomotopyCofiber φ]
  (J : C ⥤ D) [J.Additive]
  [HasHomotopyCofiber ((J.mapHomologicalComplex c).map φ)]

/-- Transport an actual cofiber map through the native coefficient isomorphism. -/
def coefficientMap (f : homotopyCofiber φ ⟶ K) :
    homotopyCofiber ((J.mapHomologicalComplex c).map φ) ⟶
      (J.mapHomologicalComplex c).obj K :=
  (mapHomologicalComplexObjIso φ J).inv ≫ (J.mapHomologicalComplex c).map f

private theorem inr_coefficientIso_inv :
    inr ((J.mapHomologicalComplex c).map φ) ≫ (mapHomologicalComplexObjIso φ J).inv =
      (J.mapHomologicalComplex c).map (inr φ) := by
  rw [← inr_mapHomologicalComplexObjIso_hom φ J, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem inr_coefficientMap (f : homotopyCofiber φ ⟶ K) :
    inr ((J.mapHomologicalComplex c).map φ) ≫ coefficientMap φ J f =
      (J.mapHomologicalComplex c).map (inr φ ≫ f) := by
  rw [coefficientMap, ← Category.assoc, inr_coefficientIso_inv, ← Functor.map_comp]

private theorem inlX_coefficientMap_f (f : homotopyCofiber φ ⟶ K)
    (i j : ι) (hji : c.Rel j i) :
    inlX ((J.mapHomologicalComplex c).map φ) i j hji ≫ (coefficientMap φ J f).f j =
      J.map (inlX φ i j hji ≫ f.f j) := by
  change inlX ((J.mapHomologicalComplex c).map φ) i j hji ≫
      (mapHomologicalComplexObjXIso φ J j).inv ≫ J.map (f.f j) = _
  rw [inlX_mapHomologicalComplexObjXIso_inv_assoc, ← Functor.map_comp]

variable {f₁ f₂ : homotopyCofiber φ ⟶ K}
  (H : Homotopy (inr φ ≫ f₁) (inr φ ≫ f₂)) (γ : SecondSourceData F K)

/-- The target-map homotopy transported by the actual native coefficient comparison. -/
def coefficientTargetHomotopy :
    Homotopy (inr ((J.mapHomologicalComplex c).map φ) ≫ coefficientMap φ J f₁)
      (inr ((J.mapHomologicalComplex c).map φ) ≫ coefficientMap φ J f₂) :=
  (Homotopy.ofEq (inr_coefficientMap φ J f₁)).trans
    ((J.mapHomotopy H).trans (Homotopy.ofEq (inr_coefficientMap φ J f₂).symm))

@[simp]
theorem coefficientTargetHomotopy_hom (i j : ι) :
    (coefficientTargetHomotopy φ J H).hom i j = J.map (H.hom i j) := by
  simp [coefficientTargetHomotopy, Homotopy.trans, Homotopy.ofEq]

variable (hsource : ∀ i j (hji : c.Rel j i),
  inlX φ i j hji ≫ f₁.f j = boundary γ i j hji + φ.f i ≫ H.hom i j +
    inlX φ i j hji ≫ f₂.f j)

/-- The actual signed source condition is transported through an additive functor. -/
theorem coefficient_source_condition (i j : ι) (hji : c.Rel j i) :
    inlX ((J.mapHomologicalComplex c).map φ) i j hji ≫
      (coefficientMap φ J f₁).f j =
        boundary (mapCoefficients J γ) i j hji +
          ((J.mapHomologicalComplex c).map φ).f i ≫
            (coefficientTargetHomotopy φ J H).hom i j +
              inlX ((J.mapHomologicalComplex c).map φ) i j hji ≫
                (coefficientMap φ J f₂).f j := by
  rw [inlX_coefficientMap_f, inlX_coefficientMap_f,
    boundary_mapCoefficients, coefficientTargetHomotopy_hom]
  simpa only [Functor.map_add, Functor.map_comp] using congrArg (fun z => J.map z) (hsource i j hji)

/-- Construct the transported homotopy from the actual mapped target and source data. -/
def descHomotopyCoefficients : Homotopy (coefficientMap φ J f₁) (coefficientMap φ J f₂) :=
  descHomotopyAnyShape ((J.mapHomologicalComplex c).map φ)
    (coefficientTargetHomotopy φ J H) (mapCoefficients J γ)
      (coefficient_source_condition φ J H γ hsource)

/-- The source-data construction commutes with native additive mapping
and the actual cofiber coefficient isomorphism. -/
theorem descHomotopyCoefficients_eq_mapHomotopy :
    descHomotopyCoefficients φ J H γ hsource =
      (J.mapHomotopy (descHomotopyAnyShape φ H γ hsource)).compLeft
        (mapHomologicalComplexObjIso φ J).inv := by
  ext i j
  by_cases hji : c.Rel j i
  · by_cases hi : c.Rel i (c.next i)
    · apply ext_from_X ((J.mapHomologicalComplex c).map φ) (c.next i) i hi
      · simp only [descHomotopyCoefficients, inlX_descHomotopyAnyShape_hom,
          mapCoefficients, Homotopy.compLeft_hom, Functor.mapHomotopy_hom]
        change J.map (γ (c.next i) j ⟨i, hji, hi⟩) =
          inlX ((J.mapHomologicalComplex c).map φ) (c.next i) i hi ≫
            (mapHomologicalComplexObjXIso φ J i).inv ≫
              J.map ((descHomotopyAnyShape φ H γ hsource).hom i j)
        rw [inlX_mapHomologicalComplexObjXIso_inv_assoc, ← Functor.map_comp,
          inlX_descHomotopyAnyShape_hom]
      · simp only [descHomotopyCoefficients, inrX_descHomotopyAnyShape_hom,
          coefficientTargetHomotopy_hom, Homotopy.compLeft_hom, Functor.mapHomotopy_hom]
        change J.map (H.hom i j) =
          inrX ((J.mapHomologicalComplex c).map φ) i ≫
            (mapHomologicalComplexObjXIso φ J i).inv ≫
              J.map ((descHomotopyAnyShape φ H γ hsource).hom i j)
        rw [inrX_mapHomologicalComplexObjXIso_inv_assoc, ← Functor.map_comp,
          inrX_descHomotopyAnyShape_hom]
    · apply ext_from_X' ((J.mapHomologicalComplex c).map φ) i hi
      simp only [descHomotopyCoefficients, inrX_descHomotopyAnyShape_hom,
        coefficientTargetHomotopy_hom, Homotopy.compLeft_hom, Functor.mapHomotopy_hom]
      change J.map (H.hom i j) =
        inrX ((J.mapHomologicalComplex c).map φ) i ≫
          (mapHomologicalComplexObjXIso φ J i).inv ≫
            J.map ((descHomotopyAnyShape φ H γ hsource).hom i j)
      rw [inrX_mapHomologicalComplexObjXIso_inv_assoc, ← Functor.map_comp,
        inrX_descHomotopyAnyShape_hom]
  · simp only [Homotopy.zero _ _ _ hji]

end HomologicalComplex.homotopyCofiber.MapHomotopy
