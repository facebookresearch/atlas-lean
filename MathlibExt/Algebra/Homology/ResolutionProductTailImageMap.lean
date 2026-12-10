/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailMap
public import MathlibExt.Algebra.Homology.ResolutionProductTailImageFiltration

/-!
# Naturality of the actual product-total homology image filtration

Every bicomplex map induces maps of the images of tail cohomology in the
same chosen product-total cohomology. The maps preserve all ordered image
inclusions, their actual maps to the total, and the original graded
cokernel projections. They use native image maps, so the bicomplex map is
not required to be monic, epic or a quasi-isomorphism.

These are actual filtration maps. No comparison between an infinity page
and a graded object, or convergence assertion, is assumed or concluded.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  {K L : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)]

private def dualResolutionTailHomologyArrow (φ : K ⟶ L) (p n : ℤ) :
    Arrow.mk (HomologicalComplex.homologyMap (L.dualResolutionTailInclusion p) n) ⟶
      Arrow.mk (HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n) :=
  Arrow.homMk' (HomologicalComplex.homologyMap (dualResolutionTailHom φ p) n)
    (HomologicalComplex.homologyMap (dualResolutionTotalHom φ) n) (by
      rw [← HomologicalComplex.homologyMap_comp, dualResolutionTailHom_inclusion,
        HomologicalComplex.homologyMap_comp])

/-- The actual native image map, retaining both arbitrarily chosen subobject representatives. -/
def dualResolutionTailHomologyImageHom (φ : K ⟶ L) (p n : ℤ) :
    (L.dualResolutionTailHomologyImage p n : D) ⟶
      (K.dualResolutionTailHomologyImage p n : D) :=
  (Subobject.underlyingIso
      (image.ι (HomologicalComplex.homologyMap (L.dualResolutionTailInclusion p) n))).hom ≫
    image.map (dualResolutionTailHomologyArrow φ p n) ≫
      (Subobject.underlyingIso
        (image.ι (HomologicalComplex.homologyMap (K.dualResolutionTailInclusion p) n))).inv

/-- The image map preserves its original inclusion into chosen-total cohomology. -/
@[reassoc]
theorem dualResolutionTailHomologyImageHom_toTotal (φ : K ⟶ L) (p n : ℤ) :
    dualResolutionTailHomologyImageHom φ p n ≫
        (K.dualResolutionTailHomologyImage p n).arrow =
      (L.dualResolutionTailHomologyImage p n).arrow ≫
        HomologicalComplex.homologyMap (dualResolutionTotalHom φ) n := by
  dsimp only [dualResolutionTailHomologyImageHom, dualResolutionTailHomologyImage]
  simp only [Category.assoc, Subobject.underlyingIso_arrow, image.map_ι,
    Subobject.underlyingIso_hom_comp_eq_mk_assoc] <;> rfl

/-- Every ordered pair of resolution cuts retains the same actual image square. -/
@[reassoc]
theorem dualResolutionTailHomologyImageHom_cut (φ : K ⟶ L)
    (a b n : ℤ) (hab : a ≤ b) :
    L.dualResolutionTailHomologyImageMap a b n hab ≫
        dualResolutionTailHomologyImageHom φ a n =
      dualResolutionTailHomologyImageHom φ b n ≫
        K.dualResolutionTailHomologyImageMap a b n hab := by
  apply (cancel_mono (K.dualResolutionTailHomologyImage a n).arrow).1
  simp only [Category.assoc, dualResolutionTailHomologyImageHom_toTotal,
    dualResolutionTailHomologyImageHom_toTotal_assoc,
    dualResolutionTailHomologyImageMap_toTotal,
    dualResolutionTailHomologyImageMap_toTotal_assoc]

/-- The actual decreasing image-filtration diagrams are natural in the bicomplex. -/
def dualResolutionTailHomologyFiltrationHom (φ : K ⟶ L) (n : ℤ) :
    L.dualResolutionTailHomologyFiltration n ⟶ K.dualResolutionTailHomologyFiltration n where
  app p := dualResolutionTailHomologyImageHom φ (Opposite.unop p) n
  naturality p q f :=
    dualResolutionTailHomologyImageHom_cut φ (Opposite.unop q)
      (Opposite.unop p) n (leOfHom f.unop)

/-- The original filtration inclusions commute with the actual total-cohomology map. -/
theorem dualResolutionTailHomologyFiltrationHom_inclusion (φ : K ⟶ L) (n : ℤ) :
    dualResolutionTailHomologyFiltrationHom φ n ≫
        K.dualResolutionTailHomologyFiltrationInclusion n =
      L.dualResolutionTailHomologyFiltrationInclusion n ≫
        (Functor.const ℤᵒᵖ).map (HomologicalComplex.homologyMap (dualResolutionTotalHom φ) n) := by
  ext p
  exact dualResolutionTailHomologyImageHom_toTotal φ (Opposite.unop p) n

/-- The original epimorphic tail-to-image map is natural for every bicomplex map. -/
@[reassoc]
theorem dualResolutionTailHomologyToImage_hom (φ : K ⟶ L) (p n : ℤ) :
    HomologicalComplex.homologyMap (dualResolutionTailHom φ p) n ≫
        K.dualResolutionTailHomologyToImage p n =
      L.dualResolutionTailHomologyToImage p n ≫ dualResolutionTailHomologyImageHom φ p n := by
  apply (cancel_mono (K.dualResolutionTailHomologyImage p n).arrow).1
  simp only [Category.assoc, dualResolutionTailHomologyToImage_toTotal,
    dualResolutionTailHomologyToImage_toTotal_assoc,
    dualResolutionTailHomologyImageHom_toTotal]
  rw [← HomologicalComplex.homologyMap_comp, dualResolutionTailHom_inclusion,
    HomologicalComplex.homologyMap_comp]

/-- The graded map is the actual cokernel map of the consecutive image square. -/
def dualResolutionTailHomologyGradedHom (φ : K ⟶ L) (p n : ℤ) :
    L.dualResolutionTailHomologyGraded p n ⟶ K.dualResolutionTailHomologyGraded p n :=
  cokernel.map _ _ (dualResolutionTailHomologyImageHom φ (p + 1) n)
    (dualResolutionTailHomologyImageHom φ p n) (by
      simpa only [dualResolutionTailHomologyImageMap_step] using
        dualResolutionTailHomologyImageHom_cut φ p (p + 1) n (by omega))

/-- The graded map keeps the original cokernel projection. -/
@[reassoc (attr := simp)]
theorem dualResolutionTailHomologyGradedHom_π (φ : K ⟶ L) (p n : ℤ) :
    cokernel.π (L.dualResolutionTailHomologyStep p n) ≫
        dualResolutionTailHomologyGradedHom φ p n =
      dualResolutionTailHomologyImageHom φ p n ≫
        cokernel.π (K.dualResolutionTailHomologyStep p n) := by
  simp only [dualResolutionTailHomologyGradedHom, cokernel.map, cokernel.π_desc]

/-- Passing from an actual tail to its actual graded image quotient is natural. -/
@[reassoc]
theorem dualResolutionTailHomologyToGraded_hom (φ : K ⟶ L) (p n : ℤ) :
    HomologicalComplex.homologyMap (dualResolutionTailHom φ p) n ≫
        K.dualResolutionTailHomologyToGraded p n =
      L.dualResolutionTailHomologyToGraded p n ≫ dualResolutionTailHomologyGradedHom φ p n := by
  simp only [dualResolutionTailHomologyToGraded, Category.assoc,
    dualResolutionTailHomologyGradedHom_π]
  simpa only [Category.assoc] using congrArg (fun f => f ≫ cokernel.π (K.dualResolutionTailHomologyStep p n))
    (dualResolutionTailHomologyToImage_hom φ p n)

@[simp]
theorem dualResolutionTailHomologyImageHom_id (p n : ℤ) :
    dualResolutionTailHomologyImageHom (𝟙 K) p n = 𝟙 _ := by
  apply (cancel_mono (K.dualResolutionTailHomologyImage p n).arrow).1
  simp only [dualResolutionTailHomologyImageHom_toTotal, dualResolutionTotalHom_id,
    HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id]

@[simp]
theorem dualResolutionTailHomologyGradedHom_id (p n : ℤ) :
    dualResolutionTailHomologyGradedHom (𝟙 K) p n = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailHomologyStep p n))).1
  simp only [dualResolutionTailHomologyGradedHom_π, dualResolutionTailHomologyImageHom_id,
    Category.id_comp, Category.comp_id]

variable {M : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)} [M.HasTotal (.down ℤ)]

@[reassoc (attr := simp)]
theorem dualResolutionTailHomologyImageHom_comp (φ : K ⟶ L) (ψ : L ⟶ M) (p n : ℤ) :
    dualResolutionTailHomologyImageHom (φ ≫ ψ) p n =
      dualResolutionTailHomologyImageHom ψ p n ≫ dualResolutionTailHomologyImageHom φ p n := by
  apply (cancel_mono (K.dualResolutionTailHomologyImage p n).arrow).1
  simp only [Category.assoc, dualResolutionTailHomologyImageHom_toTotal,
    dualResolutionTailHomologyImageHom_toTotal_assoc,
    dualResolutionTotalHom_comp, HomologicalComplex.homologyMap_comp]

@[reassoc (attr := simp)]
theorem dualResolutionTailHomologyGradedHom_comp (φ : K ⟶ L) (ψ : L ⟶ M) (p n : ℤ) :
    dualResolutionTailHomologyGradedHom (φ ≫ ψ) p n =
      dualResolutionTailHomologyGradedHom ψ p n ≫ dualResolutionTailHomologyGradedHom φ p n := by
  apply (cancel_epi (cokernel.π (M.dualResolutionTailHomologyStep p n))).1
  simp only [Category.assoc, dualResolutionTailHomologyGradedHom_π,
    dualResolutionTailHomologyGradedHom_π_assoc, dualResolutionTailHomologyImageHom_comp]

end HomologicalComplex₂
