/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailFiniteCycleStage

/-!
# finite incoming boundary images

Explicit integer endpoint isomorphisms compare the finite incoming
spectral-object boundary with the boundary of the original
physical prefix/layer quotient sequence. The resulting image comparison
transports the recursive initial-page boundary subobject.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject CategoryTheory.SpectralSequence
open CategoryTheory.Abelian.SpectralObject.InitialPageFiniteCycles HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

local notation "X" => K.dualResolutionTailSpectralObject
local notation "S" => K.dualResolutionTailSpectralSequence

private def middleIso (p : ℤ) : mk₁ (middleArrow p) ≅
    mk₁ (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp; omega)) :=
  isoMk₁ (eqToIso (show ((-p - 1 : ℤ) : EInt) = ((-(p + 1) : ℤ) : EInt) by congr 1; omega))
    (Iso.refl _) (Subsingleton.elim _ _)

private def rightIso (p : ℤ) (k : ℕ) : mk₁ (boundaryRightArrow p k) ≅
    mk₁ (homOfLE (show ((-p : ℤ) : EInt) ≤ ((-(p - (k : ℤ)) : ℤ) : EInt) by simp; omega)) :=
  isoMk₁ (Iso.refl _)
    (eqToIso (by
      cases k <;> dsimp [boundaryRightIndex]
      all_goals congr 1 <;> omega))
    (Subsingleton.elim _ _)

private def layerIso (p n : ℤ) : (X.H n).obj (mk₁ (middleArrow p)) ≅ (layer K p).homology n :=
  (X.H n).mapIso (middleIso p) ≪≫ K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)

private def incomingIso (p n : ℤ) (k : ℕ) :
    (X.H (n - 1)).obj (mk₁ (boundaryRightArrow p k)) ≅
      (cokernel (K.dualResolutionTailMap (p - (k : ℤ)) p (by omega))).homology (n - 1) :=
  (X.H (n - 1)).mapIso (rightIso p k) ≪≫
    K.dualResolutionTailIntervalHomologyIso (p - (k : ℤ)) p (n - 1) (by omega)

private abbrev incomingPhysical (p n : ℤ) (k : ℕ) :=
  (physicalTriangleSequence_shortExact K (p - (k : ℤ)) p (p + 1)
    (by omega) (by omega)).δ (n - 1) n (by change n - 1 + 1 = n; omega)

private theorem finiteIncoming_transport (p n : ℤ) (k : ℕ) :
    X.δ (middleArrow p) (boundaryRightArrow p k) (n - 1) n (by omega) ≫
      (layerIso K p n).hom =
        (incomingIso K p n k).hom ≫ incomingPhysical K p n k := by
  have h := (X.δ_naturality (middleArrow p) (boundaryRightArrow p k)
    _ _ (middleIso p).hom (rightIso p k).hom (n - 1) n (by cat_disch) (by omega)).symm
  have h' := congrArg (fun t => t ≫
    (K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom) h
  calc
    _ = (X.H (n - 1)).map (rightIso p k).hom ≫
        X.δ
          (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp; omega))
          (homOfLE (show ((-p : ℤ) : EInt) ≤ ((-(p - (k : ℤ)) : ℤ) : EInt) by simp; omega))
          (n - 1) n (by omega) ≫
        (K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom := by
      simpa only [layerIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using h'
    _ = (X.H (n - 1)).map (rightIso p k).hom ≫
        (K.dualResolutionTailIntervalHomologyIso (p - (k : ℤ)) p (n - 1) (by omega)).hom ≫
        incomingPhysical K p n k := by
      rw [intervalBoundary_physical]
    _ = _ := by simp only [incomingIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]

/-- The recursive incoming boundary is the image of the original
finite physical prefix/layer boundary after its explicit interval comparison. -/
theorem finiteStageBoundarySubobject_physical (p q : ℤ) (k : ℕ) :
    (Subobject.map (finiteStageFirstLayerIso K p q).hom).obj
      (initialPageBoundarySubobject S (p, q) k) =
        Subobject.mk (image.ι ((physicalTriangleSequence_shortExact K
          (p - (k : ℤ)) p (p + 1) (by omega) (by omega)).δ
            (p + q - 1) (p + q) (by omega))) := by
  let δ := X.δ (middleArrow p) (boundaryRightArrow p k) (p + q - 1) (p + q) (by omega)
  let δ' := incomingPhysical K p (p + q) k
  let e₀ := incomingIso K p (p + q) k
  let e₁ := layerIso K p (p + q)
  have hd : δ ≫ e₁.hom = e₀.hom ≫ δ' := finiteIncoming_transport K p (p + q) k
  let F : StrongEpiMonoFactorisation δ' :=
    { I := image δ
      m := image.ι δ ≫ e₁.hom
      e := e₀.inv ≫ factorThruImage δ
      fac := by
        simp only [Category.assoc, image.fac_assoc]
        rw [hd, Iso.inv_hom_id_assoc]
      e_strong_epi := strongEpi_of_epi _ }
  let e := IsImage.isoExt F.toMonoIsImage (Image.isImage δ')
  have he : e.hom ≫ image.ι δ' = image.ι δ ≫ e₁.hom := IsImage.isoExt_hom_m _ _
  change (Subobject.map
    ((X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
      ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl).hom ≫ e₁.hom)).obj
        (initialPageBoundarySubobject S (p, q) k) = _
  rw [Subobject.map_comp]
  change (Subobject.map e₁.hom).obj
    ((Subobject.map
      (X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
        ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl).hom).obj
      (initialPageBoundarySubobject S (p, q) k)) = _
  rw [initialPageBoundarySubobject_transport, Subobject.map_mk]
  exact Subobject.mk_eq_mk_of_comm _ _ e he

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
