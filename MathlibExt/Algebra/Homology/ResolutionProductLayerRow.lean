/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductLayerDegree
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology

/-!
# The single-layer total and its original integer row

The actual layer total is the restriction of its original row along integer
translation. The complex comparison retains the original coprojection in
every degree. Its differential law uses the original totalization profile:
horizontal coefficient one and zero vertical differential in the single
layer.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ComplexShape

/-- Integer translation as a native embedding of the entire chain shape. -/
def integerDownTranslateEmbedding (p : ℤ) : (down ℤ).Embedding (down ℤ) :=
  Embedding.mk' (down ℤ) (down ℤ) (fun i => i - p)
    (by intro i j h; omega)
    (by intro i j; change (j + 1 = i) ↔ ((j - p) + 1 = i - p); omega)

instance (p : ℤ) : (integerDownTranslateEmbedding p).IsRelIff := by
  dsimp only [integerDownTranslateEmbedding]
  infer_instance

end ComplexShape

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The full original row, reindexed by the actual resolution degree. -/
def resolutionLayerTranslatedRow (p : ℤ) : ChainComplex C ℤ :=
  (K.flip.X p).restriction (ComplexShape.integerDownTranslateEmbedding p)

/-- The single-layer total is the actual translated row, as a complex
with its original component maps and totalization signs. -/
def resolutionLayerTotalRowIso (p : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer p
    (K.resolutionSingleLayer p).total (ComplexShape.down ℤ) ≅
      K.resolutionLayerTranslatedRow p := by
  letI := K.hasTotal_resolutionSingleLayer p
  let L := K.resolutionSingleLayer p
  refine (HomologicalComplex.Hom.isoOfComponents
    (fun n => (K.resolutionLayerTotalDegreeIso p n).symm) ?_).symm
  intro n n' hnn'
  have hq : (ComplexShape.down ℤ).Rel (n - p) (n' - p) := by
    change n' + 1 = n at hnn'
    change (n' - p) + 1 = n - p
    omega
  have hp : (ComplexShape.down ℤ).Rel p (p - 1) := by
    change p - 1 + 1 = p
    omega
  have hd₂ : L.d₂ (ComplexShape.down ℤ) (n - p) p n' = 0 := by
    rw [L.d₂_eq (ComplexShape.down ℤ) (n - p) hp n' (by
      change n - p + (p - 1) = n'
      change n' + 1 = n at hnn'
      omega)]
    change _ • (0 ≫ _) = 0
    rw [zero_comp, smul_zero]
  rw [K.resolutionLayerTotalDegreeIso_inv, K.resolutionLayerTotalDegreeIso_inv]
  change
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) p
      ((K.X (n - p)).X p)).inv ≫
      (L.ιTotal (ComplexShape.down ℤ) (n - p) p n (by omega) ≫
        (L.D₁ (ComplexShape.down ℤ) n n' + L.D₂ (ComplexShape.down ℤ) n n')) =
      ((K.d (n - p) (n' - p)).f p) ≫
        ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) p
          ((K.X (n' - p)).X p)).inv ≫
          L.ιTotal (ComplexShape.down ℤ) (n' - p) p n' (by omega))
  rw [comp_add, L.ι_D₁, L.ι_D₂, hd₂, add_zero]
  rw [L.d₁_eq (ComplexShape.down ℤ) hq p n' (by
    change n' - p + p = n'
    omega)]
  change
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) p
      ((K.X (n - p)).X p)).inv ≫
      (1 • (((HomologicalComplex.single C (ComplexShape.down ℤ) p).map
        ((K.d (n - p) (n' - p)).f p)).f p ≫
        L.ιTotal (ComplexShape.down ℤ) (n' - p) p n' (by omega))) = _
  rw [one_smul, HomologicalComplex.single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Native homology of the actual layer is the original row homology in
degree `n-p`; every predecessor, successor and translated index is explicit. -/
def resolutionLayerTotalRowHomologyIso (p n : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer p
    ((K.resolutionSingleLayer p).total (ComplexShape.down ℤ)).homology n ≅
      (K.flip.X p).homology (n - p) := by
  letI := K.hasTotal_resolutionSingleLayer p
  exact (HomologicalComplex.homologyFunctor C (ComplexShape.down ℤ) n).mapIso
      (K.resolutionLayerTotalRowIso p) ≪≫
    (K.flip.X p).restrictionHomologyIso
      (ComplexShape.integerDownTranslateEmbedding p) (n + 1) n (n - 1)
      (ChainComplex.prev ℤ n) (ChainComplex.next ℤ n)
      (show (ComplexShape.integerDownTranslateEmbedding p).f (n + 1) = (n + 1) - p from rfl)
      (show (ComplexShape.integerDownTranslateEmbedding p).f n = n - p from rfl)
      (show (ComplexShape.integerDownTranslateEmbedding p).f (n - 1) = (n - 1) - p from rfl)
      (by rw [ChainComplex.prev]; omega) (by rw [ChainComplex.next]; omega)

/-- The actual layer-to-row complex comparison carries cycles by the
native cycles map and retains the native homology projection square. -/
@[reassoc]
theorem resolutionLayerTotalRowIso_homologyπ_naturality (p n : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer p
    ((K.resolutionSingleLayer p).total (ComplexShape.down ℤ)).homologyπ n ≫
        HomologicalComplex.homologyMap (K.resolutionLayerTotalRowIso p).hom n =
      HomologicalComplex.cyclesMap (K.resolutionLayerTotalRowIso p).hom n ≫
        (K.resolutionLayerTranslatedRow p).homologyπ n :=
  HomologicalComplex.homologyπ_naturality (K.resolutionLayerTotalRowIso p).hom n

/-- Vanishing of the original row makes the actual layer total zero in
every degree through the actual diagonal coordinate iso. -/
theorem resolutionLayerTotal_degree_isZero (p : ℤ)
    (hp : ∀ q, IsZero ((K.X q).X p)) (n : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer p
    IsZero (((K.resolutionSingleLayer p).total (ComplexShape.down ℤ)).X n) := by
  letI := K.hasTotal_resolutionSingleLayer p
  exact (hp (n - p)).of_iso (K.resolutionLayerTotalDegreeIso p n)

/-- The native homology of an actual zero layer is zero. -/
theorem resolutionLayerTotal_homology_isZero (p : ℤ)
    (hp : ∀ q, IsZero ((K.X q).X p)) (n : ℤ) :
    letI := K.hasTotal_resolutionSingleLayer p
    IsZero (((K.resolutionSingleLayer p).total (ComplexShape.down ℤ)).homology n) := by
  letI := K.hasTotal_resolutionSingleLayer p
  exact (HomologicalComplex.ExactAt.of_isZero
    (K.resolutionLayerTotal_degree_isZero p hp n)).isZero_homology

end HomologicalComplex₂
