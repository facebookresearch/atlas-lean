/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.Projective
public import MathlibExt.Algebra.Homology.DerivedTensor.TensorSingle
public import MathlibExt.Algebra.Homology.DerivedTensor.Homology
public import MathlibExt.CategoryTheory.Abelian.LeftDerivedBifunctor
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Actual projective-resolution computation of the tensor model

An actual projective resolution supplies its quasi-isomorphism to a module in degree zero.
Its extension by degree negation is K-projective by the native bounded-projective theorem,
and K-flat by the actual replacement retraction. Thus it computes the tensor model without
an additional K-flatness or coefficient-flatness premise.

The actual tensor-with-single comparison and the three image-degree identifications compare
the model's degree -1 homology with first left-derived tensor. The comparison is natural in
all coefficient-module maps and is built from the actual projective resolution, not supplied
as a resulting isomorphism.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- The actual short complexes in degree one and its integer image degree -1 agree under
the native extension identifications. All three displayed degrees lie in the embedding image. -/
private def extendFirstScIso (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (K.extend ComplexShape.embeddingDownNat).sc (-1) ≅ K.sc 1 := by
  let e₂ := K.extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f (2 : ℕ) = (-2 : ℤ) from rfl)
  let e₁ := K.extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f (1 : ℕ) = (-1 : ℤ) from rfl)
  let e₀ := K.extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f (0 : ℕ) = (0 : ℤ) from rfl)
  refine ShortComplex.isoMk e₂ e₁ e₀ ?_ ?_
  · change e₂.hom ≫ K.d 2 1 =
      (K.extend ComplexShape.embeddingDownNat).d (-2) (-1) ≫ e₁.hom
    rw [K.extend_d_eq ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f (2 : ℕ) = (-2 : ℤ) from rfl)
      (show ComplexShape.embeddingDownNat.f (1 : ℕ) = (-1 : ℤ) from rfl)]
    simp only [e₂, e₁, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change e₁.hom ≫ K.d 1 0 =
      (K.extend ComplexShape.embeddingDownNat).d (-1) 0 ≫ e₀.hom
    rw [K.extend_d_eq ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f (1 : ℕ) = (-1 : ℤ) from rfl)
      (show ComplexShape.embeddingDownNat.f (0 : ℕ) = (0 : ℤ) from rfl)]
    simp only [e₁, e₀, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem mapShortComplex_naturality {A B : ShortComplex (ModuleCat.{u} R)}
    (f : A ⟶ B) {F G : ModuleCat.{u} R ⥤ ModuleCat.{u} R}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (α : F ⟶ G) :
    A.mapNatTrans α ≫ G.mapShortComplex.map f =
      F.mapShortComplex.map f ≫ B.mapNatTrans α := by
  apply ShortComplex.Hom.ext
  · exact (α.naturality f.τ₁).symm
  · exact (α.naturality f.τ₂).symm
  · exact (α.naturality f.τ₃).symm

/-- Tensor coefficients can be applied before or after the actual degree-one extension
identifications; no preservation of homology by tensoring is assumed. -/
def coefficientExtendHomologyOneIso (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (N : ModuleCat.{u} R) :
    ((coefficientCochainFunctor N).obj (K.extend ComplexShape.embeddingDownNat)).homology (-1) ≅
      ((coefficientComplexFamily (ComplexShape.down ℕ) K).obj N).homology 1 :=
  (ShortComplex.homologyFunctor (ModuleCat.{u} R)).mapIso
    (((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapShortComplex.mapIso (extendFirstScIso K))

/-- The actual extension comparison is a natural isomorphism of coefficient homology functors. -/
def coefficientExtendHomologyOneNatIso (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    coefficientComplexFamily (ComplexShape.up ℤ) (K.extend ComplexShape.embeddingDownNat) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (-1) ≅
      coefficientComplexFamily (ComplexShape.down ℕ) K ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 1 :=
  NatIso.ofComponents (fun N => coefficientExtendHomologyOneIso K N)
    (fun {N N'} g => by
      have h := mapShortComplex_naturality (extendFirstScIso K).hom
        ((curriedTensor (ModuleCat.{u} R)).flip.map g)
      simpa only [Functor.map_comp] using
        congrArg (ShortComplex.homologyFunctor (ModuleCat.{u} R)).map h)

/-- Native projective-resolution computation is natural in every coefficient module. -/
def projectiveTorOneNatIso {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    ((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor 1).obj M ≅
      coefficientComplexFamily (ComplexShape.down ℕ) Q.complex ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 1 :=
  NatIso.ofComponents
    (fun N => Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) 1)
    (fun {N N'} g => by
      change (NatTrans.leftDerived ((curriedTensor (ModuleCat.{u} R)).flip.map g) 1).app M ≫
          (Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N') 1).hom = _
      rw [ProjectiveResolution.leftDerived_app_eq
        ((curriedTensor (ModuleCat.{u} R)).flip.map g) Q 1]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

namespace KFlatReplacement

variable [HasDerivedCategory (ModuleCat.{u} R)] (P : KFlatReplacement R)

/-- The actual integer cochain complex associated
to a supplied nonnegative projective resolution. -/
abbrev projectiveCochain {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) : Complex R :=
  Q.complex.extend ComplexShape.embeddingDownNat

/-- The actual extended projective augmentation, followed by the native single-complex
identification. Its target is the original module in degree zero. -/
def projectiveAugmentation {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    projectiveCochain Q ⟶ (moduleComplex (R := R)).obj M :=
  HomologicalComplex.extendMap Q.π ComplexShape.embeddingDownNat ≫
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat M 0 0 (by simp)).hom

instance projectiveAugmentation_quasiIso {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    QuasiIso (projectiveAugmentation Q) := by
  dsimp only [projectiveAugmentation]
  infer_instance

/-- An actual projective resolution computes the tensor model, with K-flatness earned
from its projectivity and the actual replacement data. Coefficient modules are arbitrary. -/
def projectiveResolutionComputationIso {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) :
    (P.derivedTensorModules.obj M).obj N ≅
      DerivedCategory.Q.obj (projectiveCochain Q ⊗ (moduleComplex (R := R)).obj N) := by
  letI : IsKFlat (projectiveCochain Q) := P.isKFlat_extend_projective Q.complex
  exact P.computationIso (projectiveAugmentation Q) N

/-- The actual projective-resolution tensor comparison respects every coefficient map. -/
theorem projectiveResolutionComputationIso_coefficient_naturality
    {M N N' : ModuleCat.{u} R} (Q : ProjectiveResolution M) (g : N ⟶ N') :
    (P.derivedTensorModules.obj M).map g ≫ (P.projectiveResolutionComputationIso Q N').hom =
      (P.projectiveResolutionComputationIso Q N).hom ≫
        DerivedCategory.Q.map (projectiveCochain Q ◁ (moduleComplex (R := R)).map g) := by
  letI : IsKFlat (projectiveCochain Q) := P.isKFlat_extend_projective Q.complex
  exact P.computationIso_coefficient_naturality (projectiveAugmentation Q) g

/-- The actual projective-resolution comparison identifies the model's degree -1 homology
with ordinary first left-derived tensor, naturally in the whole coefficient functor. -/
def projectiveResolutionTorOneNatIso {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    (P.tensorHomology (-1)).obj M ≅
      ((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor 1).obj M := by
  letI : IsKFlat (projectiveCochain Q) := P.isKFlat_extend_projective Q.complex
  exact P.homologyComputationNatIso (projectiveAugmentation Q) (-1) ≪≫
    Functor.isoWhiskerRight (tensorSingleNatIso (projectiveCochain Q))
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) (-1)) ≪≫
    coefficientExtendHomologyOneNatIso Q.complex ≪≫ (projectiveTorOneNatIso Q).symm

end KFlatReplacement

end ModuleCat.DerivedTensor
