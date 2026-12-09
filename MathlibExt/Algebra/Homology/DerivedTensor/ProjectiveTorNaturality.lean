/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedTensor.ProjectiveTor
public import MathlibExt.Algebra.Homology.DerivedTensor.ChainTensorHomology

/-!
# Naturality and resolution independence of the all-degree Tor comparison

An actual map between projective resolutions, compatible with the module
map, commutes with the full model-to-Tor comparison. The proof retains the
extended augmentation, the actual tensor map, native extension homology,
and native projective-resolution computation.

Native projective lifting then proves naturality for every module map and
independence of the chosen resolution. The resulting comparison is a natural
isomorphism of complete bifunctors. No coefficient-flatness premise or
prescribed resulting comparison map is introduced.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.KFlatReplacement

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
  (P : KFlatReplacement R)

/-- An actual compatible projective-resolution map preserves the native
extended augmentation to the module in degree zero. -/
@[reassoc]
theorem projectiveAugmentation_naturality {M M' : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M') (f : M ⟶ M')
    (c : Q.complex ⟶ Q'.complex)
    (hc : c ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ (ModuleCat.{u} R)).map f) :
    projectiveAugmentation Q ≫ (moduleComplex (R := R)).map f =
      HomologicalComplex.extendMap c ComplexShape.embeddingDownNat ≫
        projectiveAugmentation Q' := by
  dsimp only [projectiveAugmentation]
  symm
  calc
    HomologicalComplex.extendMap c ComplexShape.embeddingDownNat ≫
        (HomologicalComplex.extendMap Q'.π ComplexShape.embeddingDownNat ≫
          (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat M' 0 0
            (by simp)).hom) =
      HomologicalComplex.extendMap (c ≫ Q'.π) ComplexShape.embeddingDownNat ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat M' 0 0
          (by simp)).hom := by
      rw [HomologicalComplex.extendMap_comp, Category.assoc]
    _ = HomologicalComplex.extendMap
        (Q.π ≫ (ChainComplex.single₀ (ModuleCat.{u} R)).map f)
          ComplexShape.embeddingDownNat ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat M' 0 0
          (by simp)).hom := by rw [hc]
    _ = HomologicalComplex.extendMap Q.π ComplexShape.embeddingDownNat ≫
        ((HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat M 0 0
          (by simp)).hom ≫ (moduleComplex (R := R)).map f) := by
      rw [HomologicalComplex.extendMap_comp, Category.assoc,
        HomologicalComplex.extendSingleIso_hom_naturality]
    _ = _ := by rw [Category.assoc]

/-- The all-degree comparison is the actual model computation followed by
the coefficient-chain comparison and the native Tor computation. -/
theorem projectiveResolutionTorNatIso_hom_chainTensor {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    (P.projectiveResolutionTorNatIso Q n).hom.app N =
      (P.projectiveResolutionHomologyIso Q N n).hom ≫
        (chainTensorHomologyIso Q.complex N n).hom ≫
        (Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n).inv := by
  rw [projectiveResolutionTorNatIso_hom_app, chainTensorHomologyIso_hom]
  simp only [Category.assoc]

/-- A supplied compatible resolution map gives naturality of the all-degree
model-to-Tor comparison in the resolved module argument. -/
@[reassoc]
theorem projectiveResolutionTorNatIso_object_naturality_of_lift
    {M M' : ModuleCat.{u} R} (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M')
    (f : M ⟶ M') (c : Q.complex ⟶ Q'.complex)
    (hc : c ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ (ModuleCat.{u} R)).map f)
    (N : ModuleCat.{u} R) (n : ℕ) :
    ((P.tensorHomology (-(n : ℤ))).map f).app N ≫
        (P.projectiveResolutionTorNatIso Q' n).hom.app N =
      (P.projectiveResolutionTorNatIso Q n).hom.app N ≫
        (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).map f).app N := by
  letI : IsKFlat (projectiveCochain Q) := P.isKFlat_extend_projective Q.complex
  letI : IsKFlat (projectiveCochain Q') := P.isKFlat_extend_projective Q'.complex
  have hc₀ : c.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ f := by
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using
      congrArg (fun t : Q.complex ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj M' => t.f 0) hc
  let a := P.projectiveResolutionHomologyIso Q N n
  let a' := P.projectiveResolutionHomologyIso Q' N n
  let b := chainTensorHomologyIso Q.complex N n
  let b' := chainTensorHomologyIso Q'.complex N n
  let t := Q.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n
  let t' := Q'.isoLeftDerivedObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n
  let μ := HomologicalComplex.homologyMap
    (HomologicalComplex.extendMap c ComplexShape.embeddingDownNat ▷
      (moduleComplex (R := R)).obj N) (-(n : ℤ))
  let ν := HomologicalComplex.homologyMap
    ((((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplex
      (ComplexShape.down ℕ)).map c) n
  have ha : ((P.tensorHomology (-(n : ℤ))).map f).app N ≫ a'.hom = a.hom ≫ μ :=
    P.homologyComputationIso_object_naturality
      (projectiveAugmentation Q) (projectiveAugmentation Q') f
      (HomologicalComplex.extendMap c ComplexShape.embeddingDownNat)
      (projectiveAugmentation_naturality Q Q' f c hc) N (-(n : ℤ))
  have hb : μ ≫ b'.hom = b.hom ≫ ν := chainTensorHomologyIso_complex_naturality c N n
  have ht : t.inv ≫
      (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).map f).app N =
      ν ≫ t'.inv :=
    ProjectiveResolution.isoLeftDerivedObj_inv_naturality f Q Q' c hc₀
      ((curriedTensor (ModuleCat.{u} R)).flip.obj N) n
  rw [projectiveResolutionTorNatIso_hom_chainTensor,
    projectiveResolutionTorNatIso_hom_chainTensor]
  change ((P.tensorHomology (-(n : ℤ))).map f).app N ≫
      (a'.hom ≫ b'.hom ≫ t'.inv) =
    (a.hom ≫ b.hom ≫ t.inv) ≫
      (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).map f).app N
  calc
    _ = (((P.tensorHomology (-(n : ℤ))).map f).app N ≫ a'.hom) ≫
        b'.hom ≫ t'.inv := by simp only [Category.assoc]
    _ = (a.hom ≫ μ) ≫ b'.hom ≫ t'.inv := by rw [ha]
    _ = a.hom ≫ (μ ≫ b'.hom) ≫ t'.inv := by simp only [Category.assoc]
    _ = a.hom ≫ (b.hom ≫ ν) ≫ t'.inv := by rw [hb]
    _ = a.hom ≫ b.hom ≫ (ν ≫ t'.inv) := by simp only [Category.assoc]
    _ = a.hom ≫ b.hom ≫ (t.inv ≫
        (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).map f).app N) := by rw [← ht]
    _ = _ := by simp only [Category.assoc]

/-- Native projective lifting proves naturality for every actual resolved-module map. -/
@[reassoc]
theorem projectiveResolutionTorNatIso_object_naturality
    {M M' : ModuleCat.{u} R} (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M')
    (f : M ⟶ M') (N : ModuleCat.{u} R) (n : ℕ) :
    ((P.tensorHomology (-(n : ℤ))).map f).app N ≫
        (P.projectiveResolutionTorNatIso Q' n).hom.app N =
      (P.projectiveResolutionTorNatIso Q n).hom.app N ≫
        (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).map f).app N :=
  P.projectiveResolutionTorNatIso_object_naturality_of_lift Q Q' f
    (ProjectiveResolution.lift f Q Q') (ProjectiveResolution.lift_commutes f Q Q') N n

/-- The full coefficient natural isomorphism is independent of the actual
projective resolution used to construct it. -/
theorem projectiveResolutionTorNatIso_independent {M : ModuleCat.{u} R}
    (Q Q' : ProjectiveResolution M) (n : ℕ) :
    P.projectiveResolutionTorNatIso Q n = P.projectiveResolutionTorNatIso Q' n := by
  apply Iso.ext
  ext N
  simpa only [Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id] using
    (P.projectiveResolutionTorNatIso_object_naturality Q Q' (𝟙 M) N n).symm

/-- In every degree, the complete model tensor-homology bifunctor is naturally
isomorphic to ordinary Tor. The native chosen resolutions only define the components. -/
def torBifunctorNatIso (n : ℕ) :
    P.tensorHomology (-(n : ℤ)) ≅
      (curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n :=
  NatIso.ofComponents
    (fun M => P.projectiveResolutionTorNatIso (projectiveResolution M) n)
    (fun {M M'} f => by
      ext N
      exact P.projectiveResolutionTorNatIso_object_naturality
        (projectiveResolution M) (projectiveResolution M') f N n)

/-- Every actual projective resolution gives the same component of the complete comparison. -/
theorem torBifunctorNatIso_app_eq {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (n : ℕ) :
    (P.torBifunctorNatIso n).app M = P.projectiveResolutionTorNatIso Q n :=
  P.projectiveResolutionTorNatIso_independent (projectiveResolution M) Q n

/-- Simultaneous changes of both modules commute with the full comparison,
including the actual interchange law in the native derived bifunctor. -/
@[reassoc]
theorem projectiveResolutionTorNatIso_mixed_naturality
    {M M' N N' : ModuleCat.{u} R} (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M')
    (f : M ⟶ M') (g : N ⟶ N') (n : ℕ) :
    (((P.tensorHomology (-(n : ℤ))).map f).app N ≫
        ((P.tensorHomology (-(n : ℤ))).obj M').map g) ≫
        (P.projectiveResolutionTorNatIso Q' n).hom.app N' =
      (P.projectiveResolutionTorNatIso Q n).hom.app N ≫
        (curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctorMap n f g := by
  change _ = (P.projectiveResolutionTorNatIso Q n).hom.app N ≫
    ((((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).map f).app N ≫
      (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M').map g)
  rw [Category.assoc, projectiveResolutionTorNatIso_coefficient_naturality,
    ← Category.assoc, projectiveResolutionTorNatIso_object_naturality, Category.assoc]

/-- Any two compatible lifts give the same actual integer tensor-homology map.
The independence is obtained from native projective-lift homotopy. -/
theorem projectiveTensorHomologyMap_independent_of_lift
    {M M' : ModuleCat.{u} R} (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M')
    (f : M ⟶ M') (c d : Q.complex ⟶ Q'.complex)
    (hc : c ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ (ModuleCat.{u} R)).map f)
    (hd : d ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ (ModuleCat.{u} R)).map f)
    (N : ModuleCat.{u} R) (n : ℕ) :
    HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap c ComplexShape.embeddingDownNat ▷
          (moduleComplex (R := R)).obj N) (-(n : ℤ)) =
      HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap d ComplexShape.embeddingDownNat ▷
          (moduleComplex (R := R)).obj N) (-(n : ℤ)) :=
  chainTensorHomologyMap_eq_of_homotopy (ProjectiveResolution.liftHomotopy f c d hc hd) N n

end ModuleCat.DerivedTensor.KFlatReplacement
