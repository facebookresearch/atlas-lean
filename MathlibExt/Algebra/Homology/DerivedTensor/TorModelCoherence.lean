/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedTensor.ProjectiveTorNaturality

/-!
# Model coherence of the all-degree Tor comparison

The canonical comparison of actual K-flat replacement models commutes with
projective computation of every Tor degree. The equality comes from the
actual augmentation roofs already used to compare the models. Consequently,
the full Tor comparison describes the canonical model change, rather than
introducing a second model-change choice.

Reflexivity, composition and reversal hold for the actual model homology
comparisons in every integer degree. At degree -n they are also compatible
with the resolution-independent comparison to ordinary Tor.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.KFlatReplacement

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
  (P T : KFlatReplacement R)

/-- The existing model homology comparison is the native homology image of
the actual derived-category model comparison. -/
@[simp]
theorem modelHomologyComparisonNatIso_hom_app (M N : ModuleCat.{u} R) (n : ℤ) :
    ((P.modelHomologyComparisonNatIso T n).hom.app M).app N =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
        (P.modelComparisonIso T M N).hom := rfl

/-- The native homology image of a reflexive actual model comparison is the identity. -/
theorem modelHomologyComparisonNatIso_refl (n : ℤ) :
    P.modelHomologyComparisonNatIso P n = Iso.refl (P.tensorHomology n) := by
  apply Iso.ext
  ext M N
  change (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
      (P.modelComparisonIso P M N).hom = 𝟙 _
  rw [modelComparisonIso_refl_hom, Functor.map_id]

/-- Two successive actual model homology comparisons equal the direct comparison. -/
theorem modelHomologyComparisonNatIso_trans (U : KFlatReplacement R) (n : ℤ) :
    P.modelHomologyComparisonNatIso T n ≪≫ T.modelHomologyComparisonNatIso U n =
      P.modelHomologyComparisonNatIso U n := by
  apply Iso.ext
  ext M N
  change (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
      (P.modelComparisonIso T M N).hom ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
      (T.modelComparisonIso U M N).hom = _
  rw [← Functor.map_comp, modelComparisonIso_trans_hom]
  rfl

/-- Reversal of an actual model homology comparison is its inverse. -/
theorem modelHomologyComparisonNatIso_symm (n : ℤ) :
    (P.modelHomologyComparisonNatIso T n).symm = T.modelHomologyComparisonNatIso P n := by
  apply Iso.ext
  ext M N
  apply (cancel_epi (((P.modelHomologyComparisonNatIso T n).hom.app M).app N)).mp
  have h := congrArg (fun α => (α.hom.app M).app N)
    (P.modelHomologyComparisonNatIso_trans T P n)
  rw [modelHomologyComparisonNatIso_refl] at h
  simpa only [Iso.trans_hom, NatTrans.comp_app, Iso.refl_hom, NatTrans.id_app,
    Iso.hom_inv_id_app] using h.symm

/-- The actual model comparison commutes with projective-resolution homology computation. -/
@[reassoc]
theorem modelHomologyComparison_comp_projectiveResolutionHomologyIso
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    ((P.modelHomologyComparisonNatIso T (-(n : ℤ))).hom.app M).app N ≫
        (T.projectiveResolutionHomologyIso Q N n).hom =
      (P.projectiveResolutionHomologyIso Q N n).hom := by
  letI : IsKFlat (projectiveCochain Q) := P.isKFlat_extend_projective Q.complex
  change (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-(n : ℤ))).map
      (P.modelComparisonIso T M N).hom ≫
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-(n : ℤ))).map
      (T.computationIso (projectiveAugmentation Q) N).hom ≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (-(n : ℤ))).hom.app
        (projectiveCochain Q ⊗ (moduleComplex (R := R)).obj N)) =
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-(n : ℤ))).map
      (P.computationIso (projectiveAugmentation Q) N).hom ≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (-(n : ℤ))).hom.app
        (projectiveCochain Q ⊗ (moduleComplex (R := R)).obj N)
  rw [← Category.assoc, ← Functor.map_comp,
    modelComparisonIso_comp_computationIso P T (projectiveAugmentation Q) N]

/-- Model change preserves the actual projective-resolution comparison to every Tor degree. -/
@[reassoc]
theorem modelHomologyComparison_comp_projectiveResolutionTorNatIso
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    ((P.modelHomologyComparisonNatIso T (-(n : ℤ))).hom.app M).app N ≫
        (T.projectiveResolutionTorNatIso Q n).hom.app N =
      (P.projectiveResolutionTorNatIso Q n).hom.app N := by
  rw [projectiveResolutionTorNatIso_hom_chainTensor,
    projectiveResolutionTorNatIso_hom_chainTensor]
  simp only [← Category.assoc]
  rw [modelHomologyComparison_comp_projectiveResolutionHomologyIso]

/-- The full resolution-independent Tor comparison commutes with the canonical actual model map. -/
theorem modelHomologyComparison_comp_torBifunctorNatIso (n : ℕ) :
    P.modelHomologyComparisonNatIso T (-(n : ℤ)) ≪≫ T.torBifunctorNatIso n =
      P.torBifunctorNatIso n := by
  apply Iso.ext
  ext M N
  exact P.modelHomologyComparison_comp_projectiveResolutionTorNatIso T
    (projectiveResolution M) N n

/-- The canonical model homology comparison is the route through ordinary Tor;
no second model comparison is chosen. -/
theorem modelHomologyComparison_eq_torBifunctorNatIso (n : ℕ) :
    P.modelHomologyComparisonNatIso T (-(n : ℤ)) =
      P.torBifunctorNatIso n ≪≫ (T.torBifunctorNatIso n).symm := by
  calc
    _ = (P.modelHomologyComparisonNatIso T (-(n : ℤ)) ≪≫ T.torBifunctorNatIso n) ≪≫
        (T.torBifunctorNatIso n).symm := by simp
    _ = _ := by rw [modelHomologyComparison_comp_torBifunctorNatIso]

/-- Changing both the projective resolution and the K-flat model gives the same Tor route. -/
theorem modelHomologyComparison_comp_tor_of_any_resolutions
    {M : ModuleCat.{u} R} (Q Q' : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    ((P.modelHomologyComparisonNatIso T (-(n : ℤ))).hom.app M).app N ≫
        (T.projectiveResolutionTorNatIso Q' n).hom.app N =
      (P.projectiveResolutionTorNatIso Q n).hom.app N := by
  rw [← T.projectiveResolutionTorNatIso_independent Q Q' n]
  exact P.modelHomologyComparison_comp_projectiveResolutionTorNatIso T Q N n

/-- The actual coefficient map on a model homology class can be computed through Tor. -/
theorem projectiveResolutionTorNatIso_map_apply {M N N' : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (g : N ⟶ N') (n : ℕ)
    (x : ((P.tensorHomology (-(n : ℤ))).obj M).obj N) :
    ((P.projectiveResolutionTorNatIso Q n).hom.app N').hom
        ((((P.tensorHomology (-(n : ℤ))).obj M).map g).hom x) =
      ((((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M).map g).hom
        (((P.projectiveResolutionTorNatIso Q n).hom.app N).hom x) :=
  ConcreteCategory.congr_hom
    (P.projectiveResolutionTorNatIso_coefficient_naturality Q g n) x

/-- A native Tor class transported into the actual model keeps its coefficient-map image. -/
theorem projectiveResolutionTorNatIso_inv_map_apply {M N N' : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (g : N ⟶ N') (n : ℕ)
    (x : (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M).obj N) :
    ((((P.tensorHomology (-(n : ℤ))).obj M).map g).hom
        (((P.projectiveResolutionTorNatIso Q n).inv.app N).hom x)) =
      ((P.projectiveResolutionTorNatIso Q n).inv.app N').hom
        (((((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M).map g).hom x) :=
  (ConcreteCategory.congr_hom
    (P.projectiveResolutionTorNatIso_inv_coefficient_naturality Q g n) x).symm

end ModuleCat.DerivedTensor.KFlatReplacement
