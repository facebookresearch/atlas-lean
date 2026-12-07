/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ModuleReplacement

/-!
# Module computation from actual bounded-projective replacements

A supplied K-projective quasi-isomorphism K → M[0] is compared with the actual native
projective resolution of M. Native derived lifting produces the comparison in the homotopy
category; its inverse and augmentation characterization are proved from the actual two
quasi-isomorphisms. The resulting homotopy equivalence is preserved by every actual additive
coefficient functor. Thus K computes the earned module tensor factory for all coefficient
modules, without a global unbounded K-flat replacement model.

In particular bounded-above degreewise-projective inputs satisfy the K-projectivity input
by the native theorem. This module computation does not assert the stronger uniform K-flat
statement about tensoring K with arbitrary unbounded coefficient complexes. That global
acyclic tensor theorem remains a separate existence prerequisite.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

open KFlatReplacement

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- Native derived lifting compares two actual K-projective models of the same target.
The augmentation equation is proved as part of the construction, not assumed as an outcome. -/
def projectiveAugmentationHomotopyComparison
    {K L A : Complex R} [K.IsKProjective] [L.IsKProjective]
    (q : K ⟶ A) [QuasiIso q] (r : L ⟶ A) [QuasiIso r] :
    { e : (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj K ≅
          (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj L //
        e.hom ≫ (HomotopyCategory.quotient _ _).map r =
          (HomotopyCategory.quotient _ _).map q } := by
  let H := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)
  let D := DerivedCategory.Qh (C := ModuleCat.{u} R)
  haveI : IsIso (D.map (H.map q)) := by
    apply Localization.inverts D (HomotopyCategory.quasiIso _ _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff q).mpr inferInstance
  haveI : IsIso (D.map (H.map r)) := by
    apply Localization.inverts D (HomotopyCategory.quasiIso _ _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff r).mpr inferInstance
  let eD := asIso (D.map (H.map q)) ≪≫ (asIso (D.map (H.map r))).symm
  obtain ⟨a, ha⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (H.obj L)).surjective eD.hom
  obtain ⟨b, hb⟩ := (CochainComplex.IsKProjective.Qh_map_bijective L (H.obj K)).surjective eD.inv
  let e : H.obj K ≅ H.obj L :=
    { hom := a
      inv := b
      hom_inv_id := by
        apply (CochainComplex.IsKProjective.Qh_map_bijective K (H.obj K)).injective
        rw [Functor.map_comp, ha, hb, eD.hom_inv_id, Functor.map_id]
      inv_hom_id := by
        apply (CochainComplex.IsKProjective.Qh_map_bijective L (H.obj L)).injective
        rw [Functor.map_comp, hb, ha, eD.inv_hom_id, Functor.map_id] }
  refine ⟨e, ?_⟩
  apply (CochainComplex.IsKProjective.Qh_map_bijective K (H.obj A)).injective
  change D.map (a ≫ H.map r) = D.map (H.map q)
  rw [Functor.map_comp, ha]
  simp only [eD, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The homotopy comparison is the unique homotopy map compatible with its actual
augmentation. Uniqueness follows from native derived lifting and the actual QI. -/
theorem projectiveAugmentationHomotopyComparison_unique
    {K L A : Complex R} [K.IsKProjective] [L.IsKProjective]
    (q : K ⟶ A) [QuasiIso q] (r : L ⟶ A) [QuasiIso r]
    (f : (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj L)
    (hf : f ≫ (HomotopyCategory.quotient _ _).map r =
      (HomotopyCategory.quotient _ _).map q) :
    f = (projectiveAugmentationHomotopyComparison q r).val.hom := by
  let H := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)
  let D := DerivedCategory.Qh (C := ModuleCat.{u} R)
  haveI : IsIso (D.map (H.map r)) := by
    apply Localization.inverts D (HomotopyCategory.quasiIso _ _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff r).mpr inferInstance
  apply (CochainComplex.IsKProjective.Qh_map_bijective K (H.obj L)).injective
  apply (cancel_mono (D.map (H.map r))).1
  rw [← Functor.map_comp, ← Functor.map_comp, hf,
    (projectiveAugmentationHomotopyComparison q r).property]

/-- Canonical comparison with the same actual augmentation is the identity. -/
theorem projectiveAugmentationHomotopyComparison_refl
    {K A : Complex R} [K.IsKProjective] (q : K ⟶ A) [QuasiIso q] :
    (projectiveAugmentationHomotopyComparison q q).val.hom = 𝟙 _ :=
  (projectiveAugmentationHomotopyComparison_unique q q (𝟙 _) (Category.id_comp _)).symm

/-- Canonical comparisons compose because the actual augmentation characterization
uniquely determines their maps. No coherence equation is an input. -/
theorem projectiveAugmentationHomotopyComparison_trans
    {K L T A : Complex R} [K.IsKProjective] [L.IsKProjective] [T.IsKProjective]
    (q : K ⟶ A) [QuasiIso q] (r : L ⟶ A) [QuasiIso r]
    (s : T ⟶ A) [QuasiIso s] :
    (projectiveAugmentationHomotopyComparison q r).val.hom ≫
        (projectiveAugmentationHomotopyComparison r s).val.hom =
      (projectiveAugmentationHomotopyComparison q s).val.hom := by
  apply projectiveAugmentationHomotopyComparison_unique q s
  rw [Category.assoc, (projectiveAugmentationHomotopyComparison r s).property,
    (projectiveAugmentationHomotopyComparison q r).property]

/-- Reversing the actual augmentation comparison gives its proved inverse. -/
theorem projectiveAugmentationHomotopyComparison_symm
    {K L A : Complex R} [K.IsKProjective] [L.IsKProjective]
    (q : K ⟶ A) [QuasiIso q] (r : L ⟶ A) [QuasiIso r] :
    (projectiveAugmentationHomotopyComparison q r).val.inv =
      (projectiveAugmentationHomotopyComparison r q).val.hom := by
  apply projectiveAugmentationHomotopyComparison_unique r q
  apply (cancel_epi (projectiveAugmentationHomotopyComparison q r).val.hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    (projectiveAugmentationHomotopyComparison q r).property]

/-- Canonical projective comparisons respect actual maps of the targets and actual
commuting augmentation squares. The maps are natural in the homotopy category. -/
theorem projectiveAugmentationHomotopyComparison_naturality
    {K K' L L' A A' : Complex R}
    [K.IsKProjective] [K'.IsKProjective] [L.IsKProjective] [L'.IsKProjective]
    (q : K ⟶ A) [QuasiIso q] (r : L ⟶ A) [QuasiIso r]
    (q' : K' ⟶ A') [QuasiIso q'] (r' : L' ⟶ A') [QuasiIso r']
    (a : K ⟶ K') (b : L ⟶ L') (f : A ⟶ A')
    (hq : q ≫ f = a ≫ q') (hr : r ≫ f = b ≫ r') :
    (projectiveAugmentationHomotopyComparison q r).val.hom ≫
        (HomotopyCategory.quotient _ _).map b =
      (HomotopyCategory.quotient _ _).map a ≫
        (projectiveAugmentationHomotopyComparison q' r').val.hom := by
  let H := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)
  let D := DerivedCategory.Qh (C := ModuleCat.{u} R)
  haveI : IsIso (D.map (H.map r')) := by
    apply Localization.inverts D (HomotopyCategory.quasiIso _ _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff r').mpr inferInstance
  have hl : ((projectiveAugmentationHomotopyComparison q r).val.hom ≫ H.map b) ≫
      H.map r' = H.map q ≫ H.map f := by
    rw [Category.assoc, ← Functor.map_comp, ← hr, Functor.map_comp,
      ← Category.assoc, (projectiveAugmentationHomotopyComparison q r).property]
  have ht : (H.map a ≫ (projectiveAugmentationHomotopyComparison q' r').val.hom) ≫
      H.map r' = H.map q ≫ H.map f := by
    rw [Category.assoc, (projectiveAugmentationHomotopyComparison q' r').property,
      ← Functor.map_comp, ← hq, Functor.map_comp]
  apply (CochainComplex.IsKProjective.Qh_map_bijective K (H.obj L')).injective
  apply (cancel_mono (D.map (H.map r'))).1
  rw [← Functor.map_comp, ← Functor.map_comp, hl, ht]

/-- The comparison has a native actual homotopy-equivalence representative. -/
def projectiveAugmentationHomotopyEquiv
    {K L A : Complex R} [K.IsKProjective] [L.IsKProjective]
    (q : K ⟶ A) [QuasiIso q] (r : L ⟶ A) [QuasiIso r] : HomotopyEquiv K L :=
  HomotopyCategory.homotopyEquivOfIso (projectiveAugmentationHomotopyComparison q r).val

/-- The representative intertwines the actual augmentations up to an actual homotopy. -/
def projectiveAugmentationComparisonHomotopy
    {K L A : Complex R} [K.IsKProjective] [L.IsKProjective]
    (q : K ⟶ A) [QuasiIso q] (r : L ⟶ A) [QuasiIso r] :
    Homotopy ((projectiveAugmentationHomotopyEquiv q r).hom ≫ r) q :=
  HomotopyCategory.homotopyOfEq _ _ (by
    rw [Functor.map_comp]
    change (HomotopyCategory.quotient _ _).map
      (projectiveAugmentationHomotopyComparison q r).val.hom.out ≫ _ = _
    rw [HomotopyCategory.quotient_map_out]
    exact (projectiveAugmentationHomotopyComparison q r).property)

/-- The actual representative of canonical comparison has the proved homotopy class. -/
theorem projectiveAugmentationHomotopyEquiv_hom_map
    {K L A : Complex R} [K.IsKProjective] [L.IsKProjective]
    (q : K ⟶ A) [QuasiIso q] (r : L ⟶ A) [QuasiIso r] :
    (HomotopyCategory.quotient _ _).map (projectiveAugmentationHomotopyEquiv q r).hom =
      (projectiveAugmentationHomotopyComparison q r).val.hom :=
  HomotopyCategory.quotient_map_out _

/-- The canonical comparison naturality square has an actual homotopy representative. -/
def projectiveAugmentationComparisonNaturalityHomotopy
    {K K' L L' A A' : Complex R}
    [K.IsKProjective] [K'.IsKProjective] [L.IsKProjective] [L'.IsKProjective]
    (q : K ⟶ A) [QuasiIso q] (r : L ⟶ A) [QuasiIso r]
    (q' : K' ⟶ A') [QuasiIso q'] (r' : L' ⟶ A') [QuasiIso r']
    (a : K ⟶ K') (b : L ⟶ L') (f : A ⟶ A')
    (hq : q ≫ f = a ≫ q') (hr : r ≫ f = b ≫ r') :
    Homotopy ((projectiveAugmentationHomotopyEquiv q r).hom ≫ b)
      (a ≫ (projectiveAugmentationHomotopyEquiv q' r').hom) :=
  HomotopyCategory.homotopyOfEq _ _ (by
    rw [Functor.map_comp, Functor.map_comp,
      projectiveAugmentationHomotopyEquiv_hom_map,
      projectiveAugmentationHomotopyEquiv_hom_map]
    exact projectiveAugmentationHomotopyComparison_naturality q r q' r' a b f hq hr)

/-- Actual coefficient functors preserve a supplied actual homotopy equivalence, giving
an isomorphism after localization natural in all coefficient modules. -/
def coefficientHomotopyEquivNatIso {K L : Complex R} (e : HomotopyEquiv K L) :
    coefficientComplexFamily (ComplexShape.up ℤ) K ⋙ DerivedCategory.Q ≅
      coefficientComplexFamily (ComplexShape.up ℤ) L ⋙ DerivedCategory.Q :=
  NatIso.ofComponents
    (fun N => by
      let F := (curriedTensor (ModuleCat.{u} R)).flip.obj N
      letI : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map e.hom) :=
        (F.mapHomotopyEquiv e).quasiIso_hom
      exact asIso (DerivedCategory.Q.map
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map e.hom)))
    (fun {N N'} g => by
      have h := (NatTrans.mapHomologicalComplex
        ((curriedTensor (ModuleCat.{u} R)).flip.map g) (ComplexShape.up ℤ)).naturality e.hom
      have hQ := congrArg DerivedCategory.Q.map h.symm
      simpa only [Functor.map_comp] using hQ)

/-- Localized coefficient comparisons respect an actual homotopy square of maps.
The square is sent to equality by native additive functoriality and localization. -/
theorem coefficientHomotopyEquivNatIso_object_naturality
    {K K' L L' : Complex R} (e : HomotopyEquiv K L) (e' : HomotopyEquiv K' L')
    (a : K ⟶ K') (b : L ⟶ L') (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom))
    (N : ModuleCat.{u} R) :
    DerivedCategory.Q.map ((coefficientComplexMap a).app N) ≫
        (coefficientHomotopyEquivNatIso e').hom.app N =
      (coefficientHomotopyEquivNatIso e).hom.app N ≫
        DerivedCategory.Q.map ((coefficientComplexMap b).app N) := by
  let F := (curriedTensor (ModuleCat.{u} R)).flip.obj N
  have hQ := DerivedCategory.Q_map_eq_of_homotopy (F.mapHomotopy h.symm)
  simpa only [Functor.map_comp] using hQ

/-- Every actual K-projective presentation of a module computes the native module factory.
The comparison uses its earned homotopy equivalence to the actual native projective
resolution, independently of any global unbounded replacement model. -/
def moduleProjectiveFactoryComputation {M : ModuleCat.{u} R} {K : Complex R}
    [K.IsKProjective] (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] :
    (moduleDerivedTensorFactory R).obj M ≅
      coefficientComplexFamily (ComplexShape.up ℤ) K ⋙ DerivedCategory.Q := by
  let Q := projectiveResolution M
  let e := projectiveAugmentationHomotopyEquiv q Q.π'
  exact moduleTensorProjectiveComputationIso R Q ≪≫
    (Functor.isoWhiskerRight (coefficientMapExtensionNatIso Q.complex) DerivedCategory.Q).symm ≪≫
      (coefficientHomotopyEquivNatIso e).symm

/-- The actual K-projective module computation respects every compatible object map.
Its proof uses native projective lifting and the actual canonical comparison homotopy square. -/
theorem moduleProjectiveFactoryComputation_object_naturality
    {M M' : ModuleCat.{u} R} {K K' : Complex R} [K.IsKProjective] [K'.IsKProjective]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (q' : K' ⟶ (moduleComplex (R := R)).obj M') [QuasiIso q']
    (f : M ⟶ M') (c : K ⟶ K')
    (comm : q ≫ (moduleComplex (R := R)).map f = c ≫ q') (N : ModuleCat.{u} R) :
    ((moduleDerivedTensorFactory R).map f).app N ≫
        (moduleProjectiveFactoryComputation q').hom.app N =
      (moduleProjectiveFactoryComputation q).hom.app N ≫
        DerivedCategory.Q.map ((coefficientComplexMap c).app N) := by
  let Q := projectiveResolution M
  let Q' := projectiveResolution M'
  let φ := ProjectiveResolution.lift f Q Q'
  let b := HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat
  let F := (curriedTensor (ModuleCat.{u} R)).flip.obj N
  let e := projectiveAugmentationHomotopyEquiv q Q.π'
  let e' := projectiveAugmentationHomotopyEquiv q' Q'.π'
  let A := coefficientHomotopyEquivNatIso e
  let A' := coefficientHomotopyEquivNatIso e'
  have hb : Q.π' ≫ (moduleComplex (R := R)).map f = b ≫ Q'.π' :=
    (projectiveAugmentation_naturality f Q Q' φ
      (ProjectiveResolution.lift_commutes_zero f Q Q')).symm
  have hs := projectiveAugmentationComparisonNaturalityHomotopy q Q.π' q' Q'.π'
    c b ((moduleComplex (R := R)).map f) comm hb
  have hA := coefficientHomotopyEquivNatIso_object_naturality e e' c b hs N
  have hAinv : DerivedCategory.Q.map ((coefficientComplexMap b).app N) ≫ A'.inv.app N =
      A.inv.app N ≫ DerivedCategory.Q.map ((coefficientComplexMap c).app N) := by
    apply (cancel_epi (A.hom.app N)).1
    rw [← Category.assoc, ← hA]
    simp only [Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc,
      Category.comp_id]
  have hB := congrArg DerivedCategory.Q.map ((mapExtensionNatIso F).inv.naturality φ)
  simp only [Functor.map_comp] at hB
  have hC := moduleTensorProjectiveComputationIso_object_naturality f Q Q' φ
    (ProjectiveResolution.lift_commutes_zero f Q Q') N
  change ((moduleDerivedTensorFactory R).map f).app N ≫
      ((moduleTensorProjectiveComputationIso R Q').hom.app N ≫
        DerivedCategory.Q.map (mapExtensionIso F Q'.complex).inv ≫ A'.inv.app N) =
    ((moduleTensorProjectiveComputationIso R Q).hom.app N ≫
      DerivedCategory.Q.map (mapExtensionIso F Q.complex).inv ≫ A.inv.app N) ≫ _
  rw [← Category.assoc, hC, Category.assoc,
    ← Category.assoc (DerivedCategory.Q.map
      (HomologicalComplex.extendMap ((coefficientComplexMap φ).app N)
        ComplexShape.embeddingDownNat)), hB, Category.assoc, hAinv]
  simp only [Category.assoc]

/-- Every bounded-above degreewise-projective actual module replacement computes the
module factory. Its K-projectivity is proved by the native bounded-projective theorem. -/
def boundedProjectiveFactoryComputation {M : ModuleCat.{u} R}
    (K : Complex R) (d : ℤ) [K.IsStrictlyLE d] [∀ i, Projective (K.X i)]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] :
    (moduleDerivedTensorFactory R).obj M ≅
      coefficientComplexFamily (ComplexShape.up ℤ) K ⋙ DerivedCategory.Q := by
  letI : K.IsKProjective := CochainComplex.isKProjective_of_projective K d
  exact moduleProjectiveFactoryComputation q

/-- The same actual bounded-projective module replacement computes tensor with every
coefficient module in degree zero, with no flatness condition on the coefficients. -/
def boundedProjectiveTensorComputation {M : ModuleCat.{u} R}
    (K : Complex R) (d : ℤ) [K.IsStrictlyLE d] [∀ i, Projective (K.X i)]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] :
    (moduleDerivedTensorFactory R).obj M ≅
      KFlatReplacement.computedCoefficientFunctor K :=
  boundedProjectiveFactoryComputation K d q ≪≫
    (Functor.isoWhiskerRight (tensorSingleNatIso K) DerivedCategory.Q).symm

/-- Actual coefficient maps commute with bounded-projective tensor computation. -/
theorem boundedProjectiveTensorComputation_coefficient_naturality
    {M N N' : ModuleCat.{u} R} (K : Complex R) (d : ℤ)
    [K.IsStrictlyLE d] [∀ i, Projective (K.X i)]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] (g : N ⟶ N') :
    ((moduleDerivedTensorFactory R).obj M).map g ≫
        (boundedProjectiveTensorComputation K d q).hom.app N' =
      (boundedProjectiveTensorComputation K d q).hom.app N ≫
        DerivedCategory.Q.map (K ◁ (moduleComplex (R := R)).map g) :=
  (boundedProjectiveTensorComputation K d q).hom.naturality g

end ModuleCat.DerivedTensor
