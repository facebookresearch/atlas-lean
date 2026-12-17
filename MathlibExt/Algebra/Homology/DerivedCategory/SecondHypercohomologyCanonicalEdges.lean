/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.SecondHypercohomologyConvergence
public import
  MathlibExt.Algebra.Homology.DerivedCategory.SecondHypercohomologySingletonNormalization

meta import Lean.Elab.Tactic.Omega

/-!
# Canonical endpoint edges of the second hypercohomology spectral sequence

The vertical edge is the actual filtration quotient in total degree `q`,
followed by the inclusion of the stable spectral term into page two. Its
incoming negative-index boundary terms vanish by left t-exactness.
For connective inputs, the horizontal edge is the map of the actual first
interval into the full endpoint. Singleton normalization compares these
endpoint constructions with the original truncation maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC wC uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

private theorem postnikovUpperStep_isIso (K : DerivedCategory.Plus C) (q : ℤ) :
    IsIso ((secondHypercohomologySpectralObject F K).stableIntervalStepToAbutment
      q ((q + 1 : ℤ) : EInt)) := by
  let Y := secondHypercohomologySpectralObject F K
  let f : (⊥ : EInt) ⟶ ((q + 1 : ℤ) : EInt) := homOfLE bot_le
  let g : ((q + 1 : ℤ) : EInt) ⟶ (⊤ : EInt) := homOfLE le_top
  let fg : (⊥ : EInt) ⟶ (⊤ : EInt) := homOfLE bot_le
  let u := (Y.H q).map (twoδ₂Toδ₁ f g fg (by subsingleton))
  have hz := secondHypercohomologyRightEndpoint_isZero F K (q + 1) q (by omega)
  have hz' := secondHypercohomologyRightEndpoint_isZero F K (q + 1) (q - 1) (by omega)
  haveI : Epi u := (Y.exact₂ f g fg (by subsingleton) q).epi_f (hz.eq_of_tgt _ _)
  haveI : Mono u := (Y.exact₁ f g fg (by subsingleton) (q - 1) q (by omega)).mono_g
    (hz'.eq_of_src _ _)
  have hu : u = Y.stableIntervalStepToAbutment q ((q + 1 : ℤ) : EInt) := by
    apply (Y.H q).congr_map
    subsingleton
  rw [← hu]
  exact isIso_of_mono_of_epi u

private theorem postnikovStablePi_isIso (K : DerivedCategory.Plus C) (q : ℤ) :
    IsIso ((secondHypercohomologySpectralObject F K).πE
      (Abelian.SpectralObject.stableIntervalLeft (q : EInt))
      (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
      (Abelian.SpectralObject.stableIntervalRight ((q + 1 : ℤ) : EInt))
      (q - 1) q (q + 1) (by omega) rfl) := by
  let Y := secondHypercohomologySpectralObject F K
  let f := Abelian.SpectralObject.stableIntervalLeft (q : EInt)
  let g := homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
  let h := Abelian.SpectralObject.stableIntervalRight ((q + 1 : ℤ) : EInt)
  have hz := secondHypercohomologyRightEndpoint_isZero F K (q + 1) (q - 1) (by omega)
  haveI : Mono (Y.πE f g h (q - 1) q (q + 1) (by omega) rfl) :=
    (Y.cokernelSequenceCyclesE_exact f g h (q - 1) q (q + 1) (by omega) rfl).mono_g
      (hz.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- The canonical projection from the actual endpoint cohomology to its
adjacent filtration grade. -/
def secondHypercohomologyCanonicalFiltrationProjection (K : DerivedCategory.Plus C) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D q).obj (F.rightDerivedFunctorPlus.obj K) ⟶
      secondHypercohomologyGraded F K q q := by
  let Y := secondHypercohomologySpectralObject F K
  let h : (q : EInt) ≤ ((q + 1 : ℤ) : EInt) := by simp
  haveI := postnikovUpperStep_isIso F K q
  exact inv (Y.stableIntervalStepToAbutment q ((q + 1 : ℤ) : EInt)) ≫
    Y.stableIntervalStepToStable q h ≫ (Y.stableIntervalKernelGradedIso q h).hom

/-- Its projection equation uses the original upper-step map and the actual
kernel-filtration quotient. -/
@[reassoc]
theorem secondHypercohomologyCanonicalFiltrationProjection_comp
    (K : DerivedCategory.Plus C) (q : ℤ) :
    (secondHypercohomologySpectralObject F K).stableIntervalStepToAbutment
        q ((q + 1 : ℤ) : EInt) ≫ secondHypercohomologyCanonicalFiltrationProjection F K q =
      (secondHypercohomologySpectralObject F K).stableIntervalStepToStable q
        (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp) ≫
      ((secondHypercohomologySpectralObject F K).stableIntervalKernelGradedIso q
        (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)).hom := by
  haveI := postnikovUpperStep_isIso F K q
  simp only [secondHypercohomologyCanonicalFiltrationProjection, Category.assoc,
    IsIso.hom_inv_id_assoc]

/-- The endpoint projection is the cokernel projection of the actual adjacent
filtration inclusion. This equation identifies the quotient before any page reader. -/
@[reassoc]
theorem secondHypercohomologyCanonicalFiltrationProjection_arrow
    (K : DerivedCategory.Plus C) (q : ℤ) :
    (secondHypercohomologyFiltration F K q ((q + 1 : ℤ) : EInt)).arrow ≫
        secondHypercohomologyCanonicalFiltrationProjection F K q =
      cokernel.π (Subobject.ofLE
        (secondHypercohomologyFiltration F K q (q : EInt))
        (secondHypercohomologyFiltration F K q ((q + 1 : ℤ) : EInt))
        (secondHypercohomologyFiltration_monotone F K q
          (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))) := by
  let Y := secondHypercohomologySpectralObject F K
  let h : (q : EInt) ≤ ((q + 1 : ℤ) : EInt) := by simp
  let e := Y.stableIntervalImageKernelIso q ((q + 1 : ℤ) : EInt)
  let v := Y.stableIntervalStepToImage q ((q + 1 : ℤ) : EInt)
  have hArrow : (v ≫ e.hom) ≫
      (Y.stableIntervalKernelFiltration q ((q + 1 : ℤ) : EInt)).arrow =
        Y.stableIntervalStepToAbutment q ((q + 1 : ℤ) : EInt) := by
    rw [Category.assoc, Y.stableIntervalImageKernelIso_hom_arrow]
    exact Limits.image.fac _
  have hImage : Y.stableIntervalImageToStable q h ≫
      (Y.stableIntervalKernelGradedIso q h).hom = e.hom ≫
        cokernel.π (Subobject.ofLE _ _ (Y.stableIntervalKernelFiltration_monotone q h)) := by
    simp only [Abelian.SpectralObject.stableIntervalKernelGradedIso, Iso.trans_hom]
    rw [← Category.assoc, Y.stableIntervalImageToStable_comp_iso_hom,
      Y.stableIntervalImageKernelGradedIso_π]
  apply (cancel_epi (v ≫ e.hom)).mp
  rw [← Category.assoc, hArrow, secondHypercohomologyCanonicalFiltrationProjection_comp,
    ← Y.stableIntervalStepToImage_comp_imageToStable]
  simpa only [Category.assoc] using congrArg (fun m => v ≫ m) hImage

/-- The actual endpoint-to-grade map is epimorphic. -/
instance secondHypercohomologyCanonicalFiltrationProjection_epi
    (K : DerivedCategory.Plus C) (q : ℤ) :
    Epi (secondHypercohomologyCanonicalFiltrationProjection F K q) := by
  haveI := postnikovUpperStep_isIso F K q
  dsimp only [secondHypercohomologyCanonicalFiltrationProjection]
  infer_instance

/-- The stable term includes into the initial page through native cycles.
The boundary quotient is invertible because its incoming term is zero. -/
def secondHypercohomologyStableToPageTwo (K : DerivedCategory.Plus C) (q : ℤ) :
    (secondHypercohomologySpectralObject F K).stableIntervalObj q
        (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp) ⟶
      ((secondHypercohomologySpectralSequence F K).page 2).X (0, q) := by
  let Y := secondHypercohomologySpectralObject F K
  let f := Abelian.SpectralObject.stableIntervalLeft (q : EInt)
  let g := homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
  let h := Abelian.SpectralObject.stableIntervalRight ((q + 1 : ℤ) : EInt)
  haveI := postnikovStablePi_isIso F K q
  exact inv (Y.πE f g h (q - 1) q (q + 1) (by omega) rfl) ≫ Y.iCycles f g q ≫
    (Y.spectralSequenceFirstPageXIso Abelian.SpectralObject.coreE₂Cohomological
      (0, q) (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl q (by dsimp; omega)).inv

/-- The native stable-to-page-two map is a monomorphism. -/
instance secondHypercohomologyStableToPageTwo_mono (K : DerivedCategory.Plus C) (q : ℤ) :
    Mono (secondHypercohomologyStableToPageTwo F K q) := by
  haveI := postnikovStablePi_isIso F K q
  dsimp only [secondHypercohomologyStableToPageTwo]
  infer_instance

/-- The native stable inclusion retains the actual cycle inclusion in the
initial-page middle interval. -/
@[reassoc]
theorem secondHypercohomologyStableToPageTwo_comp (K : DerivedCategory.Plus C) (q : ℤ) :
    (secondHypercohomologySpectralObject F K).πE
        (Abelian.SpectralObject.stableIntervalLeft (q : EInt))
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
        (Abelian.SpectralObject.stableIntervalRight ((q + 1 : ℤ) : EInt))
        (q - 1) q (q + 1) (by omega) rfl ≫
      secondHypercohomologyStableToPageTwo F K q ≫
      ((secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
        Abelian.SpectralObject.coreE₂Cohomological (0, q)
        (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl q (by dsimp; omega)).hom =
      (secondHypercohomologySpectralObject F K).iCycles
        (Abelian.SpectralObject.stableIntervalLeft (q : EInt))
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)) q := by
  haveI := postnikovStablePi_isIso F K q
  simp only [secondHypercohomologyStableToPageTwo, Category.assoc,
    IsIso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The vertical endpoint edge uses the actual filtration quotient and the
native stable-term inclusion, rather than a transported truncation map. -/
def secondHypercohomologyCanonicalVerticalEdge (K : DerivedCategory.Plus C) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D q).obj (F.rightDerivedFunctorPlus.obj K) ⟶
      ((secondHypercohomologySpectralSequence F K).page 2).X (0, q) :=
  secondHypercohomologyCanonicalFiltrationProjection F K q ≫
    ((secondHypercohomologySpectralObject F K).stableIntervalKernelGradedIso q
      (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)).inv ≫
    secondHypercohomologyStableToPageTwo F K q

/-- The endpoint projection equation of the canonical vertical edge. -/
@[reassoc]
theorem secondHypercohomologyCanonicalVerticalEdge_projection
    (K : DerivedCategory.Plus C) (q : ℤ) :
    (secondHypercohomologySpectralObject F K).stableIntervalStepToAbutment
        q ((q + 1 : ℤ) : EInt) ≫ secondHypercohomologyCanonicalVerticalEdge F K q ≫
      ((secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
        Abelian.SpectralObject.coreE₂Cohomological (0, q)
        (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl q (by dsimp; omega)).hom =
      ((secondHypercohomologySpectralObject F K).H q).map
        (twoδ₁Toδ₀ (Abelian.SpectralObject.stableIntervalLeft (q : EInt))
          (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
          (Abelian.SpectralObject.stableIntervalLeft ((q + 1 : ℤ) : EInt))
          (by subsingleton)) := by
  simp only [secondHypercohomologyCanonicalVerticalEdge, Category.assoc]
  rw [← Category.assoc, secondHypercohomologyCanonicalFiltrationProjection_comp,
    Category.assoc, Iso.hom_inv_id_assoc]
  change ((secondHypercohomologySpectralObject F K).toCycles _ _ _ _ q ≫
      (secondHypercohomologySpectralObject F K).πE _ _ _
        (q - 1) q (q + 1) (by omega) rfl) ≫ _ ≫ _ = _
  rw [Category.assoc, secondHypercohomologyStableToPageTwo_comp,
    Abelian.SpectralObject.toCycles_i]

private theorem postnikovFirstInterval_isIso (K : DerivedCategory.Plus C) [K.IsGE 0]
    (n : ℤ) :
    IsIso (((secondHypercohomologySpectralObject F K).H n).map
      (twoδ₁Toδ₀ (Abelian.SpectralObject.stableIntervalLeft (0 : EInt))
        (homOfLE (show (0 : EInt) ≤ (1 : EInt) by simp))
        (Abelian.SpectralObject.stableIntervalLeft (1 : EInt)) (by subsingleton))) := by
  let Y := secondHypercohomologySpectralObject F K
  let f := Abelian.SpectralObject.stableIntervalLeft (0 : EInt)
  let g := homOfLE (show (0 : EInt) ≤ (1 : EInt) by simp)
  let fg := Abelian.SpectralObject.stableIntervalLeft (1 : EInt)
  have h0 := secondHypercohomologyLeftEndpoint_isZero F K 0 0 n le_rfl
  have h1 := secondHypercohomologyLeftEndpoint_isZero F K 0 0 (n + 1) le_rfl
  haveI : Mono ((Y.H n).map (twoδ₁Toδ₀ f g fg (by subsingleton))) :=
    (Y.exact₂ f g fg (by subsingleton) n).mono_g (h0.eq_of_src _ _)
  haveI : Epi ((Y.H n).map (twoδ₁Toδ₀ f g fg (by subsingleton))) :=
    (Y.exact₃ f g fg (by subsingleton) n (n + 1) rfl).epi_f (h1.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The connective horizontal endpoint edge is the original first interval's
map into the full endpoint, after the earned lower-interval comparison. -/
def secondHypercohomologyCanonicalHorizontalEdge
    (K : DerivedCategory.Plus C) [K.IsGE 0] (p : ℕ) :
    ((secondHypercohomologySpectralSequence F K).page 2).X ((p : ℤ), 0) ⟶
      (DerivedCategory.Plus.homologyFunctor D (p : ℤ)).obj (F.rightDerivedFunctorPlus.obj K) := by
  let Y := secondHypercohomologySpectralObject F K
  haveI := postnikovFirstInterval_isIso F K (p : ℤ)
  exact (Y.spectralSequenceFirstPageXIso Abelian.SpectralObject.coreE₂Cohomological
      ((p : ℤ), 0) (0 : EInt) (1 : EInt) rfl rfl (p : ℤ) (by dsimp; omega)).hom ≫
    inv ((Y.H (p : ℤ)).map
      (twoδ₁Toδ₀ (Abelian.SpectralObject.stableIntervalLeft (0 : EInt))
        (homOfLE (show (0 : EInt) ≤ (1 : EInt) by simp))
        (Abelian.SpectralObject.stableIntervalLeft (1 : EInt)) (by subsingleton))) ≫
    Y.stableIntervalStepToAbutment (p : ℤ) (1 : EInt)

/-- The horizontal endpoint edge recovers the actual first-interval-to-endpoint map. -/
@[reassoc]
theorem secondHypercohomologyCanonicalHorizontalEdge_projection
    (K : DerivedCategory.Plus C) [K.IsGE 0] (p : ℕ) :
    ((secondHypercohomologySpectralObject F K).H (p : ℤ)).map
        (twoδ₁Toδ₀ (Abelian.SpectralObject.stableIntervalLeft (0 : EInt))
          (homOfLE (show (0 : EInt) ≤ (1 : EInt) by simp))
          (Abelian.SpectralObject.stableIntervalLeft (1 : EInt)) (by subsingleton)) ≫
      ((secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
        Abelian.SpectralObject.coreE₂Cohomological ((p : ℤ), 0)
        (0 : EInt) (1 : EInt) rfl rfl (p : ℤ) (by dsimp; omega)).inv ≫
      secondHypercohomologyCanonicalHorizontalEdge F K p =
      (secondHypercohomologySpectralObject F K).stableIntervalStepToAbutment
        (p : ℤ) (1 : EInt) := by
  haveI := postnikovFirstInterval_isIso F K (p : ℤ)
  simp only [secondHypercohomologyCanonicalHorizontalEdge, Category.assoc,
    Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]

private theorem postnikovStepToEndpoint_eq (K : DerivedCategory.Plus C) (b n : ℤ) :
    (secondHypercohomologySpectralObject F K).stableIntervalStepToAbutment n (b : EInt) =
      ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0).shift n).map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι b).app K) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  change (H.shift n).map
      ((t.eTruncLT.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top)) ◫
        t.eTruncGE.map (𝟙 (⊥ : EInt))).app K) = _
  simp only [Functor.map_id, NatTrans.hcomp_app, NatTrans.id_app,
    Triangulated.TStructure.eTruncLT_map_eq_truncLTι,
    Triangulated.TStructure.eTruncGE_obj_bot, Functor.id_map, Category.comp_id]

private theorem postnikovMiddleProjection_eq (K : DerivedCategory.Plus C)
    (a b n : ℤ) (hab : a ≤ b) :
    ((secondHypercohomologySpectralObject F K).H n).map
        (twoδ₁Toδ₀ (Abelian.SpectralObject.stableIntervalLeft (a : EInt))
          (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))
          (Abelian.SpectralObject.stableIntervalLeft (b : EInt)) (by subsingleton)) =
      ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0).shift n).map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ a).app
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT b).obj K)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  change (H.shift n).map ((t.eTruncLT.map (𝟙 (b : EInt)) ◫
      t.eTruncGE.map (homOfLE (show (⊥ : EInt) ≤ (a : EInt) from bot_le))).app K) = _
  simp only [Functor.map_id, NatTrans.hcomp_app, NatTrans.id_app,
    Triangulated.TStructure.eTruncGE, Triangulated.TStructure.eTruncLT,
    Functor.id_map, Category.id_comp]

/-- The transported horizontal truncation map has the actual endpoint projection
equation, by the zero-row singleton normalization. -/
theorem secondHypercohomologyHorizontalTruncation_projection
    (K : DerivedCategory.Plus C) [K.IsGE 0] (p : ℕ) :
    ((secondHypercohomologySpectralObject F K).H (p : ℤ)).map
        (twoδ₁Toδ₀ (Abelian.SpectralObject.stableIntervalLeft (0 : EInt))
          (homOfLE (show (0 : EInt) ≤ (1 : EInt) by simp))
          (Abelian.SpectralObject.stableIntervalLeft (1 : EInt)) (by subsingleton)) ≫
      ((secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
        Abelian.SpectralObject.coreE₂Cohomological ((p : ℤ), 0)
        (0 : EInt) (1 : EInt) rfl rfl (p : ℤ) (by dsimp; omega)).inv ≫
      secondHypercohomologyHorizontalEdge F K p =
      (secondHypercohomologySpectralObject F K).stableIntervalStepToAbutment
        (p : ℤ) (1 : EInt) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  let e := (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor 0).app K
  let v := (t.truncGEπ 0).app ((t.truncLT 1).obj K)
  let u := (t.truncLTι 1).app K
  haveI : IsIso v := by dsimp [v]; infer_instance
  have hInclusion : DerivedCategory.Plus.singleH0Inclusion K = e.inv ≫ inv v ≫ u := by
    simp only [DerivedCategory.Plus.singleH0Inclusion,
      DerivedCategory.Plus.singleH0TruncLEIso, e, v, u, Iso.trans_hom, Iso.symm_hom]
  rw [secondHypercohomologyHorizontalEdge, secondHypercohomologyPageTwoIso_row_zero]
  simp only [rightDerivedFunctorPlusHorizontalEdge, Category.assoc]
  rw [Iso.inv_hom_id_assoc, Iso.hom_inv_id_app_assoc]
  rw [postnikovMiddleProjection_eq F K 0 1 (p : ℤ) (by omega),
    postnikovStepToEndpoint_eq F K 1 (p : ℤ)]
  change (H.shift (p : ℤ)).map v ≫ (H.shift (p : ℤ)).map e.hom ≫
      (H.shift (p : ℤ)).map (DerivedCategory.Plus.singleH0Inclusion K) =
    (H.shift (p : ℤ)).map u
  rw [hInclusion, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    IsIso.hom_inv_id, Functor.map_id, Category.id_comp]

/-- The canonical horizontal spectral edge agrees with the original truncation formula. -/
theorem secondHypercohomologyCanonicalHorizontalEdge_eq
    (K : DerivedCategory.Plus C) [K.IsGE 0] (p : ℕ) :
    secondHypercohomologyCanonicalHorizontalEdge F K p =
      secondHypercohomologyHorizontalEdge F K p := by
  haveI := postnikovFirstInterval_isIso F K (p : ℤ)
  let v := ((secondHypercohomologySpectralObject F K).H (p : ℤ)).map
    (twoδ₁Toδ₀ (Abelian.SpectralObject.stableIntervalLeft (0 : EInt))
      (homOfLE (show (0 : EInt) ≤ (1 : EInt) by simp))
      (Abelian.SpectralObject.stableIntervalLeft (1 : EInt)) (by subsingleton))
  let e := (secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
    Abelian.SpectralObject.coreE₂Cohomological ((p : ℤ), 0)
    (0 : EInt) (1 : EInt) rfl rfl (p : ℤ) (by dsimp; omega)
  apply (cancel_epi (v ≫ e.inv)).mp
  simpa only [Category.assoc] using
    (secondHypercohomologyCanonicalHorizontalEdge_projection F K p).trans
      (secondHypercohomologyHorizontalTruncation_projection F K p).symm

private theorem postnikovLowerProjection_eq (K : DerivedCategory.Plus C) (q : ℤ) :
    (secondHypercohomologySpectralObject F K).stableIntervalAbutmentRestriction q (q : EInt) =
      ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0).shift q).map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ q).app K) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  change (H.shift q).map ((t.eTruncLT.map (𝟙 (⊤ : EInt)) ◫
      t.eTruncGE.map (homOfLE (show (⊥ : EInt) ≤ (q : EInt) from bot_le))).app K) = _
  simp only [Functor.map_id, NatTrans.hcomp_app, NatTrans.id_app,
    Triangulated.TStructure.eTruncGE, Triangulated.TStructure.eTruncLT,
    Functor.id_map, Category.id_comp]

/-- The transported vertical truncation map satisfies the original endpoint
projection equation; no equality of edge maps is assumed. -/
theorem secondHypercohomologyVerticalTruncation_projection
    (K : DerivedCategory.Plus C) (q : ℤ) :
    (secondHypercohomologySpectralObject F K).stableIntervalStepToAbutment
        q ((q + 1 : ℤ) : EInt) ≫ secondHypercohomologyVerticalEdge F K q ≫
      ((secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
        Abelian.SpectralObject.coreE₂Cohomological (0, q)
        (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl q (by dsimp; omega)).hom =
      ((secondHypercohomologySpectralObject F K).H q).map
        (twoδ₁Toδ₀ (Abelian.SpectralObject.stableIntervalLeft (q : EInt))
          (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
          (Abelian.SpectralObject.stableIntervalLeft ((q + 1 : ℤ) : EInt))
          (by subsingleton)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  let A := (DerivedCategory.Plus.homologyFunctor C q).obj K
  let e := (secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
    Abelian.SpectralObject.coreE₂Cohomological (0, q)
    (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl q (by dsimp; omega)
  let w := (H.shift q).mapIso
    ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q).app K)
  let d := (F.rightDerivedFunctorPlusSingleHomologyIsoZero q ≪≫
    Functor.associator (DerivedCategory.Plus.singleFunctor C 0) F.rightDerivedFunctorPlus
      (DerivedCategory.Plus.homologyFunctor D 0) ≪≫
      F.rightDerivedFunctorPlusSingleZeroIso).app A
  let η := F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso q K
  let u := (t.truncLTι (q + 1)).app K
  let π := (t.truncGEπ q).app K
  let v := (t.truncGEπ q).app ((t.truncLT (q + 1)).obj K)
  let j := (t.truncGE q).map u
  have hReader : (secondHypercohomologyPageTwoIso F K 0 q).hom = e.hom ≫ w.hom ≫ d.hom := by
    simpa only [d, Iso.trans_hom, NatTrans.comp_app, Category.assoc] using
      secondHypercohomologyPageTwoIso_column_zero F K q
  have hη : η.hom = w.inv ≫ (H.shift q).map j := by
    rw [rightDerivedFunctorPlusSingleToTruncGEHomologyIso_hom,
      DerivedCategory.Plus.homologyToTruncGE_app]
    simp only [w, j, u, Functor.mapIso_inv, Functor.map_comp]
  have hj : (H.shift q).map j = w.hom ≫ η.hom := by
    rw [hη]
    simp only [Iso.hom_inv_id_assoc]
  have hSquare : (H.shift q).map u ≫ (H.shift q).map π =
      (H.shift q).map v ≫ (H.shift q).map j := by
    have h := (t.truncGEπ q).naturality u
    simpa only [Functor.id_map, Functor.map_comp] using congrArg (fun m => (H.shift q).map m) h
  have hTruncation : secondHypercohomologyVerticalEdge F K q ≫
      (secondHypercohomologyPageTwoIso F K 0 q).hom =
        (H.shift q).map π ≫ η.inv ≫ d.hom := by
    simp only [secondHypercohomologyVerticalEdge, rightDerivedFunctorPlusVerticalEdge,
      rightDerivedFunctorPlusVerticalEdgeToSingle, rightDerivedFunctorPlusSingleHomologyIsoSelf,
      rightDerivedFunctorPlusVerticalTruncation_app, d, π, η, Iso.trans_hom,
      NatTrans.comp_app, Category.assoc, Iso.inv_hom_id,
      Iso.hom_inv_id_app_assoc, Category.comp_id]
  apply (cancel_mono (w.hom ≫ d.hom)).mp
  simp only [Category.assoc]
  rw [← hReader, hTruncation,
    postnikovStepToEndpoint_eq F K (q + 1) q,
    postnikovMiddleProjection_eq F K q (q + 1) q (by omega)]
  change (H.shift q).map u ≫ (H.shift q).map π ≫ η.inv ≫ d.hom =
    (H.shift q).map v ≫ w.hom ≫ d.hom
  rw [← Category.assoc ((H.shift q).map u) ((H.shift q).map π), hSquare, Category.assoc, hj]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The canonical vertical spectral edge agrees with the original truncation formula. -/
theorem secondHypercohomologyCanonicalVerticalEdge_eq (K : DerivedCategory.Plus C) (q : ℤ) :
    secondHypercohomologyCanonicalVerticalEdge F K q = secondHypercohomologyVerticalEdge F K q := by
  haveI := postnikovUpperStep_isIso F K q
  let u := (secondHypercohomologySpectralObject F K).stableIntervalStepToAbutment
    q ((q + 1 : ℤ) : EInt)
  let e := (secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
    Abelian.SpectralObject.coreE₂Cohomological (0, q)
    (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl q (by dsimp; omega)
  apply (cancel_epi u).mp
  apply (cancel_mono e.hom).mp
  simpa only [Category.assoc] using
    (secondHypercohomologyCanonicalVerticalEdge_projection F K q).trans
      (secondHypercohomologyVerticalTruncation_projection F K q).symm

/-- Reading the canonical vertical edge by the ordinary degree-zero singleton
comparison recovers the original full vertical truncation map. -/
theorem secondHypercohomologyCanonicalVerticalEdge_readout
    (K : DerivedCategory.Plus C) (q : ℤ) :
    secondHypercohomologyCanonicalVerticalEdge F K q ≫
        (secondHypercohomologyPageTwoIso F K 0 q).hom ≫
        F.rightDerivedZeroIsoSelf.hom.app ((DerivedCategory.Plus.homologyFunctor C q).obj K) =
      F.rightDerivedFunctorPlusVerticalEdge q K := by
  rw [secondHypercohomologyCanonicalVerticalEdge_eq]
  simp only [secondHypercohomologyVerticalEdge, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The canonical horizontal edge retains the original ordinary singleton
reader followed by the full first-interval truncation map. -/
theorem secondHypercohomologyCanonicalHorizontalEdge_readout
    (K : DerivedCategory.Plus C) [K.IsGE 0] (p : ℕ) :
    secondHypercohomologyCanonicalHorizontalEdge F K p =
      (secondHypercohomologyPageTwoIso F K p 0).hom ≫
        F.rightDerivedFunctorPlusHorizontalEdge p K := by
  rw [secondHypercohomologyCanonicalHorizontalEdge_eq, secondHypercohomologyHorizontalEdge]

end CategoryTheory.Functor
