/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicCompletionEvaluations
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Realizing the fixed-gauge completion of line metrics

The boundary section is a frame on the open scheme, also after base change to a place.
Its norm is therefore positive, so its negative logarithm is locally bounded. On such a
neighborhood the Cauchy estimates compare section norms by factors arbitrarily close to one.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicCompletionOperations

open CategoryTheory Opposite _root_.AlgebraicGeometry Filter
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries GenericSectionMaps LineBundleTaskContracts
open PlacewiseMetrizedLineModels BoundaryMetricCompletionModels AdelicCompletionEvaluations
open scoped Topology TensorProduct

private theorem isIso_boundarySectionMap {K : Type} [Field K] {A : AdelicField K}
    {X : Over (Spec (.of K))} (B : Boundary A X) :
    IsIso (pullbackSection B.openMap.left B.sectionMap) := by
  let j := B.openMap.left
  let : IsOpenImmersion j := B.openImmersion
  have h : IsIso ((Scheme.Modules.restrictFunctor j).map B.sectionMap) := by
    refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦ ?_
    let f : (⟨_, (structureModule B.compactification.left).isSheaf⟩ :
        TopCat.Sheaf Ab B.compactification.left) ⟶ ⟨_, B.line.isSheaf⟩ := ⟨B.sectionMap.mapPresheaf⟩
    let (x : j ''ᵁ U) : IsIso ((TopCat.Presheaf.stalkFunctor Ab x.val).map f.hom) :=
      (B.complement x.val).mp ⟨x.property.choose, x.property.choose_spec.2⟩
    exact TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso f (j ''ᵁ U)
  have := (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback j) B.sectionMap).mp h
  unfold pullbackSection
  infer_instance

-- Transport a section morphism through the restriction and pullback identifications.
private def onOpen {Y : Scheme.{0}} {M : Y.Modules} (φ : structureModule Y ⟶ M) (U : Y.Opens) :
    structureModule U.toScheme ⟶ (Scheme.Modules.pullback U.ι).obj M :=
  (Scheme.Modules.restrictUnitIso U.ι).inv ≫ (Scheme.Modules.restrictFunctor U.ι).map φ ≫
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app M

private theorem onOpen_one {R : Type} [CommRing R] (Y : Over (Spec (.of R))) {M : Y.left.Modules}
    (φ : structureModule Y.left ⟶ M) (U : Y.left.Opens) :
    (openSectionsIso Y M U).hom ((onOpen φ U).app ⊤ (1 : Γ(U.toScheme, ⊤))) =
      φ.app U (1 : Γ(Y.left, U)) := by
  let e := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M
  let t := (Scheme.Modules.restrictUnitIso U.ι).inv ≫ (Scheme.Modules.restrictFunctor U.ι).map φ
  have h : e.inv.app ⊤ ((onOpen φ U).app ⊤ (1 : Γ(U.toScheme, ⊤))) =
      t.app ⊤ (1 : Γ(U.toScheme, ⊤)) := by
    change ((t ≫ e.hom) ≫ e.inv).app ⊤ _ = _
    simp
  unfold openSectionsIso
  change M.presheaf.map (eqToHom U.ι_image_top.symm).op
    ((M.restrictAppIso U.ι ⊤).hom (e.inv.app ⊤ ((onOpen φ U).app ⊤ _))) = _
  rw [h]
  change M.val.map (eqToHom U.ι_image_top.symm).op
    (φ.val.app _ ((U.ι.appIso ⊤).inv (1 : Γ(U.toScheme, ⊤)))) = _
  rw [map_one, ← PresheafOfModules.naturality_apply]
  exact congrArg (φ.app U) (Y.left.presheaf.map (eqToHom U.ι_image_top.symm).op).hom.map_one

private theorem isIso_onOpen {Y : Scheme.{0}} {M : Y.Modules} (φ : structureModule Y ⟶ M)
    [IsIso φ] (U : Y.Opens) : IsIso (onOpen φ U) := by
  unfold onOpen
  infer_instance

private theorem isIso_of_onTop {Y : Scheme.{0}} {M : Y.Modules} (φ : structureModule Y ⟶ M)
    (h : IsIso (onOpen φ ⊤)) : IsIso φ := by
  let j := (⊤ : Y.Opens).ι
  let E := Scheme.Modules.restrictFunctorIsoPullback j
  have hr : IsIso ((Scheme.Modules.restrictFunctor j).map φ) := by
    have eqn : (Scheme.Modules.restrictFunctor j).map φ =
        (Scheme.Modules.restrictUnitIso j).hom ≫ onOpen φ ⊤ ≫ E.inv.app M := by
      simp [onOpen, E, j]
    rw [eqn]
    infer_instance
  have := (NatIso.isIso_map_iff E φ).mp hr
  let G := Scheme.Modules.pullback Y.topIso.inv
  let T : Scheme.Modules.pullback j ⋙ G ≅ 𝟭 _ :=
    Scheme.Modules.pullbackComp _ _ ≪≫ Scheme.Modules.pullbackCongr Y.topIso.inv_hom_id ≪≫
      Scheme.Modules.pullbackId Y
  exact (NatIso.isIso_map_iff T φ).mp (G.map_isIso _)

private theorem isIso_pullbackFrame {Y Z : Scheme.{0}} (f : Z ⟶ Y) {M : Y.Modules}
    (φ : structureModule Y ⟶ M) [IsIso φ] :
    IsIso (topSectionHom Z _ (localPullbackSection f M ⊤ ⊤ (by simp)
      (φ.app ⊤ (1 : Γ(Y, ⊤))))) := by
  let U : Y.Opens := ⊤
  let W : Z.Opens := ⊤
  have hWU : W ≤ f ⁻¹ᵁ U := by simp [U, W]
  let a := f.resLE U W hWU
  let q := onOpen φ U
  have hq : topSectionHom U.toScheme _
      ((openSectionsIso (Over.mk Y.toSpecΓ) M U).inv (φ.app U (1 : Γ(Y, U)))) = q := by
    let E := openSectionsIso (Over.mk Y.toSpecΓ) M U
    have h := congrArg E.inv (onOpen_one (Over.mk Y.toSpecΓ) φ U).symm
    exact (congrArg (topSectionHom U.toScheme _) (h.trans (E.hom_inv_id_apply _))).trans
      (sectionHom_homSection (Over.mk U.toScheme.toSpecΓ) _ q)
  have : IsIso q := isIso_onOpen φ U
  have : IsIso (pullbackSection a q) := by unfold pullbackSection; infer_instance
  let c := (Scheme.Modules.pullbackComp a U.ι).hom.app M ≫
    (Scheme.Modules.pullbackCongr (Scheme.Hom.resLE_comp_ι f hWU)).hom.app M ≫
    (Scheme.Modules.pullbackComp W.ι f).inv.app M
  let ψ := pullbackSection a q ≫ c
  have : IsIso ψ := by dsimp only [ψ, c]; infer_instance
  let s := (openSectionsIso (Over.mk Z.toSpecΓ) _ W).hom (ψ.app ⊤ (1 : Γ(W.toScheme, ⊤)))
  have hs : localPullbackSection f M U W (by simp [U, W]) (φ.app U (1 : Γ(Y, U))) = s := by
    unfold localPullbackSection
    dsimp only
    rw [hq]
    rfl
  let θ := topSectionHom Z _ s
  have hθ : onOpen θ W = ψ := by
    have hone := onOpen_one (Over.mk Z.toSpecΓ) θ W
    have ht : θ.app W (1 : Γ(Z, W)) = s := homSection_sectionHom _ _ _
    have hx := congrArg (openSectionsIso (Over.mk Z.toSpecΓ) _ W).inv (hone.trans ht)
    simp only [Iso.hom_inv_id_apply, s] at hx
    change homSection (Over.mk W.toScheme.toSpecΓ) (onOpen θ W) =
      homSection (Over.mk W.toScheme.toSpecΓ) ψ at hx
    simpa only [sectionHom_homSection] using congrArg (sectionHom (Over.mk W.toScheme.toSpecΓ) _) hx
  rw [hs]
  exact isIso_of_onTop θ (hθ ▸ ‹IsIso ψ›)

private theorem frame_eval_ne_zero {K : Type} [NormedField K] (X : Over (Spec (.of K)))
    {L : X.left.Modules} (φ : structureModule X.left ⟶ L) [IsIso φ]
    (p : ValuedLineFibres.Point K X) :
    ValuedLineFibres.evaluateSection K X L (φ.app ⊤ (1 : Γ(X.left, ⊤))) p trivial ≠ 0 := by
  let s := φ.app ⊤ (1 : Γ(X.left, ⊤))
  have hframe (W : X.left.Opens) (hW : W ≤ ⊤) (y : Γ(L, W)) :
      ∃! a : Γ(X.left, W), a • L.presheaf.map (homOfLE hW).op s = y := by
    have hs : L.presheaf.map (homOfLE hW).op s = φ.app W (1 : Γ(X.left, W)) := by
      change L.val.map _ (φ.val.app _ _) = _
      rw [← PresheafOfModules.naturality_apply]
      exact congrArg (φ.app W) (X.left.presheaf.map (homOfLE hW).op).hom.map_one
    rw [hs]
    have he (a : Γ(X.left, W)) : a • φ.app W (1 : Γ(X.left, W)) = φ.app W a := by
      rw [← Scheme.Modules.Hom.app_smul]
      exact congrArg (φ.app W) (mul_one a)
    simp only [he]
    exact (Function.bijective_iff_existsUnique _).mp
      (ConcreteCategory.bijective_of_isIso (φ.app W)) y
  let R := X.left.presheaf.stalk p.schemePoint
  let H := ValuedLineFibres.CompletedResidue K X p
  let T := ValuedLineFibres.moduleStalk K X L p
  let g : T := L.presheaf.germ ⊤ p.schemePoint trivial s
  let e : R ≃ₗ[R] T := LinearEquiv.ofBijective ((LinearMap.id : R →ₗ[R] R).smulRight g)
    ((Function.bijective_iff_existsUnique _).mpr
      (L.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq s hframe
        (x := p.schemePoint) trivial))
  have he : e.symm g = 1 := by
    apply e.injective
    change e (e.symm g) = (1 : R) • g
    rw [e.apply_symm_apply, one_smul]
  intro hz
  have ht := congrArg (TensorProduct.map (LinearMap.id : H →ₗ[R] H) e.symm.toLinearMap) hz
  change TensorProduct.map _ _ ((1 : H) ⊗ₜ[R] g) = _ at ht
  have hv : (1 : H) ⊗ₜ[R] (1 : R) = 0 := by simpa [he] using ht
  exact (one_ne_zero : (1 : H) ≠ 0) (by simpa using congrArg (TensorProduct.rid R H) hv)

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))}
  {L : X.left.Modules} (B : EffectiveBoundary A X)

private theorem continuous_gauge (v : A.places) : Continuous (gauge A X B.toBoundary v) := by
  let φ := pullbackSection B.openMap.left B.sectionMap
  have : IsIso φ := isIso_boundarySectionMap B.toBoundary
  let s := placeBoundarySection A X B.toBoundary v
  let Y := placeScheme A X v
  let ψ := topSectionHom Y.left _ s
  have : IsIso ψ := isIso_pullbackFrame (placeProjection A X v) φ
  have hs : ψ.app ⊤ (1 : Γ(Y.left, ⊤)) = s := homSection_sectionHom _ _ _
  let z := fun p : ValuedLineFibres.Point _ Y ↦ ValuedLineFibres.evaluateSection _ Y _ s p trivial
  have hz (p) : z p ≠ 0 := by
    dsimp only [z]
    rw [← hs]
    exact frame_eval_ne_zero Y ψ p
  have hc : Continuous (fun p ↦ norm B.metric v p (z p)) :=
    ((B.metric.metric v).continuous ⊤ s).comp (continuous_id.subtype_mk (fun _ ↦ trivial))
  exact (hc.log fun p ↦ fun h ↦ hz p ((norm_zero_iff _ _ _ _).mp h)).neg

-- Adding one in the logarithm controls absolute error continuously even where a section vanishes.
private theorem log_add_one_sub_le {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d)
    (h : Real.log x - Real.log y ≤ d) : Real.log (x + 1) - Real.log (y + 1) ≤ d := by
  have hxy : x ≤ Real.exp d * y := by
    rw [← Real.exp_log hy, ← Real.exp_add, ← Real.log_le_iff_le_exp hx]
    linarith
  have h1 : 1 ≤ Real.exp d := by simpa using Real.exp_le_exp.mpr hd
  have hsum : x + 1 ≤ Real.exp d * (y + 1) := by linarith [mul_add (Real.exp d) y 1]
  have hlog := Real.log_le_log (by linarith : 0 < x + 1) hsum
  rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp] at hlog
  linarith

private theorem continuous_weighted_limit {S : Type*} [TopologicalSpace S]
    {F : ℕ → S → ℝ} {l G : S → ℝ} (hF : ∀ n, Continuous (F n)) (hG : Continuous G)
    (hpos : ∀ x, 0 ≤ G x) (ht : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (l x)))
    (hC : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ∀ x,
      |F m x - F n x| ≤ δ * G x) : Continuous l := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  let C := G x + 1
  have hCpos : 0 < C := by dsimp [C]; linarith [hpos x]
  let δ := ε / 3 / C
  have hδ : 0 < δ := div_pos (by positivity) hCpos
  obtain ⟨N, hN⟩ := hC δ hδ
  have hdist (y) (hy : G y ≤ C) : dist (l y) (F N y) ≤ ε / 3 := by
    rw [Real.dist_eq]
    calc
      _ ≤ δ * G y := le_of_tendsto (((ht y).sub tendsto_const_nhds).abs)
        ((eventually_ge_atTop N).mono fun m hm ↦ hN m N hm le_rfl y)
      _ ≤ δ * C := mul_le_mul_of_nonneg_left hy hδ.le
      _ = ε / 3 := div_mul_cancel₀ _ hCpos.ne'
  have hnear : ∀ᶠ y in 𝓝 x, dist (F N y) (F N x) < ε / 3 :=
    Metric.continuousAt_iff'.mp (hF N).continuousAt (ε / 3) (by positivity)
  have hbound : ∀ᶠ y in 𝓝 x, G y < C := hG.continuousAt.eventually_lt_const (lt_add_one _)
  filter_upwards [hnear, hbound] with y hy hyG
  have hx := hdist x (lt_add_one _).le
  rw [dist_comm] at hx
  linarith [dist_triangle4 (l y) (F N y) (F N x) (l x), hdist y hyG.le]

private theorem continuous_section_limit (f : CauchySequence (L := L) B) (v : A.places)
    (U : (placeScheme A X v).left.Opens) (s : Γ(placeLine A X L v, U)) :
    Continuous (fun p : {p : Point (A := A) (X := X) v // p.schemePoint ∈ U} ↦
      fibreNorm B (Quotient.mk _ f) v p.val
        (ValuedLineFibres.evaluateSection _ _ _ s p.val p.2)) := by
  let S := {p : Point (A := A) (X := X) v // p.schemePoint ∈ U}
  let z := fun p : S ↦ ValuedLineFibres.evaluateSection _ _ _ s p.val p.2
  let F := fun n (p : S) ↦ norm (f.val n) v p.val (z p)
  let l := fun p : S ↦ fibreNorm B (Quotient.mk _ f) v p.val (z p)
  have hF (n p) : 0 ≤ F n p := ((f.val n).metric v).fibreNorm p.val |>.nonnegative _
  have hl (p) : 0 ≤ l p := fibreNorm_nonnegative ..
  have hc : Continuous (fun p ↦ Real.log (l p + 1)) := by
    apply continuous_weighted_limit (F := fun n p ↦ Real.log (F n p + 1))
      (G := fun p ↦ gauge A X B.toBoundary v p.val)
    · exact fun n ↦ (((f.val n).metric v).continuous U s |>.add continuous_const).log
        fun p ↦ (show 0 < F n p + 1 by linarith [hF n p]).ne'
    · exact (continuous_gauge B v).comp continuous_subtype_val
    · exact fun p ↦ B.nonnegative _ _
    · intro p
      exact ((fibreNorm_tendsto B f v p.val (z p)).add tendsto_const_nhds).log
        (by linarith [hl p] : l p + 1 ≠ 0)
    · intro δ hδ
      obtain ⟨N, hN⟩ := f.property δ hδ
      refine ⟨N, fun m n hm hn p ↦ ?_⟩
      have hd := mul_nonneg hδ.le (B.nonnegative v p.val)
      by_cases hz : z p = 0
      · have h0 (i) : F i p = 0 := (norm_zero_iff _ _ _ _).mpr hz
        simpa only [h0, sub_self, abs_zero] using hd
      · have hp (i) : 0 < F i p := (hF i p).lt_of_ne'
          (fun h ↦ hz ((norm_zero_iff _ _ _ _).mp h))
        have H (i j) (hi : N ≤ i) (hj : N ≤ j) := log_add_one_sub_le (hp i) (hp j) hd
          (abs_le.mp (hN i j hi hj v p.val (z p) hz)).2
        exact abs_le.mpr ⟨by linarith [H n m hn hm], H m n hm hn⟩
  have h := (Real.continuous_exp.comp hc).sub (continuous_const (y := (1 : ℝ)))
  have hpos (p) : 0 < l p + 1 := by linarith [hl p]
  change Continuous (fun p ↦ Real.exp (Real.log (l p + 1)) - 1) at h
  simpa only [Real.exp_log (hpos _), add_sub_cancel_right] using h

private def realizeSequence (f : CauchySequence (L := L) B) : Realization B (Quotient.mk _ f) where
  metric.line := (f.val 0).line
  metric.metric v := {
    line := ((f.val 0).metric v).line
    fibreNorm := fun p ↦ {
      norm := fibreNorm B (Quotient.mk _ f) v p
      nonnegative := fibreNorm_nonnegative B _ v p
      zero := fibreNorm_zero_iff B _ v p
      triangle := fun z w ↦ le_of_tendsto_of_tendsto' (fibreNorm_tendsto B f v p (z + w))
        ((fibreNorm_tendsto B f v p z).add (fibreNorm_tendsto B f v p w))
        (fun n ↦ (((f.val n).metric v).fibreNorm p).triangle z w)
      homogeneous := fun a z ↦ tendsto_nhds_unique (fibreNorm_tendsto B f v p (a • z))
        ((tendsto_const_nhds.mul (fibreNorm_tendsto B f v p z)).congr
          (fun n ↦ ((((f.val n).metric v).fibreNorm p).homogeneous a z).symm)) }
    continuous := continuous_section_limit B f v }
  normalized _ _ _ := rfl

/-- Continuity realizes the native quotient's exact pointwise limit norms. -/
public def completedMetric (A : AdelicField K) (X : Over (Spec (.of K))) (L : X.left.Modules)
    (B : EffectiveBoundary A X) (m : BoundaryMetricCompletion (L := L) B) :
    MathlibExt.AlgebraicGeometry.AdelicCompletionEvaluations.Realization B m :=
  Quotient.out_eq m ▸ realizeSequence B m.out

end WantedExt.AlgebraicGeometry.AdelicCompletionOperations
