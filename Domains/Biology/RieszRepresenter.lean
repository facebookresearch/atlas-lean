/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith

/-!
# Riesz representation and doubly robust population moments

`Represents` identifies ambient square-integrable representers of an expected functional.
For a linear expected functional satisfying the measurable mean-square bound with a finite
nonnegative constant and a positive exponent, the theorem constructs its continuous extension
and unique minimal representer in the closure of the nuisance subspace. It proves projection
and norm identities, integrability on both probability spaces, and both population moment
identities under residual orthogonality. The covariate map preserves the probability measure,
and the outcome is square integrable. The target is the expected functional at the reference
regression; orthogonality is assumed against the nuisance subspace.
The proof normalizes nuisance vectors and extends
continuous functionals from the dense inclusion into the closure.

Source: V. Chernozhukov, W. K. Newey and R. Singh, "A simple and general debiased machine
learning theorem with finite-sample guarantees", Biometrika 110 (2023), 257–264,
Section 3, Assumption 1, Lemma 1 and the following doubly robust estimating equation,
https://doi.org/10.1093/biomet/asac033.
-/

@[expose] public section

namespace WantedExt.Biology.RieszRepresenterWanted

open MeasureTheory
open scoped ENNReal

/-- An ambient square-integrable representer of the expected functional on `Γ`. -/
def Represents {X : Type*} [MeasurableSpace X] (pr : Measure X)
    (Γ : Submodule ℝ (Lp ℝ 2 pr)) (m : Γ → X → ℝ) (α : Lp ℝ 2 pr) : Prop :=
  ∀ γ : Γ, (∫ w, m γ w ∂pr) = ∫ w, α w * (γ : Lp ℝ 2 pr) w ∂pr

private theorem square_integrable {X : Type*} [MeasurableSpace X]
    (pr : Measure X) (f : X → ℝ) (hf : AEStronglyMeasurable f pr)
    (C : ℝ) (hC : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂pr) ≤ ENNReal.ofReal C) :
    MemLp f 2 pr := by
  apply (memLp_two_iff_integrable_sq hf).2
  apply (lintegral_ofReal_ne_top_iff_integrable (hf.pow 2)
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x))).1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hC

private theorem square_norm {X : Type*} [MeasurableSpace X]
    (pr : Measure X) (f : X → ℝ) (hf : MemLp f 2 pr) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂pr := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, pow_two]

private theorem expectation_norm_le {X : Type*} [MeasurableSpace X]
    (pr : Measure X) [IsProbabilityMeasure pr] (f : X → ℝ) (hf : MemLp f 2 pr) :
    ‖∫ x, f x ∂pr‖ ≤ ‖hf.toLp f‖ := by
  have h1 : MemLp (fun _ : X => (1 : ℝ)) 2 pr := memLp_const 1
  have hn1 : ‖h1.toLp (fun _ : X => (1 : ℝ))‖ = 1 := by
    have h := square_norm pr _ h1
    simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    nlinarith [norm_nonneg (h1.toLp (fun _ : X => (1 : ℝ)))]
  have hi : inner ℝ (h1.toLp (fun _ : X => (1 : ℝ))) (hf.toLp f) =
      ∫ x, f x ∂pr := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h1.coeFn_toLp, hf.coeFn_toLp] with x h1x hfx
    simp [hfx]
  have h := norm_inner_le_norm (𝕜 := ℝ)
    (h1.toLp (fun _ : X => (1 : ℝ))) (hf.toLp f)
  rw [hi, hn1, one_mul] at h
  exact h

private theorem integral_comp_preserving {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (pr : Measure X)
    (W : Ω → X) (hW : MeasurePreserving W P pr)
    (f : X → ℝ) (hf : AEStronglyMeasurable f pr) :
    (∫ ω, f (W ω) ∂P) = ∫ x, f x ∂pr := by
  rw [← hW.map_eq]
  exact (integral_map hW.measurable.aemeasurable (hW.map_eq.symm ▸ hf)).symm

private theorem residual_inner {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (pr : Measure X)
    (W : Ω → X) (hW : MeasurePreserving W P pr) (Y : Ω → ℝ) (hY : MemLp Y 2 P)
    (α γ : Lp ℝ 2 pr) :
    (∫ ω, α (W ω) * (Y ω - γ (W ω)) ∂P) =
      inner ℝ (Lp.compMeasurePreservingₗᵢ ℝ W hW α)
        (hY.toLp Y - Lp.compMeasurePreservingₗᵢ ℝ W hW γ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving α hW,
    Lp.coeFn_compMeasurePreserving γ hW, hY.coeFn_toLp,
    Lp.coeFn_sub (hY.toLp Y) (Lp.compMeasurePreservingₗᵢ ℝ W hW γ)] with ω hα hγ hYω hsub
  change (Lp.compMeasurePreservingₗᵢ ℝ W hW α) ω = α (W ω) at hα
  change (Lp.compMeasurePreservingₗᵢ ℝ W hW γ) ω = γ (W ω) at hγ
  simp only [hsub, Pi.sub_apply, hYω, hα, hγ, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem functional_bound {X : Type*} [MeasurableSpace X]
    (pr : Measure X) [IsProbabilityMeasure pr] (Γ : Submodule ℝ (Lp ℝ 2 pr))
    (m : Γ → X → ℝ)
    (hsmul : ∀ (c : ℝ) (γ : Γ), (∫ w, m (c • γ) w ∂pr) = c * ∫ w, m γ w ∂pr)
    (Qbar q : ℝ) (hQbar : 0 ≤ Qbar) (hq : 0 < q)
    (hmeas : ∀ γ : Γ, AEStronglyMeasurable (m γ) pr)
    (hms : ∀ γ : Γ, (∫⁻ w, ENNReal.ofReal (m γ w ^ 2) ∂pr) ≤
      ENNReal.ofReal (Qbar * (∫ w, (γ : Lp ℝ 2 pr) w ^ 2 ∂pr) ^ q)) :
    ∀ γ : Γ, ‖∫ w, m γ w ∂pr‖ ≤ Real.sqrt Qbar * ‖γ‖ := by
  intro γ
  by_cases hγ : γ = 0
  · subst γ
    have hf := square_integrable pr _ (hmeas 0) _ (hms 0)
    have hz : (∫ w, ((0 : Γ) : Lp ℝ 2 pr) w ^ 2 ∂pr) = 0 := by
      simp [pow_two]
    have hs : (∫ w, m 0 w ^ 2 ∂pr) ≤ 0 := by
      apply (ENNReal.ofReal_le_ofReal_iff (le_refl 0)).1
      rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
        (Filter.Eventually.of_forall fun w => sq_nonneg (m 0 w))]
      simpa only [hz, Real.zero_rpow hq.ne', mul_zero] using hms 0
    have hn : ‖hf.toLp (m 0)‖ = 0 := by
      nlinarith [square_norm pr _ hf, norm_nonneg (hf.toLp (m 0))]
    simpa only [norm_zero, mul_zero, hn] using expectation_norm_le pr _ hf
  · have hn : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
    let δ : Γ := ‖γ‖⁻¹ • γ
    have hδnorm : ‖δ‖ = 1 := by
      change ‖‖γ‖⁻¹ • γ‖ = 1
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg γ)), inv_mul_cancel₀ hn.ne']
    have hsquare : (∫ w, (δ : Lp ℝ 2 pr) w ^ 2 ∂pr) = 1 := by
      have h : (∫ w, (δ : Lp ℝ 2 pr) w ^ 2 ∂pr) = ‖δ‖ ^ 2 := by
        rw [← Submodule.norm_coe, ← real_inner_self_eq_norm_sq, L2.inner_def]
        simp [pow_two]
      simpa only [hδnorm, one_pow] using h
    have hf : MemLp (m δ) 2 pr := square_integrable pr _ (hmeas δ) _ (hms δ)
    have hsq : (∫ w, m δ w ^ 2 ∂pr) ≤ Qbar := by
      apply (ENNReal.ofReal_le_ofReal_iff hQbar).1
      rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
        (Filter.Eventually.of_forall fun w => sq_nonneg (m δ w))]
      simpa only [hsquare, Real.one_rpow, mul_one] using hms δ
    have hb : ‖∫ w, m δ w ∂pr‖ ≤ Real.sqrt Qbar := by
      apply (expectation_norm_le pr _ hf).trans
      calc
        ‖hf.toLp (m δ)‖ = Real.sqrt (‖hf.toLp (m δ)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt Qbar := Real.sqrt_le_sqrt ((square_norm pr _ hf).trans_le hsq)
    change ‖∫ w, m (‖γ‖⁻¹ • γ) w ∂pr‖ ≤ Real.sqrt Qbar at hb
    rw [hsmul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg γ))] at hb
    simpa only [mul_comm] using (inv_mul_le_iff₀ hn).1 hb

/-- A linear, mean-square continuous expected functional on a possibly nonclosed nuisance
subspace has a unique minimal Riesz representer in its closure. Every ambient representer
projects to this one, whose norm is the operator norm of the functional and is at most
`√Qbar`. Under residual orthogonality, the population moment equals the target when either
the regression or the minimal representer is correct, and all displayed moments are integrable.

The outcome, which is square integrable, and the covariates, whose law is `pr`, share a
probability space; the outcome need not be a function of
the covariates. Linearity concerns only the expectation of `m`. The nonnegative finite
continuity constant and positive exponent bound the extended integral of the square, with
almost-everywhere strong measurability explicit, so square integrability is a conclusion.
Residual orthogonality expresses the regression/projection condition without assuming that
projection onto a nonclosed subspace exists. `F` is the continuous extension to the closure;
its restriction has the original functional's operator norm. Riesz representation uses
`InnerProductSpace.toDual`.

Source: V. Chernozhukov, W. K. Newey and R. Singh, "A simple and general debiased machine
learning theorem with finite-sample guarantees", Biometrika 110 (2023), 257–264,
Section 3, Assumption 1, Lemma 1 and the following doubly robust estimating equation,
https://doi.org/10.1093/biomet/asac033. -/
public theorem exists_minimalRepresenter_and_doublyRobustMoment
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (pr : Measure X) [IsProbabilityMeasure pr]
    (W : Ω → X) (hW : MeasurePreserving W P pr)
    (Y : Ω → ℝ) (hY : MemLp Y 2 P)
    (Γ : Submodule ℝ (Lp ℝ 2 pr)) (γ₀ : Γ) (m : Γ → X → ℝ)
    (θ₀ : ℝ) (hθ₀ : θ₀ = ∫ w, m γ₀ w ∂pr)
    (hadd : ∀ γ δ : Γ, (∫ w, m (γ + δ) w ∂pr) =
      (∫ w, m γ w ∂pr) + ∫ w, m δ w ∂pr)
    (hsmul : ∀ (c : ℝ) (γ : Γ), (∫ w, m (c • γ) w ∂pr) =
      c * ∫ w, m γ w ∂pr)
    (Qbar q : ℝ) (hQbar : 0 ≤ Qbar) (hq : 0 < q)
    (hmeas : ∀ γ : Γ, AEStronglyMeasurable (m γ) pr)
    (hms : ∀ γ : Γ, (∫⁻ w, ENNReal.ofReal (m γ w ^ 2) ∂pr) ≤
      ENNReal.ofReal (Qbar * (∫ w, (γ : Lp ℝ 2 pr) w ^ 2 ∂pr) ^ q)) :
    (∀ γ : Γ, MemLp (m γ) 2 pr ∧ Integrable (m γ) pr ∧
      Integrable (fun ω => m γ (W ω)) P) ∧
    (∀ (γ : Γ) (α : Lp ℝ 2 pr),
      Integrable (fun w => α w * (γ : Lp ℝ 2 pr) w) pr ∧
      Integrable (fun ω => m γ (W ω) + α (W ω) *
        (Y ω - (γ : Lp ℝ 2 pr) (W ω))) P) ∧
    ∃ F : Γ.topologicalClosure →L[ℝ] ℝ,
      (∀ γ : Γ, F (Γ.inclusion Γ.le_topologicalClosure γ) = ∫ w, m γ w ∂pr) ∧
      let αmin := (InnerProductSpace.toDual ℝ Γ.topologicalClosure).symm F
      let ℓ := F.comp ((Γ.inclusion Γ.le_topologicalClosure).mkContinuous 1
        (by intro γ; simp))
      Represents pr Γ m (αmin : Lp ℝ 2 pr) ∧
      (∀ β : Γ.topologicalClosure, Represents pr Γ m (β : Lp ℝ 2 pr) → β = αmin) ∧
      (∀ α : Lp ℝ 2 pr, Represents pr Γ m α →
        Γ.topologicalClosure.orthogonalProjectionOnto α = αmin ∧ ‖αmin‖ ≤ ‖α‖) ∧
      ‖αmin‖ = ‖ℓ‖ ∧ ‖ℓ‖ ≤ Real.sqrt Qbar ∧
      ((∀ α : Γ, (∫ ω, (α : Lp ℝ 2 pr) (W ω) *
          (Y ω - (γ₀ : Lp ℝ 2 pr) (W ω)) ∂P) = 0) →
        ∀ γ α : Γ,
          θ₀ = (∫ ω, m γ₀ (W ω) + (α : Lp ℝ 2 pr) (W ω) *
            (Y ω - (γ₀ : Lp ℝ 2 pr) (W ω)) ∂P) ∧
          θ₀ = ∫ ω, m γ (W ω) + (αmin : Lp ℝ 2 pr) (W ω) *
            (Y ω - (γ : Lp ℝ 2 pr) (W ω)) ∂P)
    := by
  classical
  have hm : ∀ γ : Γ, MemLp (m γ) 2 pr :=
    fun γ => square_integrable pr _ (hmeas γ) _ (hms γ)
  have hi : ∀ γ : Γ, Integrable (m γ) pr := fun γ => (hm γ).integrable (by norm_num)
  have hiW : ∀ γ : Γ, Integrable (fun ω => m γ (W ω)) P :=
    fun γ => ((hm γ).comp_measurePreserving hW).integrable (by norm_num)
  have hp : ∀ α γ : Lp ℝ 2 pr,
      Integrable (fun ω => α (W ω) * (Y ω - γ (W ω))) P :=
    fun α γ => (((Lp.memLp α).comp_measurePreserving hW).integrable_mul
      (hY.sub ((Lp.memLp γ).comp_measurePreserving hW)))
  refine ⟨fun γ => ⟨hm γ, hi γ, hiW γ⟩,
    fun γ α => ⟨(Lp.memLp α).integrable_mul (Lp.memLp (γ : Lp ℝ 2 pr)),
      (hiW γ).add (hp α γ)⟩, ?_⟩
  let L : Γ →ₗ[ℝ] ℝ :=
    { toFun := fun γ => ∫ w, m γ w ∂pr
      map_add' := hadd
      map_smul' := fun c γ => hsmul c γ }
  let e := Γ.inclusion Γ.le_topologicalClosure
  have hen : ∀ γ : Γ, ‖e γ‖ = ‖γ‖ := fun γ => rfl
  have hd : DenseRange e := (denseRange_inclusion_iff Γ.le_topologicalClosure).2 le_rfl
  have hb : ∀ γ : Γ, ‖L γ‖ ≤ Real.sqrt Qbar * ‖e γ‖ := by
    intro γ
    change ‖∫ w, m γ w ∂pr‖ ≤ Real.sqrt Qbar * ‖e γ‖
    rw [hen]
    exact functional_bound pr Γ m hsmul Qbar q hQbar hq hmeas hms γ
  let F : Γ.topologicalClosure →L[ℝ] ℝ := L.extendOfNorm e
  have hF : ∀ γ : Γ, F (e γ) = ∫ w, m γ w ∂pr :=
    fun γ => LinearMap.extendOfNorm_eq hd ⟨Real.sqrt Qbar, hb⟩ γ
  refine ⟨F, hF, ?_⟩
  let αmin := (InnerProductSpace.toDual ℝ Γ.topologicalClosure).symm F
  let ℓ := F.comp (e.mkContinuous 1 (by intro γ; simp [e]))
  change Represents pr Γ m (αmin : Lp ℝ 2 pr) ∧
    (∀ β : Γ.topologicalClosure, Represents pr Γ m (β : Lp ℝ 2 pr) → β = αmin) ∧
    (∀ α : Lp ℝ 2 pr, Represents pr Γ m α →
      Γ.topologicalClosure.orthogonalProjectionOnto α = αmin ∧ ‖αmin‖ ≤ ‖α‖) ∧
    ‖αmin‖ = ‖ℓ‖ ∧ ‖ℓ‖ ≤ Real.sqrt Qbar ∧ _
  have hrep : Represents pr Γ m (αmin : Lp ℝ 2 pr) := by
    intro γ
    rw [← hF γ, ← InnerProductSpace.toDual_symm_apply]
    change inner ℝ (αmin : Lp ℝ 2 pr) (γ : Lp ℝ 2 pr) = _
    simp only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]
  have hu : ∀ β : Γ.topologicalClosure,
      Represents pr Γ m (β : Lp ℝ 2 pr) → β = αmin := by
    intro β hβ
    apply (InnerProductSpace.toDual ℝ Γ.topologicalClosure).injective
    dsimp only [αmin]
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply ContinuousLinearMap.ext
    have heq := hd.equalizer ((innerSL ℝ β).continuous) F.continuous (funext fun γ => ?_)
    · intro x
      exact congrFun heq x
    · change inner ℝ (β : Lp ℝ 2 pr) (γ : Lp ℝ 2 pr) = F (e γ)
      rw [hF γ, hβ γ]
      simp only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]
  have hproj : ∀ α : Lp ℝ 2 pr, Represents pr Γ m α →
      Γ.topologicalClosure.orthogonalProjectionOnto α = αmin ∧ ‖αmin‖ ≤ ‖α‖ := by
    intro α hα
    have heq : Γ.topologicalClosure.orthogonalProjectionOnto α = αmin := by
      apply hu
      intro γ
      calc
        (∫ w, m γ w ∂pr) = inner ℝ α (γ : Lp ℝ 2 pr) := by
          simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using hα γ
        _ = inner ℝ (Γ.topologicalClosure.orthogonalProjectionOnto α) (e γ) :=
          (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (e γ) α).symm
        _ = _ := by
          change inner ℝ (Γ.topologicalClosure.orthogonalProjectionOnto α : Lp ℝ 2 pr)
            (γ : Lp ℝ 2 pr) = _
          simp only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]
    exact ⟨heq, heq ▸ Γ.topologicalClosure.norm_orthogonalProjectionOnto_apply_le α⟩
  have hnF : ‖F‖ = ‖ℓ‖ := by
    apply le_antisymm
    · apply F.opNorm_le_bound (norm_nonneg ℓ)
      apply isClosed_property hd
        (isClosed_le F.continuous.norm (continuous_const.mul continuous_norm))
      intro γ
      change ‖F (e γ)‖ ≤ ‖ℓ‖ * ‖e γ‖
      rw [hen]
      exact ℓ.le_opNorm γ
    · apply ℓ.opNorm_le_bound (norm_nonneg F)
      intro γ
      change ‖F (e γ)‖ ≤ ‖F‖ * ‖γ‖
      rw [← hen γ]
      exact F.le_opNorm (e γ)
  refine ⟨hrep, hu, hproj,
    (InnerProductSpace.toDual ℝ Γ.topologicalClosure).symm.norm_map F |>.trans hnF,
    ?_, ?_⟩
  · rw [← hnF]
    exact LinearMap.opNorm_extendOfNorm_le hd (Real.sqrt_nonneg Qbar) hb
  · intro hortho
    let T : Lp ℝ 2 pr →ₗᵢ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗᵢ ℝ W hW
    let r := hY.toLp Y - T (γ₀ : Lp ℝ 2 pr)
    let R : Γ.topologicalClosure →L[ℝ] ℝ :=
      ((innerSL ℝ r).comp T.toContinuousLinearMap).comp Γ.topologicalClosure.subtypeL
    have hR : ∀ β : Γ.topologicalClosure, R β = 0 := by
      have heq := hd.equalizer (h := fun _ => (0 : ℝ)) R.continuous
        continuous_const (funext fun α => ?_)
      · intro β
        exact congrFun heq β
      · change inner ℝ r (T (α : Lp ℝ 2 pr)) = 0
        rw [real_inner_comm, ← residual_inner P pr W hW Y hY]
        exact hortho α
    have hmom : ∀ (γ : Γ) (α : Lp ℝ 2 pr),
        (∫ ω, m γ (W ω) + α (W ω) * (Y ω - (γ : Lp ℝ 2 pr) (W ω)) ∂P) =
          (∫ w, m γ w ∂pr) + inner ℝ (T α) (hY.toLp Y - T (γ : Lp ℝ 2 pr)) := by
      intro γ α
      rw [integral_add (hiW γ) (hp α γ),
        integral_comp_preserving P pr W hW _ (hmeas γ), residual_inner]
    intro γ α
    constructor
    · rw [hmom, ← hθ₀, ← residual_inner P pr W hW Y hY, hortho, add_zero]
    · rw [hmom]
      have hr : inner ℝ (T (αmin : Lp ℝ 2 pr)) r = 0 := by
        rw [real_inner_comm]
        exact hR αmin
      have hiα : ∀ δ : Γ, inner ℝ (αmin : Lp ℝ 2 pr) (δ : Lp ℝ 2 pr) =
          ∫ w, m δ w ∂pr := by
        intro δ
        simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using (hrep δ).symm
      have hsub : hY.toLp Y - T (γ : Lp ℝ 2 pr) =
          r + T (γ₀ : Lp ℝ 2 pr) - T (γ : Lp ℝ 2 pr) := by
        dsimp only [r]
        abel
      rw [hsub, inner_sub_right, inner_add_right, hr, zero_add,
        T.inner_map_map, T.inner_map_map, hiα, hiα, ← hθ₀]
      ring

end WantedExt.Biology.RieszRepresenterWanted
