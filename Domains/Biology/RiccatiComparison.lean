/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The compact-interval gluing in `linear_solution_on` and the regularity reconstruction
in `solution_exists` are adapted from facebookresearch/atlas-lean, revision
`dac6e010f33abbdf3a4b76b6eca7d2f72ba6eaaf`, respectively:
* `MathlibExt/Analysis/ODE/LinearSystemFundamentalMatrix.lean`
* `MathlibExt/Analysis/ODE/SturmLiouvilleExistence.lean`
Copyright (c) Meta Platforms, Inc. and affiliates.
The sources use the repository LICENSE, which contains Apache License, Version 2.0,
and do not list individual authors.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.ProjIcc
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix


/-!
# Riccati comparison for a second-order non-autonomous linear ODE

The definitions describe half-open time intervals and interval-relative `C²` solutions.
The theorem states comparison with a positive `C²` function and fixed-rate exponential growth.

Source: R. A. Van Gorder, V. Klika and A. L. Krause,
*Turing conditions for pattern forming systems on evolving manifolds*, J. Math. Biol. (2021),
Section 3.1, Theorem 3.1 and its corollary (preprint numbering),
https://doi.org/10.1007/s00285-021-01552-y; https://arxiv.org/abs/1904.09683.
-/

@[expose] public section

namespace WantedExt.Biology.RiccatiComparisonWanted

open Filter Set
open scoped Topology

/-- The half-open time interval `[t₀, t₁)`, with `t₁ = ⊤` allowing an infinite endpoint. -/
def timeInterval (t₀ : ℝ) (t₁ : WithTop ℝ) : Set ℝ :=
  {t | t₀ ≤ t ∧ (t : WithTop ℝ) < t₁}

/-- An interval-relative `C²` solution of `Y'' + F Y' + G Y = 0`.
Both derivatives are taken within `I`, including the right derivatives at its left endpoint. -/
def IsLinearODESolutionOn (I : Set ℝ) (F G Y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 Y I ∧ ∀ t ∈ I,
    derivWithin (derivWithin Y I) I t + F t * derivWithin Y I t + G t * Y t = 0

private lemma interval_uniqueDiff (t₀ : ℝ) (t₁ : WithTop ℝ) :
    UniqueDiffOn ℝ (timeInterval t₀ t₁) := by
  cases t₁ with
  | top =>
    have hI : timeInterval t₀ ⊤ = Set.Ici t₀ := by
      ext t
      simp [timeInterval]
    rw [hI]
    exact uniqueDiffOn_Ici t₀
  | coe b =>
    have hI : timeInterval t₀ (b : WithTop ℝ) = Set.Ico t₀ b := by
      ext t
      simp [timeInterval]
    rw [hI]
    exact uniqueDiffOn_Ico t₀ b

private lemma exponential_derivatives
    (I : Set ℝ) (hI : UniqueDiffOn ℝ I) (μ : ℝ → ℝ)
    (hμ : ContDiffOn ℝ 2 μ I) (δ t : ℝ) (ht : t ∈ I) :
    derivWithin (fun s => μ s * Real.exp (δ * s)) I t =
      (derivWithin μ I t + δ * μ t) * Real.exp (δ * t) ∧
    derivWithin (derivWithin (fun s => μ s * Real.exp (δ * s)) I) I t =
      (derivWithin (derivWithin μ I) I t +
        2 * δ * derivWithin μ I t + δ ^ 2 * μ t) * Real.exp (δ * t) := by
  have hdμ : ∀ s ∈ I, HasDerivWithinAt μ (derivWithin μ I s) I s :=
    fun s hs => (hμ.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hμ' : ContDiffOn ℝ 1 (derivWithin μ I) I :=
    hμ.derivWithin hI (by norm_num)
  have hdμ' : ∀ s ∈ I, HasDerivWithinAt (derivWithin μ I)
      (derivWithin (derivWithin μ I) I s) I s :=
    fun s hs => (hμ'.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hdexp (s : ℝ) : HasDerivWithinAt (fun r => Real.exp (δ * r))
      (δ * Real.exp (δ * s)) I s := by
    simpa [mul_comm] using (((hasDerivAt_id s).const_mul δ).exp).hasDerivWithinAt
  have hfirst : Set.EqOn
      (derivWithin (fun s => μ s * Real.exp (δ * s)) I)
      (fun s => (derivWithin μ I s + δ * μ s) * Real.exp (δ * s)) I := by
    intro s hs
    convert ((hdμ s hs).mul (hdexp s)).derivWithin (hI s hs) using 1
    ring
  refine ⟨hfirst ht, ?_⟩
  rw [derivWithin_congr hfirst (hfirst ht)]
  convert (((hdμ' t ht).add ((hdμ t ht).const_mul δ)).mul
    (hdexp t)).derivWithin (hI t ht) using 1
  dsimp
  ring

private lemma exponential_bound
    (I : Set ℝ) (hI : UniqueDiffOn ℝ I) (F G μ : ℝ → ℝ)
    (hμ : ContDiffOn ℝ 2 μ I) (hμpos : ∀ t ∈ I, 0 < μ t) (δ : ℝ)
    (hbound : ∀ t ∈ I,
      G t ≤ -derivWithin (derivWithin μ I) I t / μ t -
        (derivWithin μ I t / μ t + δ) * F t -
        2 * δ * (derivWithin μ I t / μ t) - δ ^ 2) :
    ∀ t ∈ I,
      G t ≤ -derivWithin (derivWithin (fun s => μ s * Real.exp (δ * s)) I) I t /
        (μ t * Real.exp (δ * t)) -
        (derivWithin (fun s => μ s * Real.exp (δ * s)) I t /
          (μ t * Real.exp (δ * t))) * F t := by
  intro t ht
  obtain ⟨hd, hdd⟩ := exponential_derivatives I hI μ hμ δ t ht
  rw [hd, hdd]
  have hμne := (hμpos t ht).ne'
  have hexpne := (Real.exp_pos (δ * t)).ne'
  convert hbound t ht using 1
  field_simp
  ring

private lemma comparison_of_nonnegative
    (I : Set ℝ) (hI : UniqueDiffOn ℝ I) (a b : ℝ)
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ I) (F G Φ Y : ℝ → ℝ)
    (hF : ContinuousOn F I) (hΦ : ContDiffOn ℝ 2 Φ I)
    (hΦpos : ∀ t ∈ I, 0 < Φ t) (hY : IsLinearODESolutionOn I F G Y)
    (hY₀ : Y a = Φ a) (hY₁ : derivWithin Y I a = derivWithin Φ I a)
    (hbound : ∀ t ∈ I, G t ≤ -derivWithin (derivWithin Φ I) I t / Φ t -
      (derivWithin Φ I t / Φ t) * F t)
    (hYnn : ∀ t ∈ Set.Icc a b, 0 ≤ Y t) : Φ b ≤ Y b := by
  let W : ℝ → ℝ := fun t => Φ t * derivWithin Y I t - derivWithin Φ I t * Y t
  let R : ℝ → ℝ := fun t => derivWithin (derivWithin Φ I) I t +
    F t * derivWithin Φ I t + G t * Φ t
  have hdΦ : ∀ t ∈ I, HasDerivWithinAt Φ (derivWithin Φ I t) I t :=
    fun t ht => (hΦ.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hdY : ∀ t ∈ I, HasDerivWithinAt Y (derivWithin Y I t) I t :=
    fun t ht => (hY.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hΦ' : ContDiffOn ℝ 1 (derivWithin Φ I) I :=
    hΦ.derivWithin hI (by norm_num)
  have hY' : ContDiffOn ℝ 1 (derivWithin Y I) I :=
    hY.1.derivWithin hI (by norm_num)
  have hdΦ' : ∀ t ∈ I, HasDerivWithinAt (derivWithin Φ I)
      (derivWithin (derivWithin Φ I) I t) I t :=
    fun t ht => (hΦ'.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hdY' : ∀ t ∈ I, HasDerivWithinAt (derivWithin Y I)
      (derivWithin (derivWithin Y I) I t) I t :=
    fun t ht => (hY'.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hdW : ∀ t ∈ I, HasDerivWithinAt W (-R t * Y t - F t * W t) I t := by
    intro t ht
    have heq : derivWithin (derivWithin Y I) I t =
        -F t * derivWithin Y I t - G t * Y t := by
      have := hY.2 t ht
      linarith
    convert ((hdΦ t ht).mul (hdY' t ht)).sub ((hdΦ' t ht).mul (hdY t ht)) using 1
    dsimp [W, R]
    rw [heq]
    ring
  have hR : ∀ t ∈ I, R t ≤ 0 := by
    intro t ht
    have hh := hbound t ht
    rw [div_mul_eq_mul_div, ← sub_div] at hh
    have hh' := (le_div_iff₀ (hΦpos t ht)).mp hh
    dsimp [R]
    linarith
  let Fc : ℝ → ℝ := fun t => F (Set.projIcc a b hab t)
  have hFc : Continuous Fc := by
    apply hF.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    intro t
    exact hsub (Set.projIcc a b hab t).property
  have hFceq : ∀ t ∈ Set.Icc a b, Fc t = F t := by
    intro t ht
    simp [Fc, Set.projIcc_of_mem _ ht]
  let E : ℝ → ℝ := fun t => Real.exp (∫ s in a..t, Fc s)
  have hE : Continuous E := Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (fun u v => hFc.intervalIntegrable u v) a)
  have hdE (t : ℝ) : HasDerivAt E (Fc t * E t) t := by
    simpa only [E, mul_comm] using (intervalIntegral.integral_hasDerivAt_right
      (hFc.intervalIntegrable a t) hFc.aestronglyMeasurable.stronglyMeasurableAtFilter
      hFc.continuousAt).exp
  have hWc : ContinuousOn W I :=
    (hΦ.continuousOn.mul hY'.continuousOn).sub (hΦ'.continuousOn.mul hY.1.continuousOn)
  have hmono : MonotoneOn (fun t => E t * W t) (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (hE.continuousOn.mul (hWc.mono hsub))
      (f' := fun t => -E t * R t * Y t)
    · intro t ht
      have ht' := interior_subset ht
      convert (hdE t).hasDerivWithinAt.mul ((hdW t (hsub ht')).mono
        (interior_subset.trans hsub)) using 1
      rw [hFceq t ht']
      ring
    · intro t ht
      have ht' := interior_subset ht
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (Real.exp_pos _).le) (hR t (hsub ht'))) (hYnn t ht')
  have hWa : W a = 0 := by
    dsimp [W]
    rw [hY₀, hY₁]
    ring
  have hWnn : ∀ t ∈ Set.Icc a b, 0 ≤ W t := by
    intro t ht
    have hh := hmono ⟨le_rfl, hab⟩ ht ht.1
    change E a * W a ≤ E t * W t at hh
    rw [hWa, mul_zero] at hh
    exact nonneg_of_mul_nonneg_right hh (Real.exp_pos _)
  have hquot : MonotoneOn (fun t => Y t / Φ t) (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      ((hY.1.continuousOn.div hΦ.continuousOn (fun t ht => (hΦpos t ht).ne')).mono hsub)
      (f' := fun t => W t / Φ t ^ 2)
    · intro t ht
      have ht' := hsub (interior_subset ht)
      convert ((hdY t ht').div (hdΦ t ht') (hΦpos t ht').ne').mono
        (interior_subset.trans hsub) using 1
      dsimp [W]
      ring
    · intro t ht
      exact div_nonneg (hWnn t (interior_subset ht)) (sq_nonneg _)
  have hh := hquot ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  change Y a / Φ a ≤ Y b / Φ b at hh
  rw [hY₀, div_self (hΦpos a (hsub ⟨le_rfl, hab⟩)).ne'] at hh
  simpa only [one_mul] using (le_div_iff₀ (hΦpos b (hsub ⟨hab, le_rfl⟩))).mp hh

private lemma comparison
    (t₀ : ℝ) (t₁ : WithTop ℝ) (ht₁ : (t₀ : WithTop ℝ) < t₁)
    (F G Φ Y : ℝ → ℝ) (hF : ContinuousOn F (timeInterval t₀ t₁))
    (hΦ : ContDiffOn ℝ 2 Φ (timeInterval t₀ t₁))
    (hΦpos : ∀ t ∈ timeInterval t₀ t₁, 0 < Φ t)
    (hY : IsLinearODESolutionOn (timeInterval t₀ t₁) F G Y)
    (hY₀ : Y t₀ = Φ t₀)
    (hY₁ : derivWithin Y (timeInterval t₀ t₁) t₀ =
      derivWithin Φ (timeInterval t₀ t₁) t₀)
    (hbound : ∀ t ∈ timeInterval t₀ t₁,
      G t ≤ -derivWithin (derivWithin Φ (timeInterval t₀ t₁)) (timeInterval t₀ t₁) t /
        Φ t - (derivWithin Φ (timeInterval t₀ t₁) t / Φ t) * F t) :
    ∀ t ∈ timeInterval t₀ t₁, Φ t ≤ Y t ∧ 0 < Φ t := by
  intro t ht
  have hsub : Set.Icc t₀ t ⊆ timeInterval t₀ t₁ := by
    intro s hs
    exact ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) ht.2⟩
  have hleft : t₀ ∈ timeInterval t₀ t₁ := ⟨le_rfl, ht₁⟩
  have hYnn : ∀ s ∈ Set.Icc t₀ t, 0 ≤ Y s := by
    by_contra h
    push Not at h
    obtain ⟨s, hs, hneg⟩ := h
    let S := Set.Icc t₀ t ∩ Y ⁻¹' Set.Iic 0
    have hSc : IsClosed S := (hY.1.continuousOn.mono hsub).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
    have hSk : IsCompact S := isCompact_Icc.of_isClosed_subset hSc Set.inter_subset_left
    obtain ⟨c, hc, hleast⟩ := hSk.exists_isLeast ⟨s, hs, hneg.le⟩
    have hsubc : Set.Icc t₀ c ⊆ Set.Icc t₀ t :=
      Set.Icc_subset_Icc_right hc.1.2
    obtain ⟨d, hd, hdzero⟩ := intermediate_value_Icc' hc.1.1
      (hY.1.continuousOn.mono (hsubc.trans hsub))
      (show (0 : ℝ) ∈ Set.Icc (Y c) (Y t₀) from
        ⟨hc.2, by rw [hY₀]; exact (hΦpos t₀ hleft).le⟩)
    have hdc : d = c := le_antisymm hd.2
      (hleast ⟨hsubc hd, by change Y d ≤ 0; rw [hdzero]⟩)
    have hczero : Y c = 0 := hdc ▸ hdzero
    have hnnc : ∀ r ∈ Set.Icc t₀ c, 0 ≤ Y r := by
      intro r hr
      rcases lt_or_eq_of_le hr.2 with hrc | rfl
      · by_contra hnegative
        have hcr := hleast ⟨hsubc hr, le_of_lt (lt_of_not_ge hnegative)⟩
        exact (not_le_of_gt hrc) hcr
      · exact hczero.ge
    have hcomp := comparison_of_nonnegative (timeInterval t₀ t₁)
      (interval_uniqueDiff t₀ t₁) t₀ c hc.1.1 (hsubc.trans hsub)
      F G Φ Y hF hΦ hΦpos hY hY₀ hY₁ hbound hnnc
    rw [hczero] at hcomp
    exact (not_le_of_gt (hΦpos c (hsub hc.1))) hcomp
  exact ⟨comparison_of_nonnegative (timeInterval t₀ t₁) (interval_uniqueDiff t₀ t₁)
    t₀ t ht.1 hsub F G Φ Y hF hΦ hΦpos hY hY₀ hY₁ hbound hYnn, hΦpos t ht⟩

private lemma interval_right (a : ℝ) (b : WithTop ℝ) (t : ℝ)
    (ht : t ∈ timeInterval a b) : ∃ r ∈ timeInterval a b, t < r := by
  cases b with
  | top =>
    refine ⟨t + 1, ⟨?_, by simp⟩, by linarith⟩
    linarith [ht.1]
  | coe b =>
    have htb : t < b := WithTop.coe_lt_coe.mp ht.2
    refine ⟨(t + b) / 2, ⟨?_, WithTop.coe_lt_coe.mpr ?_⟩, ?_⟩ <;> linarith [ht.1]

private lemma linear_solution_on
    (a : ℝ) (b : WithTop ℝ) (hab : (a : WithTop ℝ) < b)
    (A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hA : ContinuousOn A (timeInterval a b)) (x₀ : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, x a = x₀ ∧
      ∀ t ∈ timeInterval a b, HasDerivWithinAt x (A t (x t)) (timeInterval a b) t := by
  classical
  let J := {r : ℝ // r ∈ timeInterval a b ∧ a < r}
  let Ac (r : J) : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    fun t => A (Set.projIcc a r r.property.2.le t)
  have hAc (r : J) : Continuous (Ac r) := by
    apply hA.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    intro t
    have hp := (Set.projIcc a r r.property.2.le t).property
    exact ⟨hp.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hp.2) r.property.1.2⟩
  have hex (r : J) := (ODE.existsUnique_hasDerivAt_eq_continuousLinearMap
    (Ac r) a x₀ (hAc r)).exists
  let sol (r : J) : ℝ → ℝ × ℝ := Classical.choose (hex r)
  have hsol (r : J) : sol r a = x₀ ∧ ∀ t, HasDerivAt (sol r) (Ac r t (sol r t)) t :=
    Classical.choose_spec (hex r)
  have hagree (r q : J) (t : ℝ) (ht : t ∈ timeInterval a b)
      (htr : t ≤ r) (htq : t ≤ q) : sol r t = sol q t := by
    have hsub : Set.Icc a t ⊆ timeInterval a b := by
      intro s hs
      exact ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) ht.2⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono hsub)
    let K : NNReal := ⟨max C 0, le_max_right _ _⟩
    have hlip : ∀ s ∈ Set.Ico a t, LipschitzOnWith K (fun z => A s z) Set.univ := by
      intro s hs
      apply ((A s).lipschitzWith.weaken ?_).lipschitzOnWith
      change ‖A s‖ ≤ max C 0
      exact (hC s (Set.Ico_subset_Icc_self hs)).trans (le_max_left _ _)
    have hd (r : J) (htr : t ≤ r) (s : ℝ) (hs : s ∈ Set.Ico a t) :
        HasDerivWithinAt (sol r) (A s (sol r s)) (Set.Ici s) s := by
      have hp : s ∈ Set.Icc a (r : ℝ) := ⟨hs.1, hs.2.le.trans htr⟩
      simpa only [Ac, Set.projIcc_of_mem _ hp] using (hsol r).2 s |>.hasDerivWithinAt
    exact ODE_solution_unique_of_mem_Icc_right (v := fun s z => A s z)
      (s := fun _ => Set.univ) hlip
      (fun s _ => ((hsol r).2 s).continuousAt.continuousWithinAt) (hd r htr)
      (fun _ _ => Set.mem_univ _)
      (fun s _ => ((hsol q).2 s).continuousAt.continuousWithinAt) (hd q htq)
      (fun _ _ => Set.mem_univ _) ((hsol r).1.trans (hsol q).1.symm)
      ⟨ht.1, le_rfl⟩
  let right (t : ℝ) (ht : t ∈ timeInterval a b) : J :=
    ⟨Classical.choose (interval_right a b t ht),
      (Classical.choose_spec (interval_right a b t ht)).1,
      lt_of_le_of_lt ht.1 (Classical.choose_spec (interval_right a b t ht)).2⟩
  have hright (t : ℝ) (ht : t ∈ timeInterval a b) : t < right t ht :=
    (Classical.choose_spec (interval_right a b t ht)).2
  let x : ℝ → ℝ × ℝ := fun t => if ht : t ∈ timeInterval a b then sol (right t ht) t else x₀
  refine ⟨x, ?_, ?_⟩
  · have ha : a ∈ timeInterval a b := ⟨le_rfl, hab⟩
    simpa only [x, dite_eq_left ha] using (hsol (right a ha)).1
  · intro t ht
    let r := right t ht
    have heq : x =ᶠ[nhdsWithin t (timeInterval a b)] sol r := by
      have hevent : ∀ᶠ u in nhdsWithin t (timeInterval a b), u < (r : ℝ) :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (show ∀ᶠ u in nhds t, u < (r : ℝ) from Iio_mem_nhds (hright t ht))
      filter_upwards [self_mem_nhdsWithin, hevent] with u hu hur
      simp only [x, dite_eq_left hu]
      exact hagree (right u hu) r u hu (hright u hu).le hur.le
    have hp : t ∈ Set.Icc a (r : ℝ) := ⟨ht.1, (hright t ht).le⟩
    have hd := (hsol r).2 t
    simp only [Ac, Set.projIcc_of_mem _ hp] at hd
    have hxt : x t = sol r t := by simp only [x, dite_eq_left ht, r]
    rw [hxt]
    exact hd.hasDerivWithinAt.congr_of_eventuallyEq heq hxt

private lemma solution_exists
    (a : ℝ) (b : WithTop ℝ) (hab : (a : WithTop ℝ) < b)
    (F G : ℝ → ℝ) (hF : ContinuousOn F (timeInterval a b))
    (hG : ContinuousOn G (timeInterval a b)) (y₀ p₀ : ℝ) :
    ∃ Y : ℝ → ℝ, IsLinearODESolutionOn (timeInterval a b) F G Y ∧
      Y a = y₀ ∧ derivWithin Y (timeInterval a b) a = p₀ := by
  let L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1, 0)
  let L₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (0, 1)
  let L₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (0, 1)
  let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t => L₀ - G t • L₁ - F t • L₂
  have hA : ContinuousOn A (timeInterval a b) :=
    (continuousOn_const.sub (hG.smul continuousOn_const)).sub (hF.smul continuousOn_const)
  have hAeq (t : ℝ) (z : ℝ × ℝ) : A t z = (z.2, -F t * z.2 - G t * z.1) := by
    simp [A, L₀, L₁, L₂]
    ring
  obtain ⟨x, hx₀, hx⟩ := linear_solution_on a b hab A hA (y₀, p₀)
  let Y : ℝ → ℝ := fun t => (x t).1
  let P : ℝ → ℝ := fun t => (x t).2
  have hdY : ∀ t ∈ timeInterval a b, HasDerivWithinAt Y (P t) (timeInterval a b) t := by
    intro t ht
    simpa [hAeq, Y, P, Function.comp_def] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  have hdP : ∀ t ∈ timeInterval a b,
      HasDerivWithinAt P (-F t * P t - G t * Y t) (timeInterval a b) t := by
    intro t ht
    simpa [hAeq, Y, P, Function.comp_def] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  have hI := interval_uniqueDiff a b
  have hYeq : Set.EqOn (derivWithin Y (timeInterval a b)) P (timeInterval a b) :=
    fun t ht => (hdY t ht).derivWithin (hI t ht)
  have hPeq : Set.EqOn (derivWithin P (timeInterval a b))
      (fun t => -F t * P t - G t * Y t) (timeInterval a b) :=
    fun t ht => (hdP t ht).derivWithin (hI t ht)
  have hYc : ContinuousOn Y (timeInterval a b) :=
    fun t ht => (hdY t ht).continuousWithinAt
  have hPc : ContinuousOn P (timeInterval a b) :=
    fun t ht => (hdP t ht).continuousWithinAt
  have hPcd : ContDiffOn ℝ 1 P (timeInterval a b) := by
    apply (contDiffOn_one_iff_derivWithin hI).2
    refine ⟨fun t ht => (hdP t ht).differentiableWithinAt, ?_⟩
    exact ((hF.neg.mul hPc).sub (hG.mul hYc)).congr hPeq
  have hYcd : ContDiffOn ℝ 2 Y (timeInterval a b) := by
    change ContDiffOn ℝ (1 + 1) Y (timeInterval a b)
    apply (contDiffOn_succ_iff_derivWithin hI).2
    refine ⟨fun t ht => (hdY t ht).differentiableWithinAt, ?_, hPcd.congr hYeq⟩
    norm_num
  refine ⟨Y, ⟨hYcd, ?_⟩, congrArg Prod.fst hx₀, ?_⟩
  · intro t ht
    rw [derivWithin_congr hYeq (hYeq ht), hPeq ht, hYeq ht]
    ring
  · rw [hYeq ⟨le_rfl, hab⟩]
    exact congrArg Prod.snd hx₀

/-- **Riccati comparison and its fixed-rate exponential corollary.**
On `I = [t₀, t₁)`, where `0 ≤ t₀ < t₁ ≤ ∞`, let `F` and `G` be continuous.
For a positive interval-relative `C²` function `Φ`, the bound
`G ≤ -Φ'' / Φ - (Φ' / Φ) F` implies existence of a solution with initial data
`Y(t₀) = Φ(t₀)` and `Y'(t₀) = Φ'(t₀)`; every solution with these data satisfies `Y ≥ Φ > 0`.
For a positive interval-relative `C²` function `μ` and a fixed `δ > 0`, the bound
`G ≤ -μ'' / μ - (μ' / μ + δ) F - 2 δ (μ' / μ) - δ²` implies existence of a solution
satisfying both `Y ≥ μ exp(δ t)` and `Y / μ ≥ exp(δ t)` on `I`.
All derivatives are within `I`; no regularity outside `I` is assumed.

Source: R. A. Van Gorder, V. Klika and A. L. Krause,
*Turing conditions for pattern forming systems on evolving manifolds*, J. Math. Biol. (2021),
Section 3.1, Theorem 3.1 and its corollary (preprint numbering),
https://doi.org/10.1007/s00285-021-01552-y; https://arxiv.org/abs/1904.09683.
The exponential corollary fixes a positive rate rather than taking the preprint's limit. -/
public theorem riccati_comparison_and_exponential_growth
    (t₀ : ℝ) (t₁ : WithTop ℝ) (ht₀ : 0 ≤ t₀) (ht₁ : (t₀ : WithTop ℝ) < t₁)
    (F G : ℝ → ℝ) (hF : ContinuousOn F (timeInterval t₀ t₁))
    (hG : ContinuousOn G (timeInterval t₀ t₁)) :
    let I := timeInterval t₀ t₁
    (∀ (Φ : ℝ → ℝ) (hΦ : ContDiffOn ℝ 2 Φ I) (hΦpos : ∀ t ∈ I, 0 < Φ t)
        (hbound : ∀ t ∈ I,
          G t ≤ -derivWithin (derivWithin Φ I) I t / Φ t -
            (derivWithin Φ I t / Φ t) * F t),
      (∃ Y : ℝ → ℝ, IsLinearODESolutionOn I F G Y ∧ Y t₀ = Φ t₀ ∧
        derivWithin Y I t₀ = derivWithin Φ I t₀) ∧
      ∀ (Y : ℝ → ℝ) (hY : IsLinearODESolutionOn I F G Y) (hY₀ : Y t₀ = Φ t₀)
        (hY₁ : derivWithin Y I t₀ = derivWithin Φ I t₀),
        ∀ t ∈ I, Φ t ≤ Y t ∧ 0 < Φ t) ∧
    (∀ (μ : ℝ → ℝ) (δ : ℝ) (hμ : ContDiffOn ℝ 2 μ I) (hμpos : ∀ t ∈ I, 0 < μ t)
        (hδ : 0 < δ) (hbound : ∀ t ∈ I,
          G t ≤ -derivWithin (derivWithin μ I) I t / μ t -
            (derivWithin μ I t / μ t + δ) * F t -
            2 * δ * (derivWithin μ I t / μ t) - δ ^ 2),
      ∃ Y : ℝ → ℝ, IsLinearODESolutionOn I F G Y ∧
        ∀ t ∈ I, μ t * Real.exp (δ * t) ≤ Y t ∧ Real.exp (δ * t) ≤ Y t / μ t)
    := by
  constructor
  · intro Φ hΦ hΦpos hbound
    refine ⟨solution_exists t₀ t₁ ht₁ F G hF hG (Φ t₀)
      (derivWithin Φ (timeInterval t₀ t₁) t₀), ?_⟩
    intro Y hY hY₀ hY₁
    exact comparison t₀ t₁ ht₁ F G Φ Y hF hΦ hΦpos hY hY₀ hY₁ hbound
  · intro μ δ hμ hμpos hδ hbound
    let Φ : ℝ → ℝ := fun t => μ t * Real.exp (δ * t)
    have hΦ : ContDiffOn ℝ 2 Φ (timeInterval t₀ t₁) :=
      hμ.mul ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn)
    have hΦpos : ∀ t ∈ timeInterval t₀ t₁, 0 < Φ t := by
      intro t ht
      exact mul_pos (hμpos t ht) (zero_lt_one.trans_le
        (Real.one_le_exp (mul_nonneg hδ.le (ht₀.trans ht.1))))
    obtain ⟨Y, hY, hY₀, hY₁⟩ := solution_exists t₀ t₁ ht₁ F G hF hG
      (Φ t₀) (derivWithin Φ (timeInterval t₀ t₁) t₀)
    have hcomp := comparison t₀ t₁ ht₁ F G Φ Y hF hΦ hΦpos hY hY₀ hY₁
      (exponential_bound _ (interval_uniqueDiff t₀ t₁) F G μ hμ hμpos δ hbound)
    refine ⟨Y, hY, fun t ht => ?_⟩
    have hle := (hcomp t ht).1
    refine ⟨hle, (le_div_iff₀ (hμpos t ht)).2 ?_⟩
    simpa only [mul_comm] using hle

end WantedExt.Biology.RiccatiComparisonWanted
