/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Liouville theorem for the `(p, q)` Laplacian

A positive `C¹` weak supersolution of `-Δₚu - Δ_qu ≥ uˢ |∇u|ᵐ` on `ℝ^N` is constant
in the subcritical range. The weak inequality is tested against every nonnegative
compactly supported `C¹` function using Lebesgue volume.

This proof is copied from this repository's formalization of Bhakta, Biswas, and Filippucci's
paper *Liouville properties for differential inequalities with (p, q) Laplacian operator*
(arXiv:2510.13576v2), Theorem 1.9.
See `FormalizedPapers/Analysis/BhaktaBiswasFilippucci2025/PQLaplacianLiouville/Main.lean`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace EuclideanSpace

private def flux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) (v : E) : E := ‖v‖ ^ (p - 2) • v

private lemma gradient_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) : Continuous (gradient u) := by
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((contDiff_one_iff_fderiv.mp hu).2)

private lemma flux_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p : ℝ} (hp : 1 < p) :
    Continuous (flux (E := E) p) := by
  have heq : flux (E := E) p = fun x => p⁻¹ • gradient (fun y : E => ‖y‖ ^ p) x := by
    funext x
    rw [gradient, fderiv_norm_rpow x hp]
    simp only [map_smul]
    have hdual : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ x) = x := by
      apply (InnerProductSpace.toDual ℝ E).injective
      simp
      rfl
    rw [hdual, smul_smul]
    unfold flux
    congr 1
    field_simp
  rw [heq]
  exact (gradient_continuous (contDiff_norm_rpow hp)).const_smul _

private lemma flux_mono {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 1 < p) (a b : E) :
    0 ≤ inner ℝ (flux p a - flux p b) (a - b) := by
  by_cases ha : a = 0
  · subst a
    simpa [flux, inner_smul_left] using by positivity
  by_cases hb : b = 0
  · subst b
    simpa [flux, inner_smul_left] using by positivity
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have heqa : ‖a‖ ^ (p - 2) * ‖a‖ = ‖a‖ ^ (p - 1) := by
    rw [← Real.rpow_add_one hna.ne']
    congr 1
    ring
  have heqb : ‖b‖ ^ (p - 2) * ‖b‖ = ‖b‖ ^ (p - 1) := by
    rw [← Real.rpow_add_one hnb.ne']
    congr 1
    ring
  have hprod : 0 ≤ (‖a‖ ^ (p - 1) - ‖b‖ ^ (p - 1)) * (‖a‖ - ‖b‖) := by
    rcases le_total ‖a‖ ‖b‖ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg _) h (by linarith)))
        (sub_nonpos.mpr h)
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg _) h (by linarith)))
        (sub_nonneg.mpr h)
  have hab := real_inner_le_norm a b
  have hpa : 0 ≤ ‖a‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
  have hpb : 0 ≤ ‖b‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
  have h1 := mul_le_mul_of_nonneg_left hab hpa
  have h2 := mul_le_mul_of_nonneg_left hab hpb
  simp only [flux, inner_sub_left, inner_sub_right, inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm b a, RCLike.conj_to_real] at *
  nlinarith [mul_nonneg hpa (sq_nonneg ‖a‖), mul_nonneg hpb (sq_nonneg ‖b‖)]

private lemma gradient_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u v : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradient (fun y => u y - v y) x = gradient u x - gradient v x := by
  simp [gradient, fderiv_fun_sub hu hv]

private lemma compact_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E → ℝ}
    (hv : HasCompactSupport v) : HasCompactSupport (gradient v) := by
  exact (hv.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ E).symm)

private lemma inner_grad_integrable {N : ℕ}
    {A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hA : Continuous A) (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    Integrable (fun x => inner ℝ (A x) (gradient v x)) := by
  apply (hA.inner (gradient_continuous hv)).integrable_of_hasCompactSupport
  apply (compact_gradient hc).mono
  intro x hx
  contrapose hx
  simp only [Function.mem_support, not_not] at hx ⊢
  rw [hx, inner_zero_right]

private def divField {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i, inner ℝ (fderiv ℝ A x (EuclideanSpace.basisFun (Fin N) ℝ i))
    (EuclideanSpace.basisFun (Fin N) ℝ i)

private lemma compact_mul_continuous {E : Type*} [TopologicalSpace E]
    {f g : E → ℝ} (hg : Continuous g)
    (hf : ∀ x ∈ tsupport g, ContinuousAt f x) :
    Continuous (fun x => f x * g x) := by
  apply continuous_of_tsupport
  intro x hx
  exact (hf x (tsupport_mul_subset_right hx)).mul hg.continuousAt

private lemma integral_inner_gradient {N : ℕ}
    {A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (hA : ∀ x ∈ tsupport v, ContDiffAt ℝ 1 A x) :
    (∫ x, inner ℝ (A x) (gradient v x)) =
      -∫ x, divField A x * v x := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hcont i : ∀ x ∈ tsupport v,
      ContinuousAt (fun x => fderiv ℝ (fun y => inner ℝ (A y) (b i)) x (b i)) x := by
    intro x hx
    exact ((hA x hx).inner ℝ contDiffAt_const).continuousAt_fderiv one_ne_zero |>.clm_apply
      continuousAt_const
  have hi₁ i : Integrable (fun x =>
      fderiv ℝ (fun y => inner ℝ (A y) (b i)) x (b i) * v x) :=
    (compact_mul_continuous hv.continuous (hcont i)).integrable_of_hasCompactSupport
      hc.mul_left
  have hi₂ i : Integrable (fun x => inner ℝ (A x) (b i) * fderiv ℝ v x (b i)) := by
    apply (compact_mul_continuous
      ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const) ?_).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (b i)).mul_left
    intro x hx
    exact ((hA x (tsupport_fderiv_apply_subset ℝ (b i) hx)).continuousAt).inner
      continuousAt_const
  have hi₃ i : Integrable (fun x => inner ℝ (A x) (b i) * v x) :=
    (compact_mul_continuous hv.continuous (fun x hx =>
      (hA x hx).continuousAt.inner continuousAt_const)).integrable_of_hasCompactSupport
      hc.mul_left
  have hid i := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi₁ i) (hi₂ i) (hi₃ i)
    (fun x hx => ((hA x hx).differentiableAt one_ne_zero).inner ℝ (differentiableAt_const _))
    (fun x _ => hv.differentiable one_ne_zero x)
  have hid' : (fun x => divField A x * v x) = fun x =>
      ∑ i, fderiv ℝ (fun y => inner ℝ (A y) (b i)) x (b i) * v x := by
    funext x
    by_cases hx : x ∈ tsupport v
    · unfold divField
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [(((hA x hx).differentiableAt one_ne_zero).hasFDerivAt.inner ℝ
        (hasFDerivAt_const (b i) x)).fderiv]
      simp [b]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [hid']
  have heq : (fun x => inner ℝ (A x) (gradient v x)) = fun x =>
      ∑ i, inner ℝ (A x) (b i) * fderiv ℝ v x (b i) := by
    funext x
    rw [← b.sum_inner_mul_inner (A x) (gradient v x)]
    simp [inner_gradient_right]
  rw [heq, integral_finsetSum _ (fun i _ => hi₂ i),
    integral_finsetSum _ (fun i _ => hi₁ i)]
  simp only [hid, Finset.sum_neg_distrib]

private lemma flux_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (flux (E := E) p) x := by
  apply ContDiffAt.smul _ contDiffAt_id
  exact (contDiffAt_norm ℝ hx).rpow_const_of_ne (by simpa using hx)

private lemma gradient_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 1 (gradient u) x := by
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
    (hu.fderiv_right (by norm_num))

private lemma div_continuousAt {N : ℕ}
    {A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} (hA : ContDiffAt ℝ 1 A x) :
    ContinuousAt (divField A) x := by
  apply tendsto_finsetSum
  intro i _
  exact ((hA.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).inner
    continuousAt_const

private lemma gradient_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} {f : ℝ → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hf : DifferentiableAt ℝ f (u x)) :
    gradient (fun y => f (u y)) x = deriv f (u x) • gradient u x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [map_smul, toDual_gradient]
  exact (hf.hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt).fderiv

private lemma div_add {N : ℕ}
    {A B : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    divField (fun y => A y + B y) x = divField A x + divField B x := by
  simp [divField, fderiv_fun_add hA hB, inner_add_left, Finset.sum_add_distrib]

private def WeakAbove {N : ℕ} (p q : ℝ)
    (u g : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      (∫ x, g x * φ x) ≤
        (∫ x, inner ℝ (flux p (gradient u x) + flux q (gradient u x)) (gradient φ x))

private lemma weak_comparison {N : ℕ} {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q)
    {u g v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 1 u) (hg : Continuous g) (hv : ContDiff ℝ 1 v)
    (hw : WeakAbove p q u g)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    (hout : ∀ x ∉ K, v x ≤ u x)
    (hA : ∀ x ∈ K, u x ≤ v x →
      ContDiffAt ℝ 1 (fun y => flux p (gradient v y) + flux q (gradient v y)) x)
    (hgap : ∀ x, u x < v x →
      0 < g x + divField (fun y => flux p (gradient v y) + flux q (gradient v y)) x) :
    ∀ x, v x ≤ u x := by
  let t : EuclideanSpace ℝ (Fin N) → ℝ := fun x => expNegInvGlue (v x - u x)
  let A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x => flux p (gradient v x) + flux q (gradient v x)
  let U : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x => flux p (gradient u x) + flux q (gradient u x)
  have ht : ContDiff ℝ 1 t := expNegInvGlue.contDiff.comp (hv.sub hu)
  have hts : Function.support t ⊆ K := by
    intro x hx
    by_contra h
    exact hx (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (hout x h)))
  have htc : HasCompactSupport t :=
    HasCompactSupport.of_support_subset_isCompact hK hts
  have htsK : tsupport t ⊆ K := closure_minimal hts hK.isClosed
  have htsle : ∀ x ∈ tsupport t, u x ≤ v x := by
    apply closure_minimal _ (isClosed_le hu.continuous hv.continuous)
    intro x hx
    exact le_of_lt (sub_pos.mp (lt_of_not_ge (fun h =>
      hx (expNegInvGlue.zero_of_nonpos h))))
  have hAc : ∀ x ∈ tsupport t, ContDiffAt ℝ 1 A x :=
    fun x hx => hA x (htsK hx) (htsle x hx)
  have hcA : Continuous A :=
    ((flux_continuous hp).comp (gradient_continuous hv)).add
      ((flux_continuous hq).comp (gradient_continuous hv))
  have hcU : Continuous U :=
    ((flux_continuous hp).comp (gradient_continuous hu)).add
      ((flux_continuous hq).comp (gradient_continuous hu))
  have hti : Integrable (fun x => g x * t x) :=
    (hg.mul ht.continuous).integrable_of_hasCompactSupport htc.mul_left
  have hdi : Integrable (fun x => divField A x * t x) :=
    (compact_mul_continuous ht.continuous (fun x hx =>
      div_continuousAt (hAc x hx))).integrable_of_hasCompactSupport htc.mul_left
  have hgrad x : gradient t x = deriv expNegInvGlue (v x - u x) •
      (gradient v x - gradient u x) := by
    change gradient (fun y => expNegInvGlue (v y - u y)) x = _
    rw [gradient_comp (u := fun y => v y - u y) ((hv.differentiable one_ne_zero x).sub
      (hu.differentiable one_ne_zero x))
      (expNegInvGlue.contDiff.differentiable one_ne_zero _)]
    rw [gradient_sub (hv.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x)]
  have hsign x : inner ℝ (U x - A x) (gradient t x) ≤ 0 := by
    rw [hgrad, inner_smul_right]
    have h1 := flux_mono hp (gradient u x) (gradient v x)
    have h2 := flux_mono hq (gradient u x) (gradient v x)
    have heq : inner ℝ (U x - A x) (gradient v x - gradient u x) =
        -(inner ℝ (flux p (gradient u x) - flux p (gradient v x))
          (gradient u x - gradient v x) +
        inner ℝ (flux q (gradient u x) - flux q (gradient v x))
          (gradient u x - gradient v x)) := by
      dsimp [U, A]
      simp only [inner_sub_left, inner_add_left, inner_sub_right]
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos expNegInvGlue.monotone.deriv_nonneg
      (neg_nonpos.mpr (add_nonneg h1 h2))
  have hineq := hw t ht htc (fun x => expNegInvGlue.nonneg _)
  have hibp := integral_inner_gradient ht htc hAc
  have hzero : (∫ x, (g x + divField A x) * t x) ≤ 0 := by
    have hmon := integral_mono (inner_grad_integrable hcU ht htc)
      (inner_grad_integrable hcA ht htc) (fun x => ?_)
    · rw [show (fun x => (g x + divField A x) * t x) =
        (fun x => g x * t x + divField A x * t x) by funext x; ring,
        integral_add hti hdi]
      change (∫ x, g x * t x) ≤ ∫ x, inner ℝ (U x) (gradient t x) at hineq
      linarith
    · have := hsign x
      simpa only [inner_sub_left, sub_nonpos] using this
  intro z
  by_contra hz
  have hz' : u z < v z := lt_of_not_ge hz
  have hpos : 0 < ∫ x, (g x + divField A x) * t x := by
    apply integral_pos_of_integrable_nonneg_ne_zero
      (compact_mul_continuous ht.continuous (fun x hx =>
        hg.continuousAt.add (div_continuousAt (hAc x hx))))
      ((compact_mul_continuous ht.continuous (fun x hx =>
        hg.continuousAt.add (div_continuousAt (hAc x hx)))).integrable_of_hasCompactSupport
          htc.mul_left)
    · intro x
      change 0 ≤ (g x + divField A x) * t x
      by_cases hx : u x < v x
      · exact mul_nonneg (hgap x hx).le (expNegInvGlue.nonneg _)
      · rw [show t x = 0 from expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]
    · exact (mul_pos (hgap z hz') (expNegInvGlue.pos_of_pos (sub_pos.mpr hz'))).ne'
  exact (not_lt_of_ge hzero) hpos

private lemma gradient_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E → ℝ) (c : ℝ) :
    gradient (fun x => u x + c) = gradient u := by
  funext x
  simp [gradient, fderiv_add_const]

private lemma gradient_sub_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E → ℝ) (c : ℝ) :
    gradient (fun x => u x - c) = gradient u := by
  funext x
  simp [gradient, fderiv_sub_const]

private lemma grad_norm_four {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a : E) :
    gradient (fun x : E => ‖x - a‖ ^ 4) = fun x => (4 * ‖x - a‖ ^ 2) • (x - a) := by
  funext x
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, map_smul]
  have hd := ((hasFDerivAt_id x).sub_const a).norm_sq.pow 2
  convert hd.fderiv using 1
  · congr 1
    funext y
    dsimp
    ring
  · ext y
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    ring

private lemma flat_grad_norm_four {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a : E) :
    HasFDerivAt (𝕜 := ℝ) (gradient (fun x : E => ‖x - a‖ ^ 4)) 0 a := by
  rw [grad_norm_four]
  convert ((((hasFDerivAt_id (𝕜 := ℝ) a).sub_const a).norm_sq.const_mul 4).smul
    ((hasFDerivAt_id (𝕜 := ℝ) a).sub_const a)) using 1 <;> simp
  rfl

private lemma pq_contDiffAt {N : ℕ} {p q : ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hv : ContDiffAt ℝ 2 v x) (hne : gradient v x ≠ 0) :
    ContDiffAt ℝ 1 (fun y => flux p (gradient v y) + flux q (gradient v y)) x :=
  ((flux_contDiffAt hne).comp x (gradient_contDiffAt hv)).add
    ((flux_contDiffAt hne).comp x (gradient_contDiffAt hv))

private lemma div_congr {N : ℕ}
    {A B : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} (h : A =ᶠ[𝓝 x] B) :
    divField A x = divField B x := by
  unfold divField
  rw [h.fderiv_eq]

private lemma contact_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u v : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hmin : IsLocalMin (fun y => u y - v y) x) : gradient u x = gradient v x := by
  apply sub_eq_zero.mp
  rw [← gradient_sub hu hv, gradient, hmin.fderiv_eq_zero, map_zero]

private lemma weak_touch {N : ℕ} {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q)
    {u g v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 1 u) (hg : Continuous g) (hv : ContDiff ℝ 2 v)
    (hw : WeakAbove p q u g) {z : EuclideanSpace ℝ (Fin N)}
    (hmin : IsLocalMin (fun y => u y - v y) z) (hne : gradient v z ≠ 0) :
    g z ≤ -divField (fun y => flux p (gradient v y) + flux q (gradient v y)) z := by
  let w := fun x => v x + (u z - v z) - ‖x - z‖ ^ 4
  have h4 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) => ‖x - z‖ ^ 4) := by
    convert (((contDiff_id.sub (contDiff_const (c := z))).norm_sq ℝ).pow 2) using 1
    funext x
    dsimp
    ring
  have hwd : ContDiff ℝ 2 w := (hv.add contDiff_const).sub h4
  have hgr : gradient w = fun x => gradient v x - gradient (fun y => ‖y - z‖ ^ 4) x := by
    funext x
    change gradient (fun y => (v y + (u z - v z)) - ‖y - z‖ ^ 4) x = _
    rw [gradient_sub (u := fun y => v y + (u z - v z))
      (v := fun y => ‖y - z‖ ^ 4)
      (((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
      one_ne_zero x).add (differentiableAt_const _))
      (h4.differentiable (by norm_num) x), gradient_add_const]
  have hgz : gradient w z = gradient v z := by rw [hgr, grad_norm_four]; simp
  have hder : fderiv ℝ (gradient w) z = fderiv ℝ (gradient v) z := by
    rw [hgr, fderiv_fun_sub ((gradient_contDiffAt (hv.contDiffAt)).differentiableAt one_ne_zero)
      (flat_grad_norm_four z).differentiableAt, (flat_grad_norm_four z).fderiv, sub_zero]
  have hdeq : divField (fun y => flux p (gradient w y) + flux q (gradient w y)) z =
      divField (fun y => flux p (gradient v y) + flux q (gradient v y)) z := by
    have hfw := (gradient_contDiffAt (x := z) hwd.contDiffAt).differentiableAt one_ne_zero
    have hfv := (gradient_contDiffAt (x := z) hv.contDiffAt).differentiableAt one_ne_zero
    have hpp : DifferentiableAt ℝ (flux (E := EuclideanSpace ℝ (Fin N)) p) (gradient v z) :=
      (flux_contDiffAt hne).differentiableAt one_ne_zero
    have hqq : DifferentiableAt ℝ (flux (E := EuclideanSpace ℝ (Fin N)) q) (gradient v z) :=
      (flux_contDiffAt hne).differentiableAt one_ne_zero
    unfold divField
    congr 1
    funext i
    simp only [fderiv_fun_add (f := fun y => flux p (gradient w y))
        (g := fun y => flux q (gradient w y))
        ((hgz.symm ▸ hpp).comp z hfw) ((hgz.symm ▸ hqq).comp z hfw),
      fderiv_fun_add (f := fun y => flux p (gradient v y))
        (g := fun y => flux q (gradient v y)) (hpp.comp z hfv) (hqq.comp z hfv)]
    change inner ℝ ((fderiv ℝ (flux p ∘ gradient w) z + fderiv ℝ (flux q ∘ gradient w) z) _)
      _ = inner ℝ ((fderiv ℝ (flux p ∘ gradient v) z + fderiv ℝ (flux q ∘ gradient v) z) _) _
    rw [fderiv_comp z (hgz.symm ▸ hpp) hfw, fderiv_comp z (hgz.symm ▸ hqq) hfw,
      fderiv_comp z hpp hfv, fderiv_comp z hqq hfv, hder, hgz]
  by_contra hbad
  have hpos : 0 < g z + divField (fun y => flux p (gradient w y) + flux q (gradient w y)) z := by
    rw [hdeq]
    linarith
  have hA := pq_contDiffAt (p := p) (q := q) hwd.contDiffAt (hgz ▸ hne)
  have hnz : gradient w z ≠ 0 := by simpa only [hgz] using hne
  have hnear : ∀ᶠ x in 𝓝 z, gradient w x ≠ 0 :=
    (gradient_continuous (hwd.of_le (by norm_num))).continuousAt.eventually_ne hnz
  have he : ∀ᶠ x in 𝓝 z,
      u z - v z ≤ u x - v x ∧ gradient w x ≠ 0 ∧
      0 < g x + divField (fun y => flux p (gradient w y) + flux q (gradient w y)) x := by
    filter_upwards [hmin, hnear,
      (hg.continuousAt.add (div_continuousAt hA)).eventually (Ioi_mem_nhds hpos)] with x h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  let b : ContDiffBump z := ⟨r / 2, r, by linarith, by linarith⟩
  let ε := (r / 3) ^ 4 / 2
  have heps : 0 < ε := by dsimp [ε]; positivity
  let V := fun x => u x + b x * (w x + ε - u x)
  have hV : ContDiff ℝ 1 V := hu.add (b.contDiff.mul
    (((hwd.of_le (by norm_num)).add contDiff_const).sub hu))
  have hVeq x (hx : dist x z < r / 2) : V =ᶠ[𝓝 x] (fun y => w y + ε) := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball hx] with y hy
    dsimp [V]
    change b y = 1 at hy
    rw [hy]
    ring
  have hVK x (hx : x ∈ Metric.closedBall z (r / 3)) : dist x z < r / 2 := by
    have := Metric.mem_closedBall.mp hx
    linarith
  have hout : ∀ x ∉ Metric.closedBall z (r / 3), V x ≤ u x := by
    intro x hx
    change u x + b x * (w x + ε - u x) ≤ u x
    by_cases hxr : dist x z < r
    · have hc := (hball hxr).1
      have hx' : r / 3 < ‖x - z‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hpow : (r / 3) ^ 4 ≤ ‖x - z‖ ^ 4 := pow_le_pow_left₀ (by linarith) hx'.le 4
      have he : w x + ε - u x ≤ 0 := by
        dsimp [w, ε]
        linarith [show 0 ≤ (r / 3) ^ 4 by positivity]
      simpa only [add_zero, zero_add, add_comm] using
        add_le_add_left (mul_nonpos_of_nonneg_of_nonpos b.nonneg he) (u x)
    · rw [b.zero_of_le_dist (le_of_not_gt hxr)]
      simp
  have hcmp := weak_comparison hp hq hu hg hV hw (isCompact_closedBall z (r / 3)) hout
    (fun x hx _ => ?_) (fun x hx => ?_) z
  · have hzval : V z = u z + ε := by
      dsimp [V, w]
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [b]; linarith))]
      simp
    rw [hzval] at hcmp
    linarith
  · have hxball : dist x z < r := lt_trans (hVK x hx) (by linarith)
    have hvx : V =ᶠ[𝓝 x] (fun y => w y + ε) := hVeq x (hVK x hx)
    have hge : gradient V =ᶠ[𝓝 x] gradient w := by
      simpa only [gradient_add_const] using hvx.gradient
    apply (pq_contDiffAt (p := p) (q := q) hwd.contDiffAt (hball hxball).2.1).congr_of_eventuallyEq
    exact hge.mono (fun y hy => by dsimp only; rw [hy])
  · have hxK : x ∈ Metric.closedBall z (r / 3) := by
      by_contra hxK
      exact (not_lt_of_ge (hout x hxK)) hx
    have hvx := hVeq x (hVK x hxK)
    have hge : gradient V =ᶠ[𝓝 x] gradient w := by
      simpa only [gradient_add_const] using hvx.gradient
    rw [div_congr (B := fun y => flux p (gradient w y) + flux q (gradient w y))
      (hge.mono (fun y hy => by dsimp only; rw [hy]))]
    exact (hball (lt_trans (hVK x hxK) (by linarith))).2.2

private lemma local_smooth_extension {N : ℕ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hv : ContDiffAt ℝ 2 v x) :
    ∃ w : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 2 w ∧ w =ᶠ[𝓝 x] v := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hv.eventually (by norm_num))
  let b : ContDiffBump x := ⟨r / 3, r / 2, by linarith, by linarith⟩
  refine ⟨fun y => b y * v y, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport b
    · have hdist : dist y x ≤ r / 2 := by
        simpa only [b.tsupport_eq, Metric.mem_closedBall, b] using hy
      exact b.contDiffAt.mul (hball (show dist y x < r by linarith))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change b z = 0 at hz
      simp [hz]
  · filter_upwards [b.eventuallyEq_one] with y hy
    change b y = 1 at hy
    simp [hy]

private lemma weak_touch_local {N : ℕ} {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q)
    {u g v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 1 u) (hg : Continuous g)
    (hw : WeakAbove p q u g) {z : EuclideanSpace ℝ (Fin N)}
    (hv : ContDiffAt ℝ 2 v z)
    (hmin : IsLocalMin (fun y => u y - v y) z) (hne : gradient v z ≠ 0) :
    g z ≤ -divField (fun y => flux p (gradient v y) + flux q (gradient v y)) z := by
  obtain ⟨w, hwd, heq⟩ := local_smooth_extension hv
  have heq' : (fun y => u y - v y) =ᶠ[𝓝 z] (fun y => u y - w y) := by
    filter_upwards [heq] with y hy
    rw [hy]
  have hminw := hmin.congr heq'
  have hne' : gradient w z ≠ 0 := by rw [heq.gradient_eq]; exact hne
  have h := weak_touch hp hq hu hg hwd hw hminw hne'
  rw [div_congr (B := fun y => flux p (gradient v y) + flux q (gradient v y))
    (heq.gradient.mono (fun y hy => by dsimp only; rw [hy]))] at h
  exact h

private lemma norm_rpow_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) (t : ℝ) :
    HasFDerivAt (fun y : E => ‖y‖ ^ t) ((t * ‖x‖ ^ (t - 2)) • innerSL ℝ x) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := t / 2) (Or.inl (pow_ne_zero 2 hn.ne'))
  convert h using 1
  · funext y
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    ring
  · rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    have he : (2 : ℝ) * (t / 2 - 1) = t - 2 := by ring
    norm_num only [Nat.cast_ofNat] at *
    rw [he]
    ring

private lemma radial_gradient {N : ℕ} {a x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ a) (c t : ℝ) :
    gradient (fun y => c * ‖y - a‖ ^ t) x = (c * t * ‖x - a‖ ^ (t - 2)) • (x - a) := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
  rw [toDual_gradient, map_smul]
  have hd := ((norm_rpow_deriv (sub_ne_zero.mpr hx) t).comp x
    ((hasFDerivAt_id x).sub_const a)).const_mul c
  have hd' : fderiv ℝ (fun y => c * ‖y - a‖ ^ t) x =
      (c * t * ‖x - a‖ ^ (t - 2)) • innerSL ℝ (x - a) := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id,
      smul_smul, mul_assoc] using hd.fderiv
  rw [hd']
  congr 1

private lemma radial_field_div {N : ℕ} {a x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ a) (c t : ℝ) :
    divField (fun y => (c * ‖y - a‖ ^ t) • (y - a)) x =
      c * ((N : ℝ) + t) * ‖x - a‖ ^ t := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hd := (((norm_rpow_deriv (sub_ne_zero.mpr hx) t).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a)).const_mul c).smul
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a)
  simp only [Function.comp_def, id_eq] at hd
  unfold divField
  change (∑ i, inner ℝ (fderiv ℝ
    ((fun y => c * ‖y - a‖ ^ t) • fun y => y - a) x (b i)) (b i)) = _
  rw [hd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_add_left,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    b.norm_eq_one, one_pow, mul_one, smul_eq_mul]
  have heq : (∑ i, (c * ‖x - a‖ ^ t + c * (t * ‖x - a‖ ^ (t - 2) * inner ℝ (x - a) (b i)) *
      inner ℝ (x - a) (b i))) =
      (N : ℝ) * (c * ‖x - a‖ ^ t) + c * t * ‖x - a‖ ^ (t - 2) * ‖x - a‖ ^ 2 := by
    rw [Finset.sum_add_distrib]
    have hsum : (∑ i, c * (t * ‖x - a‖ ^ (t - 2) * inner ℝ (x - a) (b i)) *
      inner ℝ (x - a) (b i)) =
      c * t * ‖x - a‖ ^ (t - 2) * ∑ i, inner ℝ (x - a) (b i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum, b.sum_sq_inner_left]
    simp
  rw [heq]
  have hp : ‖x - a‖ ^ (t - 2) * ‖x - a‖ ^ 2 = ‖x - a‖ ^ t := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]
    congr 1
    push_cast
    ring
  calc
    _ = (N : ℝ) * (c * ‖x - a‖ ^ t) + c * t *
        (‖x - a‖ ^ (t - 2) * ‖x - a‖ ^ 2) := by ring
    _ = _ := by rw [hp]; ring

private lemma radial_contDiffAt {N : ℕ} {a x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ a) (c t : ℝ) : ContDiffAt ℝ 2 (fun y => c * ‖y - a‖ ^ t) x := by
  exact contDiffAt_const.mul (((contDiffAt_id.sub contDiffAt_const).norm ℝ
    (sub_ne_zero.mpr hx)).rpow_const_of_ne (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))

private lemma radial_flux {N : ℕ} {a x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ a) {c t : ℝ} (_hct : c * t ≠ 0) (p : ℝ) :
    flux p (gradient (fun y => c * ‖y - a‖ ^ t) x) =
      (|c * t| ^ (p - 2) * (c * t) * ‖x - a‖ ^ ((t - 1) * (p - 1) - 1)) • (x - a) := by
  rw [radial_gradient hx]
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  unfold flux
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
    smul_smul, Real.mul_rpow (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hr.le _)) hr.le,
    Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le]
  congr 1
  calc
    _ = |c * t| ^ (p - 2) * (c * t) *
        ((‖x - a‖ ^ ((t - 2) * (p - 2)) * ‖x - a‖ ^ (p - 2)) * ‖x - a‖ ^ (t - 2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 2
      ring

private lemma radial_div {N : ℕ} {a x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ a) {c t : ℝ} (hct : c * t ≠ 0) (p : ℝ) :
    divField (fun y => flux p (gradient (fun z => c * ‖z - a‖ ^ t) y)) x =
      (|c * t| ^ (p - 2) * (c * t)) *
      ((N : ℝ) - 1 + (t - 1) * (p - 1)) * ‖x - a‖ ^ ((t - 1) * (p - 1) - 1) := by
  have hevent : ∀ᶠ y in 𝓝 x, y ≠ a := isOpen_ne.mem_nhds hx
  rw [div_congr (B := fun y =>
      (|c * t| ^ (p - 2) * (c * t) * ‖y - a‖ ^ ((t - 1) * (p - 1) - 1)) • (y - a))
    (hevent.mono (fun y hy => radial_flux hy hct p))]
  rw [radial_field_div hx]
  congr 2
  ring

private lemma exterior_compare {N : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {u g v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 1 u) (hg : Continuous g) (hw : WeakAbove p q u g)
    (a : EuclideanSpace ℝ (Fin N)) {R : ℝ} (_hR : 0 < R)
    (hv : ContinuousOn v {x | R ≤ ‖x - a‖})
    (hb : ∀ x, ‖x - a‖ = R → v x ≤ u x)
    (hinf : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin N)), v x ≤ u x)
    (hd : ∀ x, R < ‖x - a‖ → ContDiffAt ℝ 2 v x)
    (hne : ∀ x, R < ‖x - a‖ → gradient v x ≠ 0)
    (hstrict : ∀ x, R < ‖x - a‖ → gradient u x = gradient v x →
      -divField (fun y => flux p (gradient v y) + flux q (gradient v y)) x < g x) :
    ∀ x, R ≤ ‖x - a‖ → v x ≤ u x := by
  intro x hx
  by_contra hbad
  have hxneg : u x - v x < 0 := sub_neg.mpr (lt_of_not_ge hbad)
  have hclosed : IsClosed {y | R ≤ ‖y - a‖} := isClosed_le continuous_const (by fun_prop)
  obtain ⟨z, hz, hmin⟩ := (hu.continuous.continuousOn.sub hv).exists_isMinOn' hclosed hx
    ((hinf.filter_mono inf_le_left).mono (fun y hy => le_trans hxneg.le (sub_nonneg.mpr hy)))
  have hzneg : u z - v z < 0 := lt_of_le_of_lt (hmin hx) hxneg
  have hzgt : R < ‖z - a‖ := by
    rcases eq_or_lt_of_le (show R ≤ ‖z - a‖ from hz) with h | h
    · have := hb z h.symm
      linarith
    · exact h
  have hnhood : {y | R ≤ ‖y - a‖} ∈ 𝓝 z :=
    mem_of_superset ((isOpen_lt (continuous_const (y := R))
      (show Continuous (fun y : EuclideanSpace ℝ (Fin N) => ‖y - a‖) by fun_prop)).mem_nhds hzgt)
      (fun y hy => (show R < ‖y - a‖ from hy).le)
  have hlocal := hmin.isLocalMin hnhood
  have htouch := weak_touch_local hp hq hu hg hw (hd z hzgt) hlocal (hne z hzgt)
  have hgrad := contact_gradient (hu.differentiable one_ne_zero z)
    ((hd z hzgt).differentiableAt (by norm_num)) hlocal
  exact (not_lt_of_ge htouch) (hstrict z hzgt hgrad)

private lemma radial_ne_gradient {N : ℕ} {a x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ a) {c t : ℝ} (hct : c * t ≠ 0) :
    gradient (fun y => c * ‖y - a‖ ^ t) x ≠ 0 := by
  rw [radial_gradient hx]
  exact smul_ne_zero (mul_ne_zero hct (Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) _).ne') (sub_ne_zero.mpr hx)

private lemma radial_pq_div {N : ℕ} {a x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ a) {c t p q : ℝ} (hct : c * t ≠ 0) :
    divField (fun y => flux p (gradient (fun z => c * ‖z - a‖ ^ t) y) +
      flux q (gradient (fun z => c * ‖z - a‖ ^ t) y)) x =
      (|c * t| ^ (p - 2) * (c * t)) *
        ((N : ℝ) - 1 + (t - 1) * (p - 1)) * ‖x - a‖ ^ ((t - 1) * (p - 1) - 1) +
      (|c * t| ^ (q - 2) * (c * t)) *
        ((N : ℝ) - 1 + (t - 1) * (q - 1)) * ‖x - a‖ ^ ((t - 1) * (q - 1) - 1) := by
  have hd := gradient_contDiffAt (radial_contDiffAt hx c t)
  rw [div_add (A := fun y => flux p (gradient (fun z => c * ‖z - a‖ ^ t) y))
    (B := fun y => flux q (gradient (fun z => c * ‖z - a‖ ^ t) y))
    (((flux_contDiffAt (radial_ne_gradient hx hct)).comp x hd).differentiableAt one_ne_zero)
    (((flux_contDiffAt (radial_ne_gradient hx hct)).comp x hd).differentiableAt one_ne_zero),
    radial_div hx hct, radial_div hx hct]

private lemma lower_barrier {N : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {u g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 1 u) (hg : Continuous g) (hw : WeakAbove p q u g)
    (hu0 : ∀ x, 0 ≤ u x) (a : EuclideanSpace ℝ (Fin N))
    {R k θ : ℝ} (hR : 0 < R) (hk : 0 < k) (hθ : 0 < θ)
    (hb : ∀ x, ‖x - a‖ = R → k * R ^ (-θ) ≤ u x)
    (hstrict : ∀ x, R < ‖x - a‖ →
      gradient u x = gradient (fun y => k * ‖y - a‖ ^ (-θ)) x →
      -divField (fun y => flux p (gradient (fun z => k * ‖z - a‖ ^ (-θ)) y) +
        flux q (gradient (fun z => k * ‖z - a‖ ^ (-θ)) y)) x < g x) :
    ∀ x, R ≤ ‖x - a‖ → k * ‖x - a‖ ^ (-θ) ≤ u x := by
  have hct : k * (-θ) ≠ 0 := mul_ne_zero hk.ne' (neg_ne_zero.mpr hθ.ne')
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin N) => k * ‖x - a‖ ^ (-θ))
      (cocompact _) (𝓝 0) := by
    simpa only [mul_zero, dist_eq_norm, Function.comp_def] using
      ((tendsto_rpow_neg_atTop hθ).comp (tendsto_dist_right_cocompact_atTop a)).const_mul k
  have heps (ε : ℝ) (hε : 0 < ε) : ∀ x, R ≤ ‖x - a‖ → k * ‖x - a‖ ^ (-θ) - ε ≤ u x := by
    apply exterior_compare hp hq hu hg hw a hR
    · intro x hx
      have hxa : x ≠ a := by intro h; subst x; simpa using (lt_of_lt_of_le hR hx)
      exact ((radial_contDiffAt hxa k (-θ)).continuousAt.sub continuousAt_const).continuousWithinAt
    · intro x hx
      rw [hx]
      linarith [hb x hx]
    · filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with x hx
      exact le_trans (sub_nonpos.mpr hx.le) (hu0 x)
    · intro x hx
      have hxa : x ≠ a := by intro h; subst x; simpa using (lt_trans hR hx)
      exact (radial_contDiffAt hxa k (-θ)).sub contDiffAt_const
    · intro x hx
      rw [gradient_sub_const]
      apply radial_ne_gradient _ hct
      intro h
      subst x
      simpa using (lt_trans hR hx)
    · intro x hx heq
      simp only [gradient_sub_const] at heq ⊢
      exact hstrict x hx heq
  intro x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  linarith [heps ε hε x hx]

private lemma fundamental_exponent {N : ℕ} {p q : ℝ}
    (hq : 1 < q) (hpq : q < p) (hN : q < (N : ℝ)) :
    0 < ((N : ℝ) - q) / (q - 1) ∧
    (N : ℝ) - 1 + (-((N : ℝ) - q) / (q - 1) - 1) * (q - 1) = 0 ∧
    (N : ℝ) - 1 + (-((N : ℝ) - q) / (q - 1) - 1) * (p - 1) < 0 := by
  have hq0 : 0 < q - 1 := by linarith
  have hA : 0 < ((N : ℝ) - q) / (q - 1) := div_pos (by linarith) hq0
  have hEq : (N : ℝ) - 1 + (-((N : ℝ) - q) / (q - 1) - 1) * (q - 1) = 0 := by
    field_simp
    ring
  refine ⟨hA, hEq, ?_⟩
  rw [neg_div] at hEq ⊢
  nlinarith [mul_pos (show 0 < ((N : ℝ) - q) / (q - 1) + 1 by linarith)
    (sub_pos.mpr hpq)]

private lemma fundamental_lower {N : ℕ} {p q : ℝ}
    (hq : 1 < q) (hpq : q < p) (hN : q < (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u)
    (hw : WeakAbove p q u (fun _ => 0)) (hu0 : ∀ x, 0 ≤ u x)
    (a : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R)
    (hpositive : ∀ x ∈ Metric.closedBall a R, 0 < u x) :
    ∃ k : ℝ, 0 < k ∧ ∀ x, R ≤ ‖x - a‖ →
      k * ‖x - a‖ ^ (-(((N : ℝ) - q) / (q - 1))) ≤ u x := by
  obtain ⟨Apos, hqeq, hpneg⟩ := fundamental_exponent hq hpq hN
  let A := ((N : ℝ) - q) / (q - 1)
  obtain ⟨d, hd, hdu⟩ := (isCompact_closedBall a R).exists_forall_le'
    hu.continuous.continuousOn hpositive
  let k := d / R ^ (-A)
  have hk : 0 < k := div_pos hd (Real.rpow_pos_of_pos hR _)
  refine ⟨k, hk, lower_barrier (lt_trans hq hpq) hq hu continuous_const hw hu0 a hR hk Apos ?_ ?_⟩
  · intro x hx
    have := hdu x (by simp only [Metric.mem_closedBall, dist_eq_norm, hx, le_refl])
    have heq : k * R ^ (-A) = d := div_mul_cancel₀ d (Real.rpow_pos_of_pos hR _).ne'
    linarith
  · intro x hx _
    have hxa : x ≠ a := by intro h; subst x; simpa using (lt_trans hR hx)
    have hct : k * (-A) < 0 := mul_neg_of_pos_of_neg hk (neg_neg_of_pos Apos)
    rw [radial_pq_div hxa hct.ne]
    have hqeq' : (N : ℝ) - 1 + (-A - 1) * (q - 1) = 0 := by
      simpa only [A, neg_div] using hqeq
    have hpneg' : (N : ℝ) - 1 + (-A - 1) * (p - 1) < 0 := by
      simpa only [A, neg_div] using hpneg
    rw [hqeq', mul_zero, zero_mul, add_zero]
    have hr : 0 < ‖x - a‖ := lt_trans hR hx
    have hpr : 0 < |k * -A| ^ (p - 2) := Real.rpow_pos_of_pos (abs_pos.mpr hct.ne) _
    have hterm := mul_pos (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hpr hct) hpneg') (Real.rpow_pos_of_pos hr ((-A - 1) * (p - 1) - 1))
    linarith

private lemma radial_grad_norm {N : ℕ} {a x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ a) (c t : ℝ) :
    ‖gradient (fun y => c * ‖y - a‖ ^ t) x‖ = |c * t| * ‖x - a‖ ^ (t - 1) := by
  rw [radial_gradient hx, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [mul_assoc, ← Real.rpow_add_one (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]
  congr 2
  ring

private lemma radial_ratio_identity {r H p m t B : ℝ} (hr : 0 < r) (hH : 0 < H) :
    H ^ (p - 2) * H * |B| * r ^ ((t - 1) * (p - 1) - 1) =
    (H * r ^ (t - 1)) ^ m * H ^ (p - 1 - m) * |B| *
      r ^ ((t - 1) * (p - 1 - m) - 1) := by
  rw [Real.mul_rpow hH.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  have h1 : H ^ m * H ^ (p - 1 - m) = H ^ (p - 2) * H := by
    rw [← Real.rpow_add hH, ← Real.rpow_add_one hH.ne']
    congr 1
    ring
  have h2 : r ^ ((t - 1) * m) * r ^ ((t - 1) * (p - 1 - m) - 1) =
      r ^ ((t - 1) * (p - 1) - 1) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  calc
    _ = (H ^ m * H ^ (p - 1 - m)) * |B| *
        (r ^ ((t - 1) * m) * r ^ ((t - 1) * (p - 1 - m) - 1)) := by rw [h1, h2]
    _ = _ := by ring

private lemma radial_abs_bound {N : ℕ} {a x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ a) {c t p m : ℝ} (hc : c ≠ 0) (hc1 : |c| ≤ 1) (ht : t ≠ 0)
    (hpm : 0 ≤ p - 1 - m) :
    |divField (fun y => flux p (gradient (fun z => c * ‖z - a‖ ^ t) y)) x| ≤
      ‖gradient (fun z => c * ‖z - a‖ ^ t) x‖ ^ m *
        (|t| ^ (p - 1 - m) * |(N : ℝ) - 1 + (t - 1) * (p - 1)| *
          ‖x - a‖ ^ ((t - 1) * (p - 1 - m) - 1)) := by
  have hct := mul_ne_zero hc ht
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [radial_div hx hct, radial_grad_norm hx]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [radial_ratio_identity (m := m) hr (abs_pos.mpr hct)]
  have hh : |c * t| ^ (p - 1 - m) ≤ |t| ^ (p - 1 - m) := by
    apply Real.rpow_le_rpow (abs_nonneg _)
    · rw [abs_mul]
      nlinarith [abs_nonneg t]
    · exact hpm
  have hm : 0 ≤ (|c * t| * ‖x - a‖ ^ (t - 1)) ^ m :=
    Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hr.le _)) _
  have hB : 0 ≤ |(N : ℝ) - 1 + (t - 1) * (p - 1)| := abs_nonneg _
  have hpow : 0 ≤ ‖x - a‖ ^ ((t - 1) * (p - 1 - m) - 1) := Real.rpow_nonneg hr.le _
  calc
    _ ≤ (|c * t| * ‖x - a‖ ^ (t - 1)) ^ m * |t| ^ (p - 1 - m) *
        |(N : ℝ) - 1 + (t - 1) * (p - 1)| * ‖x - a‖ ^ ((t - 1) * (p - 1 - m) - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh hm) hB) hpow
    _ = _ := by ring

private lemma power_eventually_small {e C κ : ℝ} (he : e < 0) (hκ : 0 < κ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R ≤ r → C * r ^ e < κ := by
  have ht : Tendsto (fun r : ℝ => C * r ^ e) atTop (𝓝 0) := by
    simpa only [neg_neg, mul_zero] using (tendsto_rpow_neg_atTop (neg_pos.mpr he)).const_mul C
  obtain ⟨R, hR⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds hκ))
  refine ⟨max 1 R, le_max_left _ _, fun r hr => hR r ((le_max_right _ _).trans hr)⟩

private lemma radial_large {N : ℕ} {p q m t b κ : ℝ}
    (_hq : 1 < q) (hpq : q < p) (hm : m ≤ q - 1)
    (ht : t < 1) (ht0 : t ≠ 0) (hκ : 0 < κ)
    (he : (t - 1) * (q - 1 - m) - 1 + b < 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (c : ℝ), c ≠ 0 → |c| ≤ 1 →
      ∀ x : EuclideanSpace ℝ (Fin N), R ≤ ‖x‖ →
      -divField (fun y => flux p (gradient (fun z => c * ‖z‖ ^ t) y) +
        flux q (gradient (fun z => c * ‖z‖ ^ t) y)) x <
        κ * ‖x‖ ^ (-b) * ‖gradient (fun z => c * ‖z‖ ^ t) x‖ ^ m := by
  have hep : (t - 1) * (p - 1 - m) - 1 + b < 0 := by
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr ht) (sub_pos.mpr hpq)]
  obtain ⟨Rp, hRp, hP⟩ := power_eventually_small
    (C := |t| ^ (p - 1 - m) * |(N : ℝ) - 1 + (t - 1) * (p - 1)|) hep (half_pos hκ)
  obtain ⟨Rq, hRq, hQ⟩ := power_eventually_small
    (C := |t| ^ (q - 1 - m) * |(N : ℝ) - 1 + (t - 1) * (q - 1)|) he (half_pos hκ)
  refine ⟨max Rp Rq, hRp.trans (le_max_left _ _), ?_⟩
  intro c hc hc1 x hx
  have hpx : Rp ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hqx : Rq ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hnorm : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one (hRp.trans hpx)
  have hx0 : x ≠ 0 := norm_pos_iff.mp hnorm
  have hgp : 0 < ‖gradient (fun z : EuclideanSpace ℝ (Fin N) => c * ‖z‖ ^ t) x‖ ^ m := by
    apply Real.rpow_pos_of_pos
    apply norm_pos_iff.mpr
    simpa only [sub_zero] using radial_ne_gradient hx0 (mul_ne_zero hc ht0)
  have hbp := radial_abs_bound (a := 0) hx0 hc hc1 ht0 (p := p) (m := m) (by linarith)
  have hbq := radial_abs_bound (a := 0) hx0 hc hc1 ht0 (p := q) (m := m) (by linarith)
  simp only [sub_zero] at hbp hbq
  have hmul (r : ℝ) :
      |t| ^ (r - 1 - m) * |(N : ℝ) - 1 + (t - 1) * (r - 1)| *
        ‖x‖ ^ ((t - 1) * (r - 1 - m) - 1) =
      ‖x‖ ^ (-b) * (|t| ^ (r - 1 - m) * |(N : ℝ) - 1 + (t - 1) * (r - 1)| *
        ‖x‖ ^ ((t - 1) * (r - 1 - m) - 1 + b)) := by
    have hh : ‖x‖ ^ (-b) * ‖x‖ ^ ((t - 1) * (r - 1 - m) - 1 + b) =
        ‖x‖ ^ ((t - 1) * (r - 1 - m) - 1) := by
      rw [← Real.rpow_add hnorm]
      congr 1
      ring
    calc
      _ = (|t| ^ (r - 1 - m) * |(N : ℝ) - 1 + (t - 1) * (r - 1)|) *
          (‖x‖ ^ (-b) * ‖x‖ ^ ((t - 1) * (r - 1 - m) - 1 + b)) := by rw [hh]
      _ = _ := by ring
  rw [hmul p] at hbp
  rw [hmul q] at hbq
  have hfac : 0 < ‖x‖ ^ (-b) := Real.rpow_pos_of_pos hnorm _
  have hpbound := lt_of_le_of_lt hbp
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hP ‖x‖ hpx) hfac) hgp)
  have hqbound := lt_of_le_of_lt hbq
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hQ ‖x‖ hqx) hfac) hgp)
  have hd := gradient_contDiffAt (radial_contDiffAt hx0 c t)
  have hpD : DifferentiableAt ℝ (fun y => flux p (gradient (fun z => c * ‖z‖ ^ t) y)) x := by
    simpa only [sub_zero, Function.comp_def] using
      ((flux_contDiffAt (p := p) (radial_ne_gradient hx0 (mul_ne_zero hc ht0))).comp x hd).differentiableAt one_ne_zero
  have hqD : DifferentiableAt ℝ (fun y => flux q (gradient (fun z => c * ‖z‖ ^ t) y)) x := by
    simpa only [sub_zero, Function.comp_def] using
      ((flux_contDiffAt (p := q) (radial_ne_gradient hx0 (mul_ne_zero hc ht0))).comp x hd).differentiableAt one_ne_zero
  rw [div_add hpD hqD]
  have h₁ := neg_le_abs (divField (fun y => flux p (gradient (fun z => c * ‖z‖ ^ t) y)) x)
  have h₂ := neg_le_abs (divField (fun y => flux q (gradient (fun z => c * ‖z‖ ^ t) y)) x)
  nlinarith

private def Lower {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) (σ : ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ x, 1 ≤ ‖x‖ → k * ‖x‖ ^ (-σ) ≤ u x

private lemma source_continuous {N : ℕ} {s m : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu0 : ∀ x, 0 < u x) (hm : 0 ≤ m) :
    Continuous (fun x => (u x) ^ s * ‖gradient u x‖ ^ m) := by
  exact (hu.continuous.rpow_const (fun x => Or.inl (hu0 x).ne')).mul
    ((gradient_continuous hu).norm.rpow_const (fun _ => Or.inr hm))

private lemma WeakAbove.zero {N : ℕ} {p q : ℝ}
    {u g : EuclideanSpace ℝ (Fin N) → ℝ} (hw : WeakAbove p q u g)
    (hg0 : ∀ x, 0 ≤ g x) : WeakAbove p q u (fun _ => 0) := by
  intro φ hφ hφc hφ0
  simpa using le_trans (integral_nonneg (fun x => mul_nonneg (hg0 x) (hφ0 x))) (hw φ hφ hφc hφ0)

private lemma lower_source {N : ℕ} {σ s m k : ℝ} (hs : 0 ≤ s)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hk : 0 < k)
    (hu : ∀ x, 1 ≤ ‖x‖ → k * ‖x‖ ^ (-σ) ≤ u x)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 1 ≤ ‖x‖) :
    k ^ s * ‖x‖ ^ (-(s * σ)) * ‖gradient u x‖ ^ m ≤
      (u x) ^ s * ‖gradient u x‖ ^ m := by
  have hpow := Real.rpow_le_rpow (mul_nonneg hk.le (Real.rpow_nonneg (norm_nonneg _) _)) (hu x hx) hs
  rw [Real.mul_rpow hk.le (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)] at hpow
  have he : -σ * s = -(s * σ) := by ring
  rw [he] at hpow
  exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (norm_nonneg _) _)

private lemma lower_improve {N : ℕ} {p q s m σ θ : ℝ}
    (hq : 1 < q) (hpq : q < p) (hs : 0 ≤ s) (hm0 : 0 ≤ m) (hm : m ≤ q - 1)
    (hθ : 0 < θ) (hgap : s * σ < q - m + (q - 1 - m) * θ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u) (hu0 : ∀ x, 0 < u x)
    (hw : WeakAbove p q u (fun x => (u x) ^ s * ‖gradient u x‖ ^ m))
    (hlower : Lower u σ) : Lower u θ := by
  obtain ⟨k, hk, hku⟩ := hlower
  obtain ⟨R, hR, hbar⟩ := radial_large (N := N) hq hpq hm (t := -θ) (b := s * σ)
    (by linarith) (neg_ne_zero.mpr hθ.ne') (Real.rpow_pos_of_pos hk s) (by nlinarith)
  obtain ⟨d, hd, hdu⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).exists_forall_le'
    hu.continuous.continuousOn (fun x _ => hu0 x)
  let c := min 1 d
  have hc : 0 < c := lt_min zero_lt_one hd
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcd : c ≤ d := min_le_right _ _
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hbound : ∀ x, R ≤ ‖x‖ → c * ‖x‖ ^ (-θ) ≤ u x := by
    have H := lower_barrier (lt_trans hq hpq) hq hu (source_continuous hu hu0 hm0) hw
      (fun x => (hu0 x).le) 0 hR0 hc hθ (k := c) ?_ ?_
    · simpa only [sub_zero] using H
    · intro x hx
      have hrpow : R ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
      have hux := hdu x (by simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hx.le)
      nlinarith
    · intro x hx heq
      simp only [sub_zero] at hx heq ⊢
      have he := hbar c hc.ne' (by simpa only [abs_of_pos hc] using hc1) x hx.le
      have huS := lower_source hs hk hku (hR.trans hx.le) (m := m)
      rw [heq] at huS
      rw [heq]
      exact he.trans_le huS
  refine ⟨c, hc, fun x hx => ?_⟩
  by_cases hxR : R ≤ ‖x‖
  · exact hbound x hxR
  · have hux := hdu x (by simpa [Metric.mem_closedBall, dist_zero_right] using (le_of_not_ge hxR))
    have hp : ‖x‖ ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
    nlinarith

private lemma exponent_descent (P : ℝ → Prop) {s e d A : ℝ}
    (he : 0 ≤ e) (hd : 0 < d) (hA : 0 < A) (hgap : s * A < d + e * A)
    (hPA : P A)
    (hstep : ∀ σ θ : ℝ, 0 < σ → σ ≤ A → P σ → 0 < θ → s * σ < d + e * θ → P θ) :
    ∀ θ : ℝ, 0 < θ → P θ := by
  intro θ hθ
  by_cases hθA : A ≤ θ
  · exact hstep A θ hA le_rfl hPA hθ
      (hgap.trans_le (by nlinarith))
  have hθle : θ ≤ A := (lt_of_not_ge hθA).le
  let δ := min d (d + e * A - s * A)
  have hδ : 0 < δ := lt_min hd (by linarith)
  have hδd : δ ≤ d := min_le_left _ _
  have hδgap : δ ≤ d + e * A - s * A := min_le_right _ _
  let η := δ / (2 * (e + 1))
  have hη : 0 < η := div_pos hδ (by linarith)
  have hηeq : η * (2 * (e + 1)) = δ := div_mul_cancel₀ δ (by linarith)
  have heη : e * η < δ := by nlinarith
  have hgap' (σ τ : ℝ) (hσ : 0 < σ) (hσA : σ ≤ A) (hτ : σ - η ≤ τ) :
      s * σ < d + e * τ := by
    have hbase : s * σ ≤ e * σ + d - δ := by
      by_cases hs : s ≤ e
      · nlinarith [mul_nonneg (sub_nonneg.mpr hs) hσ.le]
      · nlinarith [mul_nonneg (show 0 ≤ s - e by linarith) (sub_nonneg.mpr hσA)]
    nlinarith [mul_nonneg he (show 0 ≤ τ - (σ - η) by linarith)]
  let f : ℕ → ℝ := fun n => max θ (A - (n : ℝ) * η)
  have hf : ∀ n, 0 < f n ∧ f n ≤ A ∧ P (f n) := by
    intro n
    induction n with
    | zero =>
        have heq : f 0 = A := by simp [f, max_eq_right hθle]
        rw [heq]
        exact ⟨hA, le_rfl, hPA⟩
    | succ n ih =>
        have hpos : 0 < f (n + 1) := hθ.trans_le (le_max_left _ _)
        have hle : f (n + 1) ≤ A := by
          apply max_le hθle
          have hn : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
          nlinarith
        have hdec : f n - η ≤ f (n + 1) := by
          dsimp [f]
          rw [← max_sub_sub_right]
          apply max_le
          · exact le_trans (by linarith : θ - η ≤ θ) (le_max_left _ _)
          · have heq : A - (n : ℝ) * η - η = A - ((n + 1 : ℕ) : ℝ) * η := by
              push_cast
              ring
            rw [heq]
            exact le_max_right _ _
        exact ⟨hpos, hle, hstep (f n) (f (n + 1)) ih.1 ih.2.1 ih.2.2 hpos
          (hgap' _ _ ih.1 ih.2.1 hdec)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (A / η)
  have hfinal : A - (n : ℝ) * η ≤ θ := by
    have : A < (n : ℝ) * η := (div_lt_iff₀ hη).mp hn
    linarith
  simpa only [f, max_eq_left hfinal] using (hf n).2.2

private lemma all_lower {N : ℕ} {p q s m : ℝ}
    (hq : 1 < q) (hpq : q < p) (hN : q < (N : ℝ)) (hs : 0 ≤ s)
    (hm0 : 0 ≤ m) (hm : m ≤ q - 1)
    (hcrit : s * ((N : ℝ) - q) + m * ((N : ℝ) - 1) < (N : ℝ) * (q - 1))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u) (hu0 : ∀ x, 0 < u x)
    (hw : WeakAbove p q u (fun x => (u x) ^ s * ‖gradient u x‖ ^ m)) :
    ∀ θ : ℝ, 0 < θ → Lower u θ := by
  let A := ((N : ℝ) - q) / (q - 1)
  have hq0 : 0 < q - 1 := by linarith
  have hA : 0 < A := div_pos (sub_pos.mpr hN) hq0
  have hAx : A * (q - 1) = (N : ℝ) - q := div_mul_cancel₀ _ hq0.ne'
  have hgap : s * A < q - m + (q - 1 - m) * A := by
    apply (mul_lt_mul_iff_left₀ hq0).mp
    calc
      (s * A) * (q - 1) = s * ((N : ℝ) - q) := by rw [← hAx]; ring
      _ < (N : ℝ) * (q - 1) - m * ((N : ℝ) - 1) := by linarith
      _ = (q - m + (q - 1 - m) * A) * (q - 1) := by
        have heq : (q - m + (q - 1 - m) * A) * (q - 1) =
            (q - 1) * (q - m) + (q - 1 - m) * (A * (q - 1)) := by ring
        rw [heq, hAx]
        ring
  have hw0 := hw.zero (fun x => mul_nonneg (Real.rpow_nonneg (hu0 x).le _)
    (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨k, hk, hku⟩ := fundamental_lower hq hpq hN hu hw0 (fun x => (hu0 x).le) 0
    zero_lt_one (fun x _ => hu0 x)
  have hPA : Lower u A := ⟨k, hk, by simpa only [sub_zero] using hku⟩
  exact exponent_descent (Lower u) (by linarith : 0 ≤ q - 1 - m)
    (by linarith : 0 < q - m) hA hgap hPA
    (fun σ θ _ _ hσ hθ hgap => lower_improve hq hpq hs hm0 hm hθ hgap hu hu0 hw hσ)

private lemma attained_minimum {N : ℕ} {p q s m : ℝ}
    (hq : 1 < q) (hpq : q < p) (hs : 0 ≤ s) (hm0 : 0 ≤ m) (hm : m ≤ q - 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u) (hu0 : ∀ x, 0 < u x)
    (hw : WeakAbove p q u (fun x => (u x) ^ s * ‖gradient u x‖ ^ m))
    (hlower : ∀ θ : ℝ, 0 < θ → Lower u θ) :
    ∃ z, ∀ x, u z ≤ u x := by
  let θ := 1 / (s + 1)
  have hθ : 0 < θ := div_pos zero_lt_one (by linarith)
  have hθeq : θ * (s + 1) = 1 := div_mul_cancel₀ 1 (by linarith)
  have hst : s * θ < 1 := by nlinarith
  obtain ⟨k, hk, hku⟩ := hlower θ hθ
  obtain ⟨R, hR, hbar⟩ := radial_large (N := N) hq hpq hm (t := 1 / 2) (b := s * θ)
    (by norm_num) (by norm_num) (Real.rpow_pos_of_pos hk s) (by nlinarith)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨z, hz, hzmin⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR0.le⟩ hu.continuous.continuousOn
  have hcomp (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
      ∀ x, R ≤ ‖x‖ → (-ε) * ‖x‖ ^ (1 / 2 : ℝ) + u z ≤ u x := by
    have hg := source_continuous (s := s) hu hu0 hm0
    have hext := exterior_compare (lt_trans hq hpq) hq hu hg hw 0 hR0
      (v := fun x => (-ε) * ‖x‖ ^ (1 / 2 : ℝ) + u z) ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [sub_zero] using hext
    · exact ((continuous_const.mul (continuous_norm.rpow_const
        (fun _ => Or.inr (by norm_num)))).add continuous_const).continuousOn
    · intro x hx
      have hux := hzmin (show x ∈ Metric.closedBall 0 R by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hx.le)
      change u z ≤ u x at hux
      have hn : 0 ≤ ‖x‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      linarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hn]
    · have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin N) => ε * ‖x‖ ^ (1 / 2 : ℝ))
          (cocompact _) atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_norm_cocompact_atTop).const_mul_atTop hε
      filter_upwards [hlim.eventually (eventually_ge_atTop (u z))] with x hx
      have := hu0 x
      linarith
    · intro x hx
      have hx0 : x ≠ 0 := by
        intro h
        subst x
        simpa using (lt_trans hR0 hx)
      simpa only [sub_zero] using (radial_contDiffAt hx0 (-ε) (1 / 2)).add contDiffAt_const
    · intro x hx
      rw [gradient_add_const]
      have hx0 : x ≠ 0 := by
        intro h
        subst x
        simpa using (lt_trans hR0 hx)
      simpa only [sub_zero] using radial_ne_gradient hx0
        (mul_ne_zero (neg_ne_zero.mpr hε.ne') (by norm_num : (1 / 2 : ℝ) ≠ 0))
    · intro x hx heq
      simp only [sub_zero, gradient_add_const] at hx heq ⊢
      have H := hbar (-ε) (neg_ne_zero.mpr hε.ne') (by simpa [abs_of_pos hε] using hε1) x hx.le
      have H₂ := lower_source hs hk hku (hR.trans hx.le) (m := m)
      rw [heq] at H₂ ⊢
      exact H.trans_le H₂
  refine ⟨z, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact hzmin (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  have hxR : R ≤ ‖x‖ := (lt_of_not_ge hx).le
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := min 1 (δ / (‖x‖ ^ (1 / 2 : ℝ) + 1))
  have hpow : 0 ≤ ‖x‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hden : 0 < ‖x‖ ^ (1 / 2 : ℝ) + 1 := by linarith
  have heps : 0 < ε := lt_min zero_lt_one (div_pos hδ hden)
  have heps1 : ε ≤ 1 := min_le_left _ _
  have hepsle : ε * (‖x‖ ^ (1 / 2 : ℝ) + 1) ≤ δ :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have H := hcomp ε heps heps1 x hxR
  nlinarith

private lemma strong_positive {N : ℕ} {p q : ℝ}
    (hq : 1 < q) (hpq : q < p) (hN : q < (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u)
    (hw : WeakAbove p q u (fun _ => 0)) (hu0 : ∀ x, 0 ≤ u x)
    {a : EuclideanSpace ℝ (Fin N)} (ha : 0 < u a) : ∀ x, 0 < u x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hu.continuous.continuousAt.eventually (Ioi_mem_nhds ha))
  have hpos : ∀ x ∈ Metric.closedBall a (r / 2), 0 < u x := by
    intro x hx
    apply hball
    have := Metric.mem_closedBall.mp hx
    change dist x a < r
    linarith
  obtain ⟨k, hk, hku⟩ := fundamental_lower hq hpq hN hu hw hu0 a (half_pos hr) hpos
  intro x
  by_cases hx : ‖x - a‖ ≤ r / 2
  · exact hpos x (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx)
  · have hxR : r / 2 ≤ ‖x - a‖ := (lt_of_not_ge hx).le
    have hx0 : 0 < ‖x - a‖ := (half_pos hr).trans_le hxR
    exact lt_of_lt_of_le (mul_pos hk (Real.rpow_pos_of_pos hx0 _)) (hku x hxR)

private lemma minimum_rigidity {N : ℕ} {p q : ℝ}
    (hq : 1 < q) (hpq : q < p) (hN : q < (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u)
    (hw : WeakAbove p q u (fun _ => 0))
    {z : EuclideanSpace ℝ (Fin N)} (hmin : ∀ x, u z ≤ u x) :
    ∀ x, u x = u z := by
  let v := fun x => u x - u z
  have hv : ContDiff ℝ 1 v := hu.sub contDiff_const
  have hv0 : ∀ x, 0 ≤ v x := fun x => sub_nonneg.mpr (hmin x)
  have hweak : WeakAbove p q v (fun _ => 0) := by
    intro φ hφ hc hp
    simpa only [v, gradient_sub_const] using hw φ hφ hc hp
  intro x
  apply le_antisymm _ (hmin x)
  by_contra hx
  have hxpos : 0 < v x := sub_pos.mpr (lt_of_not_ge hx)
  have H := strong_positive hq hpq hN hv hweak hv0 hxpos z
  simp only [v, sub_self, lt_self_iff_false] at H

/-- A positive `C¹` weak supersolution of `-Δₚu - Δ_qu ≥ uˢ |∇u|ᵐ` on `ℝ^N` is constant
if `1 < q < p`, `q < N`, `0 ≤ s`, `0 ≤ m ≤ q - 1`, and
`s (N - q) + m (N - 1) < N (q - 1)`.

The weak formulation uses nonnegative, compactly supported `C¹` tests.
Real powers are used, with `0 ^ (0 : ℝ) = 1`. -/
public theorem eq_const_of_pqLaplacian_supersolution
    (N : ℕ) (p q s m : ℝ)
    (hq : 1 < q) (hpq : q < p) (hN : q < (N : ℝ))
    (hs : 0 ≤ s) (hm0 : 0 ≤ m) (hm : m ≤ q - 1)
    (hcrit : s * ((N : ℝ) - q) + m * ((N : ℝ) - 1) < (N : ℝ) * (q - 1))
    (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      (∫ x, (u x) ^ s * ‖gradient u x‖ ^ m * φ x) ≤
        (∫ x, inner ℝ (‖gradient u x‖ ^ (p - 2) • gradient u x) (gradient φ x)) +
        (∫ x, inner ℝ (‖gradient u x‖ ^ (q - 2) • gradient u x) (gradient φ x))) :
    ∃ c : ℝ, ∀ x, u x = c := by
  have hw : WeakAbove p q u (fun x => (u x) ^ s * ‖gradient u x‖ ^ m) := by
    intro φ hφ hc hφ0
    have hpi := inner_grad_integrable
      ((flux_continuous (lt_trans hq hpq)).comp (gradient_continuous hu)) hφ hc
    have hqi := inner_grad_integrable
      ((flux_continuous hq).comp (gradient_continuous hu)) hφ hc
    simp only [Function.comp_def] at hpi hqi
    simp only [inner_add_left]
    rw [integral_add hpi hqi]
    exact hweak φ hφ hc hφ0
  have hlower := all_lower hq hpq hN hs hm0 hm hcrit hu hu_pos hw
  obtain ⟨z, hz⟩ := attained_minimum hq hpq hs hm0 hm hu hu_pos hw hlower
  have hw0 : WeakAbove p q u (fun _ => 0) := hw.zero (fun x =>
    mul_nonneg (Real.rpow_nonneg (hu_pos x).le _) (Real.rpow_nonneg (norm_nonneg _) _))
  exact ⟨u z, minimum_rigidity hq hpq hN hu hw0 hz⟩

end EuclideanSpace
