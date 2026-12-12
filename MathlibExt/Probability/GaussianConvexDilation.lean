/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
public import MathlibExt.Probability.GaussianL1Poincare
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Dimension-free Gaussian mass gain under dilation of convex bodies

Let `γ` be the Gaussian measure with density `exp (-π ‖x‖²)` on a finite-dimensional real inner
product space and `K` a closed convex set containing the ball of radius `r > 0` about `0`. If
`γ(t K) ≥ 2/3`, then for every `τ ≥ 0`

`γ((t + τ) K) ≥ 1 - exp (-r τ) / 3`.

In the notation of the reverse Minkowski theorem, `γ(t K) = gaussMass (1 / t) K`.

This replaces the use of the Gaussian isoperimetric inequality in Lemma 4.11 of Regev and
Stephens-Davidowitz by a weaker bound that follows from the `L¹`-Poincaré inequality of Maurey
and Pisier (`MathlibExt.GaussianMeasure.integral_abs_sub_integral_le`).

## Proof

For a closed set `A` with `γ(A) ≥ 1/2` and `δ > 0`, apply the Poincaré inequality to the
`δ⁻¹`-Lipschitz function `f = min 1 (dist(·, A) / δ)`, which is `0` on `A`, `1` on
`B = {dist(·, A) ≥ δ}`, and whose derivative vanishes on `A ∪ B`; this gives
`(1 + 2δ) (1 - γ(A_δ)) ≤ 1 - γ(A)` for the closed `δ`-neighbourhood `A_δ`. Since
`(a + δ) K ⊇ (a K)_{r δ}`, iterating `m` steps of length `τ / m` gives
`(1 + 2 r τ / m)^m (1 - γ((t + τ) K)) ≤ 1/3`, and `m → ∞` gives
`1 - γ((t + τ) K) ≤ exp (-2 r τ) / 3`.

## Main results

* `gaussMass_eq_setIntegral`: `gaussMass s S = ∫_{s⁻¹ S} exp (-π ‖x‖²)` for `s > 0`.
* `gaussMass_univ`, `gaussMass_nonneg`, `gaussMass_le_one`, `gaussMass_antitone`.
* `gaussMass_dilate_ge`: the dimension-free gain.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024, Lemma 4.11.
* G. Pisier, *Probabilistic methods in the geometry of Banach spaces*, Probability and Analysis
  (Varenna, 1985), Lecture Notes in Math. 1206, Springer, 1986, 167–241.
-/

@[expose] public section

namespace MathlibExt.GaussianMeasure

set_option autoImplicit false

open MeasureTheory Real Filter Topology Set MathlibExt.GeometryOfNumbers
open scoped Pointwise

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma smul_subset_smul_of_le {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : a • K ⊆ b • K := by
  rintro _ ⟨k, hk, rfl⟩
  have hb : 0 < b := ha.trans_le hab
  have hk' : (a / b) • k ∈ K :=
    hK.smul_mem_of_zero_mem h0 hk ⟨div_nonneg ha.le hb.le, (div_le_one hb).2 hab⟩
  refine ⟨(a / b) • k, hk', ?_⟩
  simp only [smul_smul]
  congr 1
  field_simp

variable [FiniteDimensional ℝ E]

private lemma infDist_le_subset {K : Set E} (hK : Convex ℝ K) (hKc : IsClosed K) {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall 0 r ⊆ K) {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    {x | Metric.infDist x (a • K) ≤ r * δ} ⊆ (a + δ) • K := by
  intro x hx
  have hx' : Metric.infDist x (a • K) ≤ r * δ := hx
  have h0 : (0 : E) ∈ K := hball (Metric.mem_closedBall_self hr.le)
  have hA : IsClosed (a • K) := hKc.smul_of_ne_zero ha.ne'
  have hne : (a • K).Nonempty := ⟨0, 0, h0, smul_zero a⟩
  obtain ⟨y, hy, hxy⟩ := hA.exists_infDist_eq_dist hne x
  have hxy' : x - y ∈ δ • K := by
    have : x - y ∈ δ • Metric.closedBall (0 : E) r := by
      rw [smul_closedBall δ (0 : E) hr.le, smul_zero, Real.norm_of_nonneg hδ,
        mem_closedBall_zero_iff, ← dist_eq_norm, ← hxy]
      linarith
    exact Set.smul_set_mono hball this
  rw [hK.add_smul ha.le hδ]
  exact ⟨y, hy, x - y, hxy', add_sub_cancel y x⟩

end Geometry

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian measure `γ(S) = ∫_S exp (-π ‖x‖²)`. -/
private noncomputable def gm (S : Set E) : ℝ := ∫ x in S, rexp (-π * ‖x‖ ^ 2)

private lemma integrable_g : Integrable (fun x : E ↦ rexp (-π * ‖x‖ ^ 2)) := by
  by_contra h
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) pi_pos
  rw [integral_undef h] at h1
  exact (rpow_pos_of_pos (div_pos pi_pos pi_pos) _).ne h1

private lemma integral_g : ∫ x : E, rexp (-π * ‖x‖ ^ 2) = 1 := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm pi_pos, div_self pi_ne_zero, one_rpow]

private lemma gm_le_one (S : Set E) : gm S ≤ 1 :=
  (setIntegral_le_integral integrable_g (ae_of_all _ fun _ ↦ (exp_pos _).le)).trans_eq integral_g

private lemma gm_mono {S T : Set E} (h : S ⊆ T) : gm S ≤ gm T :=
  setIntegral_mono_set integrable_g.integrableOn (ae_of_all _ fun _ ↦ (exp_pos _).le)
    (ae_of_all _ fun _ hx ↦ h hx)

private lemma gm_compl {S : Set E} (hS : MeasurableSet S) : gm Sᶜ = 1 - gm S := by
  rw [gm, setIntegral_compl hS integrable_g, integral_g, gm]

private lemma gm_union {S T : Set E} (hST : Disjoint S T) (hT : MeasurableSet T) :
    gm (S ∪ T) = gm S + gm T :=
  setIntegral_union hST hT integrable_g.integrableOn integrable_g.integrableOn

private lemma integrable_mul_g {h : E → ℝ} (hm : AEStronglyMeasurable h) {c : ℝ}
    (hb : ∀ x, |h x| ≤ c) : Integrable (fun x ↦ h x * rexp (-π * ‖x‖ ^ 2)) := by
  refine (integrable_g.const_mul c).mono'
    (hm.mul (by fun_prop : Continuous fun x : E ↦ rexp (-π * ‖x‖ ^ 2)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (hb x) (exp_pos _).le

/-- **Gaussian mass by change of variables.** For `s > 0`,
`gaussMass s S = ∫_{s⁻¹ • S} exp (-π ‖x‖²) dx`. -/
theorem gaussMass_eq_setIntegral {s : ℝ} (hs : 0 < s) (S : Set E) :
    gaussMass s S = ∫ x in s⁻¹ • S, rexp (-π * ‖x‖ ^ 2) := by
  have hs0 : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have he : MeasurableEmbedding (fun x : E ↦ s⁻¹ • x) :=
    (Homeomorph.smulOfNeZero s⁻¹ hs0).measurableEmbedding
  have hpre : (fun x : E ↦ s⁻¹ • x) ⁻¹' (s⁻¹ • S) = S := by
    rw [Set.preimage_smul₀ hs0, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have key := he.setIntegral_map (μ := volume) (fun y : E ↦ rexp (-π * ‖y‖ ^ 2)) (s⁻¹ • S)
  rw [hpre, Measure.map_addHaar_smul (μ := volume) hs0, Measure.restrict_smul,
    integral_smul_measure] at key
  have h1 : ∀ x : E, (s ^ Module.finrank ℝ E)⁻¹ * gaussWeight s x =
      (s ^ Module.finrank ℝ E)⁻¹ * rexp (-π * ‖s⁻¹ • x‖ ^ 2) := by
    intro x
    rw [gaussWeight, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    congr 2
    ring
  rw [gaussMass]
  simp_rw [h1]
  rw [integral_const_mul, ← key, ENNReal.toReal_ofReal (abs_nonneg _), inv_pow, inv_inv,
    abs_of_pos (pow_pos hs _), smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_pos hs _).ne',
    one_mul]

/-- The Gaussian mass of the whole space is `1`: `gaussMass s univ = 1` for `s > 0`. -/
theorem gaussMass_univ {s : ℝ} (hs : 0 < s) : gaussMass s (univ : Set E) = 1 := by
  rw [gaussMass_eq_setIntegral hs, Set.smul_set_univ₀ (inv_ne_zero hs.ne'), Measure.restrict_univ,
    integral_g]

/-- The Gaussian mass is nonnegative: `0 ≤ gaussMass s S` for `s > 0` and every set `S`. -/
theorem gaussMass_nonneg {s : ℝ} (hs : 0 < s) (S : Set E) : 0 ≤ gaussMass s S := by
  rw [gaussMass_eq_setIntegral hs]
  exact integral_nonneg fun _ ↦ (exp_pos _).le

/-- The Gaussian mass is at most `1`: `gaussMass s S ≤ 1` for `s > 0` and every set `S`. -/
theorem gaussMass_le_one {s : ℝ} (hs : 0 < s) (S : Set E) : gaussMass s S ≤ 1 := by
  rw [gaussMass_eq_setIntegral hs]
  exact gm_le_one _

/-- **Monotonicity in the parameter.** For a convex set `K` containing `0`, the Gaussian mass
`s ↦ gaussMass s K` is antitone on `(0, ∞)`. -/
theorem gaussMass_antitone {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) :
    AntitoneOn (fun s ↦ gaussMass s K) (Ioi 0) := by
  intro s hs s' hs' hss'
  simp only
  rw [gaussMass_eq_setIntegral hs', gaussMass_eq_setIntegral hs]
  exact gm_mono (smul_subset_smul_of_le hK h0 (inv_pos.2 hs') ((inv_le_inv₀ hs' hs).2 hss'))

/-- One step: for a closed `A` with `γ(A) ≥ 1/2` and `δ > 0`,
`(1 + 2δ) (1 - γ{dist(·, A) ≤ δ}) ≤ 1 - γ(A)`. -/
private lemma one_step {A : Set E} (hA : IsClosed A) {δ : ℝ} (hδ : 0 < δ) (hp : 1 / 2 ≤ gm A) :
    (1 + 2 * δ) * (1 - gm {x | Metric.infDist x A ≤ δ}) ≤ 1 - gm A := by
  have hδ0 := hδ.ne'
  set f : E → ℝ := fun x ↦ min 1 (Metric.infDist x A / δ) with hf
  set B : Set E := {x | δ ≤ Metric.infDist x A} with hB
  have hBc : IsClosed B := isClosed_le continuous_const (Metric.continuous_infDist_pt A)
  have hAm := hA.measurableSet
  have hBm := hBc.measurableSet
  have hAB : Disjoint A B := Set.disjoint_left.2 fun x hxA hxB ↦ by
    have h1 : δ ≤ Metric.infDist x A := hxB
    rw [Metric.infDist_zero_of_mem hxA] at h1
    linarith
  have hlip : LipschitzWith (Real.toNNReal δ⁻¹) f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hδ.le), Real.dist_eq]
    have h1 := abs_min_sub_min_le_max 1 (Metric.infDist x A / δ) 1 (Metric.infDist y A / δ)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hδ] at h1
    have h2 := (Metric.lipschitz_infDist_pt A).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h2
    calc |f x - f y| ≤ |Metric.infDist x A - Metric.infDist y A| / δ := h1
      _ ≤ dist x y / δ := div_le_div_of_nonneg_right h2 hδ.le
      _ = δ⁻¹ * dist x y := by ring
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ le_min zero_le_one (div_nonneg Metric.infDist_nonneg hδ.le)
  have hf1 : ∀ x, f x ≤ 1 := fun x ↦ min_le_left _ _
  have hfA : ∀ x ∈ A, f x = 0 := fun x hx ↦ by
    simp [hf, Metric.infDist_zero_of_mem hx]
  have hfB : ∀ x ∈ B, f x = 1 := fun x hx ↦ by
    have h1 : δ ≤ Metric.infDist x A := hx
    exact min_eq_left ((le_div_iff₀ hδ).2 (by linarith))
  have hDA : ∀ x ∈ A, fderiv ℝ f x = 0 := fun x hx ↦
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y ↦ by rw [hfA x hx]; exact hf0 y)
  have hDB : ∀ x ∈ B, fderiv ℝ f x = 0 := fun x hx ↦
    IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y ↦ by rw [hfB x hx]; exact hf1 y)
  have hDnorm : ∀ x, ‖fderiv ℝ f x‖ ≤ δ⁻¹ := fun x ↦ by
    have := norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
    rwa [Real.coe_toNNReal _ (inv_nonneg.2 hδ.le)] at this
  have hfi : Integrable (fun x ↦ f x * rexp (-π * ‖x‖ ^ 2)) :=
    integrable_mul_g hlip.continuous.aestronglyMeasurable (c := 1) fun x ↦ by
      rw [abs_of_nonneg (hf0 x)]; exact hf1 x
  set m := ∫ y, f y * rexp (-π * ‖y‖ ^ 2) with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x ↦ mul_nonneg (hf0 x) (exp_pos _).le
  have hm1 : m ≤ 1 := (integral_mono hfi integrable_g fun x ↦
    mul_le_of_le_one_left (exp_pos _).le (hf1 x)).trans_eq integral_g
  have hP := integral_abs_sub_integral_le hlip
  rw [← hm] at hP
  have hlow : m * gm A + (1 - m) * gm B ≤ ∫ x, |f x - m| * rexp (-π * ‖x‖ ^ 2) := by
    have e1 : ∫ x, A.indicator (fun x ↦ m * rexp (-π * ‖x‖ ^ 2)) x = m * gm A := by
      rw [integral_indicator hAm, integral_const_mul]; rfl
    have e2 : ∫ x, B.indicator (fun x ↦ (1 - m) * rexp (-π * ‖x‖ ^ 2)) x = (1 - m) * gm B := by
      rw [integral_indicator hBm, integral_const_mul]; rfl
    rw [← e1, ← e2, ← integral_add ((integrable_g.const_mul m).indicator hAm)
      ((integrable_g.const_mul (1 - m)).indicator hBm)]
    refine integral_mono (((integrable_g.const_mul m).indicator hAm).add
      ((integrable_g.const_mul (1 - m)).indicator hBm)) ?_ fun x ↦ ?_
    · refine integrable_mul_g ((hlip.continuous.sub continuous_const).abs.aestronglyMeasurable)
        (c := 1 + m) fun x ↦ ?_
      rw [abs_abs, abs_le]
      constructor <;> linarith [hf0 x, hf1 x]
    · by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.1 hAB hxA
        rw [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB, add_zero, hfA x hxA, zero_sub,
          abs_neg, abs_of_nonneg hm0]
      · rw [Set.indicator_of_notMem hxA, zero_add]
        by_cases hxB : x ∈ B
        · rw [Set.indicator_of_mem hxB, hfB x hxB, abs_of_nonneg (by linarith)]
        · rw [Set.indicator_of_notMem hxB]; positivity
  have hup : ∫ x, ‖fderiv ℝ f x‖ * rexp (-π * ‖x‖ ^ 2) ≤ δ⁻¹ * gm (A ∪ B)ᶜ := by
    have e : ∫ x, (A ∪ B)ᶜ.indicator (fun x ↦ δ⁻¹ * rexp (-π * ‖x‖ ^ 2)) x =
        δ⁻¹ * gm (A ∪ B)ᶜ := by
      rw [integral_indicator (hAm.union hBm).compl, integral_const_mul]; rfl
    rw [← e]
    refine integral_mono (integrable_mul_g (measurable_fderiv ℝ f).norm.aestronglyMeasurable
      (c := δ⁻¹) fun x ↦ ?_) ((integrable_g.const_mul _).indicator (hAm.union hBm).compl)
      fun x ↦ ?_
    · rw [abs_norm]; exact hDnorm x
    · by_cases hx : x ∈ (A ∪ B)ᶜ
      · rw [Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (hDnorm x) (exp_pos _).le
      · rw [Set.indicator_of_notMem hx]
        have hx' : x ∈ A ∪ B := not_not.1 hx
        have hD : fderiv ℝ f x = 0 := by
          rcases hx' with hxA | hxB
          · exact hDA x hxA
          · exact hDB x hxB
        rw [hD, norm_zero, zero_mul]
  have hun := gm_union hAB hBm
  have hcomp := gm_compl (hAm.union hBm)
  have hle := gm_le_one (A ∪ B)
  set p := gm A
  set q := gm B
  have hpq : 0 ≤ m * (p - q) := mul_nonneg hm0 (by linarith)
  have key : q ≤ 1 / 2 * (δ⁻¹ * (1 - (p + q))) := by
    rw [hcomp, hun] at hup
    have := mul_le_mul_of_nonneg_left hup (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have h2 : 2 * δ * q ≤ 1 - (p + q) :=
    calc 2 * δ * q ≤ 2 * δ * (1 / 2 * (δ⁻¹ * (1 - (p + q)))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 1 - (p + q) := by field_simp
  have hT : 1 - q ≤ gm {x | Metric.infDist x A ≤ δ} := by
    rw [← gm_compl hBm]
    exact gm_mono fun x hx ↦ by
      have : ¬ δ ≤ Metric.infDist x A := hx
      change Metric.infDist x A ≤ δ
      linarith
  calc (1 + 2 * δ) * (1 - gm {x | Metric.infDist x A ≤ δ}) ≤ (1 + 2 * δ) * q :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 1 - p := by linarith

/-- **Dimension-free Gaussian gain for convex bodies.** Let `K` be a closed convex set containing
the closed ball of radius `r > 0` about `0`, and let `t > 0`, `τ ≥ 0`. If
`gaussMass (1 / t) K ≥ 2/3`, then `gaussMass (1 / (t + τ)) K ≥ 1 - exp (-r τ) / 3`. -/
theorem gaussMass_dilate_ge (K : Set E) (hK : Convex ℝ K) (hKc : IsClosed K)
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall 0 r ⊆ K) {t τ : ℝ} (ht : 0 < t)
    (hτ : 0 ≤ τ) (h : 2 / 3 ≤ gaussMass (1 / t) K) :
    1 - Real.exp (-(r * τ)) / 3 ≤ gaussMass (1 / (t + τ)) K := by
  have htτ : 0 < t + τ := by linarith
  rw [gaussMass_eq_setIntegral (by positivity)] at h ⊢
  simp only [one_div, inv_inv] at h ⊢
  change 2 / 3 ≤ gm (t • K) at h
  change 1 - rexp (-(r * τ)) / 3 ≤ gm ((t + τ) • K)
  rcases hτ.eq_or_lt with hτ0 | hτ0
  · subst hτ0
    simp only [mul_zero, neg_zero, exp_zero, add_zero]
    linarith
  have hstep : ∀ m : ℕ, ∀ k : ℕ, 2 / 3 ≤ gm ((t + k * (τ / (m + 1))) • K) ∧
      (1 + 2 * (r * (τ / (m + 1)))) ^ k * (1 - gm ((t + k * (τ / (m + 1))) • K)) ≤
        1 - gm (t • K) := by
    intro m k
    set δ := τ / (m + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
      exact ⟨h, le_rfl⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have ha : 0 < t + k * δ := by positivity
      have hA : IsClosed ((t + k * δ) • K) := hKc.smul_of_ne_zero ha.ne'
      have hos := one_step hA (mul_pos hr hδ0) (by linarith)
      have hsub := infDist_le_subset hK hKc hr hball ha hδ0.le
      have hk1 : t + ((k + 1 : ℕ) : ℝ) * δ = t + k * δ + δ := by push_cast; ring
      rw [hk1]
      have hT := gm_mono hsub
      have hA' : gm ((t + k * δ) • K) ≤ gm {x | Metric.infDist x ((t + k * δ) • K) ≤ r * δ} :=
        gm_mono fun x hx ↦ by
          change Metric.infDist x _ ≤ r * δ
          rw [Metric.infDist_zero_of_mem hx]
          positivity
      have hpos : 0 ≤ (1 + 2 * (r * δ)) ^ k := by positivity
      refine ⟨by linarith, ?_⟩
      calc (1 + 2 * (r * δ)) ^ (k + 1) * (1 - gm ((t + k * δ + δ) • K))
          ≤ (1 + 2 * (r * δ)) ^ k * ((1 + 2 * (r * δ)) *
              (1 - gm {x | Metric.infDist x ((t + k * δ) • K) ≤ r * δ})) := by
            rw [pow_succ, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hpos
        _ ≤ (1 + 2 * (r * δ)) ^ k * (1 - gm ((t + k * δ) • K)) :=
            mul_le_mul_of_nonneg_left hos hpos
        _ ≤ 1 - gm (t • K) := ih2
  have hlim : ∀ m : ℕ, (1 + 2 * r * τ / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) *
      (1 - gm ((t + τ) • K)) ≤ 1 / 3 := by
    intro m
    have h1 := (hstep m (m + 1)).2
    have e1 : t + ((m + 1 : ℕ) : ℝ) * (τ / (m + 1)) = t + τ := by push_cast; field_simp
    have e2 : 1 + 2 * (r * (τ / (m + 1))) = 1 + 2 * r * τ / ((m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [e1, e2] at h1
    linarith
  have hconv := (Real.tendsto_one_add_div_pow_exp (2 * r * τ)).comp (tendsto_add_atTop_nat 1)
  have hQ := le_of_tendsto' (hconv.mul_const (1 - gm ((t + τ) • K))) hlim
  set Q := 1 - gm ((t + τ) • K) with hQdef
  have hQ0 : 0 ≤ Q := by linarith [gm_le_one ((t + τ) • K)]
  have hE : rexp (r * τ) ≤ rexp (2 * r * τ) := exp_le_exp.2 (by nlinarith)
  have h1 : Q * rexp (r * τ) ≤ 1 / 3 := by nlinarith [exp_pos (r * τ)]
  have h2 : Q = Q * rexp (r * τ) * rexp (-(r * τ)) := by
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have h3 : Q ≤ rexp (-(r * τ)) / 3 := by
    rw [h2]
    have := exp_pos (-(r * τ))
    nlinarith
  linarith
end Measure

end MathlibExt.GaussianMeasure
