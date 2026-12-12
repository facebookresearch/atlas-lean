/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Domain localization in the substitution formula

Substitution on an injective branch gives its contribution to the integral. If the actual
absolute Jacobian is used on the whole domain, other preimages can contribute as well.
-/

public section

open MeasureTheory Set Filter Function BoxIntegral
open scoped Topology ContDiff

namespace LocalizedSubstitution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {S : Set E} {g : E → E} {A : E → E →L[ℝ] E} {f : E → ℝ}

/-- **Contribution outside an injective branch in change of variables.**
Give a finite-dimensional real normed space an additive Haar measure. Suppose $S$ is measurable,
$g$ is injective on $S$ with relative derivative $A(x)$ there, and $f$ vanishes outside $g(S)$.
Set $w(x)=|\det A(x)|f(g(x))$ using a specified extension of $A$ outside $S$. If $w$ is
integrable on the whole space, then $\int w=\int f+\int_{S^c}w$. In particular the formula
restricted to the branch has no multiplicity from other preimages.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.7, Exercise
10.7.5, p. 138, poses a compact-support substitution with a Jacobian convention off the
neighborhood. The Lebesgue integral identity keeping the outside contribution explicit is
derived here. -/
theorem branch_decomposition (hS : MeasurableSet S) (hd : ∀ x ∈ S, HasFDerivWithinAt g (A x) S x)
    (hi : InjOn g S) (hf : support f ⊆ g '' S)
    (hw : MeasureTheory.Integrable (fun x => |(A x).det| * f (g x)) μ) :
    (∫ x, |(A x).det| * f (g x) ∂μ) = (∫ y, f y ∂μ) + ∫ x in Sᶜ, |(A x).det| * f (g x) ∂μ := by
  have hs := integral_image_eq_integral_abs_det_fderiv_smul μ hS hd hi f
  have hm : (∫ y in g '' S, f y ∂μ) = ∫ y, f y ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => notMem_support.mp (fun h => hy (hf h)))
  rw [hm] at hs
  rw [← integral_add_compl hS hw]; congr 1; exact hs.symm

/-- **Substitution with the Jacobian weight restricted to an injective neighborhood.**
Let $S\subseteq U$ be subsets of a finite-dimensional real normed space with additive Haar
measure, with $S$ measurable. Suppose $g$ is injective on $U$, has relative derivative $A(x)$
on $S$, and $f$ vanishes outside $g(S)$. Then the integral of $|\det A(x)|f(g(x))$, set
to zero off $U$, equals the integral of $f$. No injectivity outside $U$ is required. The
integrals are Lebesgue integrals, assigned zero for nonintegrable functions.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.7, Exercise 10.7.5, p. 138, for compact support and a $C^1$ injective neighborhood. The
explicit zero extension and the weaker measurable-set and relative-derivative hypotheses are
derived here. -/
theorem localized_formula {U : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hd : ∀ x ∈ S, HasFDerivWithinAt g (A x) S x) (hi : InjOn g U) (hf : support f ⊆ g '' S) :
    (∫ x, U.indicator (fun t => |(A t).det| * f (g t)) x ∂μ) = ∫ y, f y ∂μ := by
  let w (x : E) := |(A x).det| * f (g x)
  have hzero (x) (hx : x ∉ S) : U.indicator w x = 0 := by
    by_cases hu : x ∈ U
    · rw [indicator_of_mem hu]; apply mul_eq_zero_of_right
      apply notMem_support.mp; intro h
      obtain ⟨s, hs, he⟩ := hf h
      exact hx (hi (hSU hs) hu he ▸ hs)
    · exact indicator_of_notMem hu _
  calc (∫ x, U.indicator w x ∂μ) = ∫ x in S, U.indicator w x ∂μ :=
         (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
       _ = ∫ x in S, w x ∂μ := setIntegral_congr_fun hS (fun x hx => indicator_of_mem (hSU hx) w)
       _ = ∫ y in g '' S, f y ∂μ :=
         (integral_image_eq_integral_abs_det_fderiv_smul μ hS hd (hi.mono hSU) f).symm
       _ = ∫ y, f y ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero
         (fun y hy => notMem_support.mp (fun h => hy (hf h)))

/-- **When an unrestricted nonnegative Jacobian pullback counts just one branch.**
Under the measurable injective-branch hypotheses, suppose $f$ vanishes outside $g(S)$ and the
weighted pullback $|\det A|\,(f\circ g)$ is integrable on the whole space and nonnegative
almost everywhere outside $S$. Its whole-space integral equals $\int f$ exactly when, at
almost every point outside $S$, either $\det A(x)=0$ or $f(g(x))=0$. Here $A$ is the relative
derivative of $g$ on $S$; off $S$ it can be the actual derivative or another specified extension.
The measure is additive Haar measure on a finite-dimensional real normed space.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.7, Exercise
10.7.5, p. 138, uses a localized substitution. This equality criterion for an unrestricted
extension of the Jacobian is derived here. -/
theorem unrestricted_eq_iff (hS : MeasurableSet S) (hd : ∀ x ∈ S, HasFDerivWithinAt g (A x) S x)
    (hi : InjOn g S) (hf : support f ⊆ g '' S)
    (hw : MeasureTheory.Integrable (fun x => |(A x).det| * f (g x)) μ)
    (hn : ∀ᵐ x ∂μ.restrict Sᶜ, 0 ≤ |(A x).det| * f (g x)) :
    (∫ x, |(A x).det| * f (g x) ∂μ) = (∫ y, f y ∂μ) ↔
      ∀ᵐ x ∂μ.restrict Sᶜ, (A x).det = 0 ∨ f (g x) = 0 := by
  rw [branch_decomposition μ hS hd hi hf hw, add_eq_left]
  have he := setIntegral_eq_zero_iff_of_nonneg_ae hn hw.integrableOn
  simpa only [Filter.EventuallyEq, Pi.zero_apply, mul_eq_zero, abs_eq_zero] using he

private noncomputable abbrev chi (s : Set ℝ) := s.indicator (fun _ => (1 : ℝ))
private abbrev K := Icc (1 : ℝ) 2
private abbrev N := Icc (-2 : ℝ) (-1)

private theorem folded (x : ℝ) : |deriv (fun t : ℝ => |t|) x| * chi K |x| = chi (K ∪ N) x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [(hasDerivAt_abs_neg hn).deriv, abs_neg, abs_one, one_mul, abs_of_neg hn]
    have he : -x ∈ K ↔ x ∈ K ∪ N := by
      change (1 ≤ -x ∧ -x ≤ 2) ↔ (1 ≤ x ∧ x ≤ 2) ∨ (-2 ≤ x ∧ x ≤ -1)
      constructor
      · rintro ⟨h₁, h₂⟩; exact Or.inr ⟨by linarith, by linarith⟩
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
    by_cases h : -x ∈ K
    · exact (indicator_of_mem h _).trans (indicator_of_mem (he.mp h) (fun _ : ℝ => (1 : ℝ))).symm
    · exact (indicator_of_notMem h _).trans
        (indicator_of_notMem (he.not.mp h) (fun _ => (1 : ℝ))).symm
  · norm_num [chi, K, N, indicator_of_notMem]
  · rw [(hasDerivAt_abs_pos hp).deriv, abs_one, one_mul, abs_of_pos hp]
    have hn : x ∉ N := by intro h; linarith [h.2]
    by_cases h : x ∈ K <;> simp [chi, h, hn]

private theorem int_chi {a b : ℝ} (hab : a ≤ b) : (∫ x, chi (Icc a b) x) = b - a := by
  rw [chi, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab)]; simp

/-- **Two branches of the absolute-value fold give twice the target integral.**
Let $f$ be one on $[1,2]$ and zero elsewhere, and let $g(x)=|x|$. The support of $f$ is
$[1,2]$. On the positive half-line $g$ is smooth and injective, carries $[1,2]$ onto that
support, and has derivative one. Nevertheless, using the actual derivative wherever it exists,
$\int_{\mathbb R}|g'(x)|f(g(x))\,dx=2$ whereas $\int_{\mathbb R}f(y)\,dy=1$. The same
weighted integral restricted to the positive half-line equals one. The nondifferentiable point
at zero does not affect these Lebesgue integrals.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.7, Exercise
10.7.5, p. 138, describes a Jacobian convention outside the chosen neighborhood. This
example distinguishes zero extension from using the actual Jacobian on both branches; it
is derived here. -/
theorem absolute_fold :
    let S := Icc (1 : ℝ) 2
    let U := Ioi (0 : ℝ)
    let f := S.indicator (fun _ => (1 : ℝ))
    let g := fun x : ℝ => |x|
    tsupport f = S ∧ IsCompact S ∧ S ⊆ U ∧ InjOn g U ∧ ContDiffOn ℝ ∞ g U ∧
      g '' S = S ∧ (∀ x ∈ U, HasDerivAt g 1 x) ∧
      (∫ x, |deriv g x| * f (g x)) = 2 ∧ (∫ x, f x) = 1 ∧
      (∫ x in U, |deriv g x| * f (g x)) = 1 := by
  dsimp only
  have hs : support (chi K) = K := by
    ext x; change chi K x ≠ 0 ↔ x ∈ K
    by_cases h : x ∈ K
    · rw [chi, indicator_of_mem h]; exact iff_of_true one_ne_zero h
    · rw [chi, indicator_of_notMem h]; exact iff_of_false (not_not_intro rfl) h
  have hpos {x : ℝ} (hx : x ∈ K) : 0 < x := lt_of_lt_of_le one_pos hx.1
  have h1 : (∫ x, chi K x) = 1 := (int_chi (by norm_num : (1 : ℝ) ≤ 2)).trans (by norm_num)
  refine ⟨?_, isCompact_Icc, fun x hx => hpos hx, fun x hx y hy he => ?_, ?_, ?_,
    fun _ hx => hasDerivAt_abs_pos hx, ?_, h1, ?_⟩
  · change closure (support (chi K)) = K; rw [hs, isClosed_Icc.closure_eq]
  · simpa [abs_of_pos hx, abs_of_pos hy] using he
  · exact contDiffOn_id.congr (fun _ hx => abs_of_pos hx)
  · change (fun x : ℝ => |x|) '' K = K
    exact (image_congr (f := fun x : ℝ => |x|) (g := id) (fun _ hx => abs_of_pos (hpos hx))).trans
      (image_id K)
  · simp_rw [folded]; rw [chi, integral_indicator (measurableSet_Icc.union measurableSet_Icc)]
    have hd : Disjoint K N := disjoint_left.mpr (fun x hx hy => by linarith [hx.1, hy.2])
    rw [setIntegral_union hd measurableSet_Icc (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne), setIntegral_const, setIntegral_const,
      Real.volume_real_Icc, Real.volume_real_Icc]; norm_num
  · calc (∫ x in Ioi (0 : ℝ), |deriv (fun t : ℝ => |t|) x| * chi K |x|) =
            ∫ x in Ioi (0 : ℝ), chi K x := by
              apply setIntegral_congr_fun measurableSet_Ioi; intro x hx
              change |deriv (fun t : ℝ => |t|) x| * chi K |x| = chi K x
              rw [(hasDerivAt_abs_pos hx).deriv, abs_one, one_mul, abs_of_pos hx]
         _ = ∫ x, chi K x := setIntegral_eq_integral_of_forall_compl_eq_zero
           (fun x hx => indicator_of_notMem (fun h => hx (hpos h)) _)
         _ = 1 := h1

local notation "B" => (Box.mk (ι := Fin 1) (fun _ => (-3 : ℝ)) (fun _ => (3 : ℝ))
  (fun _ => by norm_num))

private theorem tagged_indicator {s : Set ℝ} (hs : MeasurableSet s) (hf : (frontier s).Finite)
    (hb : s ⊆ Ioc (-3 : ℝ) 3) : HasIntegral B IntegrationParams.Riemann (fun z => chi s (z 0))
      BoxAdditiveMap.volume (∫ x, chi s x) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : e ⁻¹' Ioc (-3 : ℝ) 3 = (B : Set (Fin 1 → ℝ)) := by
    ext z; change z 0 ∈ Ioc (-3 : ℝ) 3 ↔ ∀ i : Fin 1, z i ∈ Ioc (-3 : ℝ) 3
    exact ⟨fun h i => Subsingleton.elim i 0 ▸ h, fun h => h 0⟩
  have hm := volume_preserving_funUnique (Fin 1) ℝ
  have hI := hm.setIntegral_preimage_emb e.measurableEmbedding (chi s) (Ioc (-3) 3)
  change (∫ z in e ⁻¹' Ioc (-3 : ℝ) 3, chi s (z 0)) = _ at hI
  rw [he] at hI
  have hfull : (∫ x in Ioc (-3 : ℝ) 3, chi s x) = ∫ x, chi s x := by
    rw [chi, setIntegral_indicator hs, inter_eq_self_of_subset_right hb, integral_indicator hs]
  rw [← hfull, ← hI]; unfold BoxAdditiveMap.volume
  apply AEContinuous.hasBoxIntegral
  · refine ⟨1, fun z _ => ?_⟩; by_cases hz : z 0 ∈ s <;> simp [chi, hz]
  · have hc : ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt (chi s) x := by
      filter_upwards [compl_mem_ae_iff.mpr (hf.measure_zero volume)] with x hx
      exact continuousOn_const.continuousAt_indicator hx
    filter_upwards [hm.quasiMeasurePreserving.ae hc] with z hz
    exact hz.comp (continuous_apply 0).continuousAt

/-- **Tagged integral values for the two-branch fold.**
On $[-3,3]$, the indicator $f$ of $[1,2]$ has tagged Riemann integral one. For $g(x)=|x|$,
using $|g'(x)|$ on both differentiable branches, the tagged Riemann integral of
$|g'|\,(f\circ g)$ on the same interval is two. The value of the integrand at zero is zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.7, Exercise
10.7.5, p. 138, poses a compact-support change of variables with a localization convention.
The fold and the two tagged integral values are derived here. -/
theorem tagged_fold :
    let f := (Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ))
    let g := fun x : ℝ => |x|
    HasIntegral B IntegrationParams.Riemann (fun z => f (z 0)) BoxAdditiveMap.volume 1 ∧
      HasIntegral B IntegrationParams.Riemann (fun z => |deriv g (z 0)| * f (g (z 0)))
        BoxAdditiveMap.volume 2 := by
  dsimp only
  obtain ⟨-, -, -, -, -, -, -, htwo, hone, -⟩ := absolute_fold
  have hk : (frontier K).Finite := by rw [frontier_Icc (by norm_num)]; simp
  have hn : (frontier N).Finite := by rw [frontier_Icc (by norm_num)]; simp
  have hb₁ : K ⊆ Ioc (-3 : ℝ) 3 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hb₂ : N ⊆ Ioc (-3 : ℝ) 3 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfr : (frontier (K ∪ N)).Finite := (hk.union hn).subset <|
    (frontier_union_subset K N).trans (union_subset_union inter_subset_left inter_subset_right)
  constructor
  · have H := tagged_indicator (s := K) measurableSet_Icc hk hb₁
    change (∫ x, chi K x) = 1 at hone
    rw [hone] at H; exact H
  · change (∫ x, |deriv (fun t : ℝ => |t|) x| * chi K |x|) = 2 at htwo
    simp_rw [folded] at htwo
    change HasIntegral B IntegrationParams.Riemann (fun z => |deriv (fun t : ℝ => |t|) (z 0)| *
      chi K |z 0|) BoxAdditiveMap.volume 2
    simp_rw [folded]
    have H := tagged_indicator (s := K ∪ N) (measurableSet_Icc.union measurableSet_Icc)
      hfr (union_subset hb₁ hb₂)
    rw [htwo] at H; exact H

end LocalizedSubstitution
