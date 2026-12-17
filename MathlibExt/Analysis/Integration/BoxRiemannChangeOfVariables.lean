/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Analysis.Integration.BoxRiemannLebesgueCriterion

/-!
# Pulling back Riemann integrands under a regular substitution

A nonvanishing Jacobian ensures that exceptional sets in the image do not acquire positive
volume in the source. This controls the discontinuities of the unweighted pullback as well as
those of the Jacobian-weighted integrand.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace BoxIntegral

variable {n : ℕ}
local notation "E" => (Fin n → ℝ)

private theorem ae_pullback_of_regular {K : Set E} (hK : MeasurableSet K) {g : E → E}
    {A : E → E →L[ℝ] E} (hA : ∀ x ∈ K, HasFDerivWithinAt g (A x) K x) (hi : InjOn g K)
    (hn : ∀ x ∈ K, (A x).det ≠ 0) {p : E → Prop} (hp : ∀ᵐ y ∂volume.restrict (g '' K), p y) :
    ∀ᵐ x ∂volume.restrict K, p (g x) := by
  let ρ (x : E) := ENNReal.ofReal |(A x).det|
  have hρ : AEMeasurable ρ (volume.restrict K) :=
    aemeasurable_ofReal_abs_det_fderivWithin volume hK hA
  have hcont : ContinuousOn g K := fun x hx => (hA x hx).continuousWithinAt
  have hg : AEMeasurable g ((volume.restrict K).withDensity ρ) :=
    (hcont.aemeasurable hK).mono_ac (withDensity_absolutelyContinuous _ _)
  have H : ∀ᵐ x ∂(volume.restrict K).withDensity ρ, p (g x) := by
    apply ae_of_ae_map hg
    simpa only [ρ, map_withDensity_abs_det_fderiv_eq_addHaar volume hK.nullMeasurableSet hA hi]
      using hp
  filter_upwards [(ae_withDensity_iff' hρ).mp H, ae_restrict_mem hK] with x hx hxK using
    hx (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hn x hxK))).ne'

private theorem ae_cont_indicator_of_closed {K : Set E} (hK : IsClosed K)
    (hfr : volume (frontier K) = 0) {f : E → ℝ}
    (hf : ∀ᵐ x ∂volume.restrict K, ContinuousWithinAt f K x) :
    ∀ᵐ x ∂volume, ContinuousAt (K.indicator f) x := by
  filter_upwards [(ae_restrict_iff' hK.measurableSet).mp hf, compl_mem_ae_iff.mpr hfr] with x hx hb
  by_cases hxK : x ∈ K
  · have hN := mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier hxK).mpr hb)
    apply ((hx hxK).continuousAt hN).congr_of_eventuallyEq
    filter_upwards [hN] with y hy using indicator_of_mem hy f
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy using indicator_of_notMem hy f

private theorem indicator_box_integral {K : Set E} (hK : MeasurableSet K) {I : Box (Fin n)}
    (hsub : K ⊆ Box.Icc I) {f : E → ℝ} (hbd : ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C)
    (hae : ∀ᵐ x ∂volume, ContinuousAt (K.indicator f) x) :
    HasIntegral I IntegrationParams.Riemann (K.indicator f) BoxAdditiveMap.volume
      (∫ x in K, f x) := by
  obtain ⟨C, hC⟩ := hbd
  have hi := AEContinuous.hasBoxIntegral (I := I) (volume : Measure E) (f := K.indicator f)
    (show ∃ C' : ℝ, ∀ x ∈ Box.Icc I, ‖K.indicator f x‖ ≤ C' from ⟨max 0 C, by
      intro x _; by_cases hx : x ∈ K
      · simpa only [indicator_of_mem hx] using (hC x hx).trans (le_max_right 0 C)
      · simp [indicator_of_notMem hx]⟩) hae IntegrationParams.Riemann
  have eq_int : (∫ x in I, K.indicator f x) = ∫ x in K, f x := by
    rw [setIntegral_congr_set I.coe_ae_eq_Icc, integral_indicator hK,
      Measure.restrict_restrict_of_subset hsub]
  rw [← eq_int]
  exact hi

private theorem pullback_ae_continuous {K : Set E} (hK : IsCompact K)
    {g : E → E} {A : E → E →L[ℝ] E} (hA : ∀ x ∈ K, HasFDerivWithinAt g (A x) K x)
    (hi : InjOn g K) (hn : ∀ x ∈ K, (A x).det ≠ 0) {f : E → ℝ}
    (hc : ∀ᵐ y ∂volume, ContinuousAt ((g '' K).indicator f) y) :
    ∀ᵐ x ∂volume.restrict K, ContinuousWithinAt (fun t => f (g t)) K x := by
  have hp := ae_pullback_of_regular hK.measurableSet hA hi hn (ae_restrict_of_ae hc)
  filter_upwards [hp, ae_restrict_mem hK.measurableSet] with x hx hxK
  apply (hx.comp_continuousWithinAt (hA x hxK).continuousWithinAt).congr
  · intro y hy; simp [indicator_of_mem (mem_image_of_mem g hy)]
  · simp [indicator_of_mem (mem_image_of_mem g hxK)]

/-- **Riemann integrability of an unweighted pullback.**
Let $K\subseteq\mathbb R^n$ be compact with Lebesgue-null boundary and contained in the closed
box $\bar I$, where $I$ has nondegenerate sides. Let $g$ be injective on $K$ with relative
Fréchet derivative $A(x)$ at every $x\in K$, and suppose $\det A(x)\ne0$ on $K$. Suppose $f$ is
bounded on $g(K)$ and its zero extension from $g(K)$ is continuous Lebesgue-almost everywhere in
the ambient space. Then the zero extension of $f\circ g$ from $K$ has a tagged Riemann integral
on $I$, equal to its Lebesgue integral over $K$. Tags lie in the closed cells; the sums are
weighted by Lebesgue volume and the mesh shrinks uniformly.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.7, Theorem
10.7.2, p. 134, and §10.4, Theorem 10.4.3, p. 118. The source assumes Riemann integrability on
the image and a $C^1$ substitution on an open neighbourhood. The formulation using the null
discontinuity criterion and relative derivatives on $K$ is derived here. -/
theorem hasIntegral_riemann_pullback_of_regular {K : Set E} (hK : IsCompact K)
    (hfr : volume (frontier K) = 0) {I : Box (Fin n)} (hsub : K ⊆ Box.Icc I)
    {g : E → E} {A : E → E →L[ℝ] E} (hA : ∀ x ∈ K, HasFDerivWithinAt g (A x) K x)
    (hi : InjOn g K) (hn : ∀ x ∈ K, (A x).det ≠ 0) {f : E → ℝ}
    (hb : ∃ C : ℝ, ∀ y ∈ g '' K, ‖f y‖ ≤ C)
    (hc : ∀ᵐ y ∂volume, ContinuousAt ((g '' K).indicator f) y) :
    HasIntegral I IntegrationParams.Riemann (K.indicator (fun x => f (g x))) BoxAdditiveMap.volume
      (∫ x in K, f (g x)) := by
  obtain ⟨C, hC⟩ := hb
  exact indicator_box_integral hK.measurableSet hsub ⟨C, fun x hx => hC _ ⟨x, hx, rfl⟩⟩
    (ae_cont_indicator_of_closed hK.isClosed hfr (pullback_ae_continuous hK hA hi hn hc))

/-- **Change of variables for tagged Riemann integrals.**
Let $K\subseteq\mathbb R^n$ be compact with Lebesgue-null boundary. Let $g$ be injective on
$K$, with relative Fréchet derivative $A(x)$ on $K$ whose determinant $J(x)$ is continuous and
nonzero there. Let $I,J'$ be nondegenerate boxes with closures containing $K,g(K)$ respectively.
Suppose $f$ is bounded on $g(K)$ and its zero extension therefrom is continuous Lebesgue-almost
everywhere in the ambient space. The zero extension of $x\mapsto |J(x)|f(g(x))$ from $K$ then
has Riemann integral on $I$ equal to the Riemann integral on $J'$ of the zero extension of $f$
from $g(K)$. Both integrals use uniformly shrinking tagged partitions, tags in closed cells and
Lebesgue volume weights.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.7, Theorem
10.7.2, p. 134, and §10.4, Theorem 10.4.3, p. 118. The source assumes an injective $C^1$ map
on an open neighbourhood, with a Riemann-integrable image function; the tagged-box formulation
with the explicit Lebesgue criterion and continuous Jacobian determinant is derived here. -/
theorem hasIntegral_riemann_substitution_of_regular {K : Set E} (hK : IsCompact K)
    (hfr : volume (frontier K) = 0) {I J : Box (Fin n)} (hI : K ⊆ Box.Icc I)
    {g : E → E} {A : E → E →L[ℝ] E} (hA : ∀ x ∈ K, HasFDerivWithinAt g (A x) K x)
    (hi : InjOn g K) (hn : ∀ x ∈ K, (A x).det ≠ 0) (hJ : g '' K ⊆ Box.Icc J)
    (hcont : ContinuousOn (fun x => (A x).det) K) {f : E → ℝ}
    (hb : ∃ C : ℝ, ∀ y ∈ g '' K, ‖f y‖ ≤ C)
    (hc : ∀ᵐ y ∂volume, ContinuousAt ((g '' K).indicator f) y) :
    HasIntegral I IntegrationParams.Riemann (K.indicator (fun x => |(A x).det| * f (g x)))
      BoxAdditiveMap.volume (integral J IntegrationParams.Riemann ((g '' K).indicator f)
        BoxAdditiveMap.volume) := by
  have hT := hK.image_of_continuousOn (fun x hx => (hA x hx).continuousWithinAt)
  rw [(indicator_box_integral hT.measurableSet hJ hb hc).integral_eq,
    integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet hA hi]
  obtain ⟨C, hC⟩ := hb
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hcont.abs
  apply indicator_box_integral hK.measurableSet hI
  · exact ⟨D * max C 0, fun x hx => by
      rw [norm_mul]
      exact mul_le_mul (hD x hx) ((hC _ ⟨x, hx, rfl⟩).trans (le_max_left ..)) (norm_nonneg _) (by
        exact (norm_nonneg _).trans (hD x hx))⟩
  · apply ae_cont_indicator_of_closed hK.isClosed hfr
    filter_upwards [pullback_ae_continuous hK hA hi hn hc, ae_restrict_mem hK.measurableSet]
      with x hx hxK using (hcont.abs x hxK).mul hx

/-- **Riemann substitution on a compact Jordan measurable set.**
Let $U\subseteq\mathbb R^n$ be open, $K\subseteq U$ compact with null boundary, and $g$ an
injective $C^1$ map on $U$ whose Jacobian determinant does not vanish on $K$. Suppose $f$ is
bounded on $g(K)$ and its zero extension from $g(K)$ is continuous almost everywhere. Given
nondegenerate boxes with closures containing $K$ and $g(K)$ respectively, $f\circ g$ is Riemann
integrable on the source, and the integral there of $|\det Dg| (f\circ g)$ equals that of $f$ on
the image. Integration over a set means integration of its zero extension on the enclosing box,
using ordinary tagged Riemann integrals with Lebesgue volume weights.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.7, Theorem
10.7.2, p. 134; the image integrability hypothesis is expressed by the boundedness and null
discontinuity criterion in §10.4, Theorem 10.4.3, p. 118. The boxes here have nondegenerate sides
and the integrals are defined by tagged sums rather than by Darboux sums. -/
theorem riemann_substitution_of_contDiffOn {U K : Set E} (hU : IsOpen U) (hKU : K ⊆ U)
    (hK : IsCompact K) (hfr : volume (frontier K) = 0) {g : E → E}
    (hg : ContDiffOn ℝ 1 g U) (hi : InjOn g U) (hn : ∀ x ∈ K, (fderiv ℝ g x).det ≠ 0)
    {I J : Box (Fin n)} (hI : K ⊆ Box.Icc I) (hJ : g '' K ⊆ Box.Icc J) {f : E → ℝ}
    (hb : ∃ C : ℝ, ∀ y ∈ g '' K, ‖f y‖ ≤ C)
    (hc : ∀ᵐ y ∂volume, ContinuousAt ((g '' K).indicator f) y) :
    Integrable I IntegrationParams.Riemann (K.indicator (fun x => f (g x))) BoxAdditiveMap.volume ∧
    integral I IntegrationParams.Riemann
        (K.indicator (fun x => |(fderiv ℝ g x).det| * f (g x))) BoxAdditiveMap.volume =
      integral J IntegrationParams.Riemann ((g '' K).indicator f) BoxAdditiveMap.volume := by
  have hA (x) (hx : x ∈ K) : HasFDerivWithinAt g (fderiv ℝ g x) K x :=
    (((hg x (hKU hx)).contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt one_ne_zero
      ).hasFDerivAt.hasFDerivWithinAt
  have hD : ContinuousOn (fun x => (fderiv ℝ g x).det) K :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  exact ⟨(hasIntegral_riemann_pullback_of_regular hK hfr hI hA (hi.mono hKU) hn hb hc).integrable,
    (hasIntegral_riemann_substitution_of_regular hK hfr hI hA (hi.mono hKU) hn hJ hD hb hc
      ).integral_eq⟩

/-- **Tagged substitution for a compactly supported function on one injective neighborhood.**
Let $g$ be $C^1$ and injective on an open neighborhood $U$ of a compact set $S$, with
nonzero Jacobian determinant on $S$. Let $f$ be tagged Riemann integrable on a box whose
interior contains its topological support $g(S)$. On any box whose closure contains $S$,
the weighted pullback $|\det Dg|\,(f\circ g)$ on $U$, extended by zero off $U$, has tagged
Riemann integral equal to the target integral of $f$. No null-boundary assumption on $S$ is needed.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.7, Exercise 10.7.5, p. 138. The Jacobian weight is taken to vanish off $U$. -/
theorem hasIntegral_localized_compact_support {g : E → E} {f : E → ℝ} {S U : Set E}
    {I J : Box (Fin n)}
    (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) (hi : InjOn g U)
    (hg : ContDiffOn ℝ 1 g U) (hdet : ∀ x ∈ S, (fderiv ℝ g x).det ≠ 0)
    (hK : g '' S = tsupport f) (hI : S ⊆ Box.Icc I) (hJ : tsupport f ⊆ Box.Ioo J)
    (hf : BoxIntegral.Integrable J IntegrationParams.Riemann f BoxAdditiveMap.volume) :
    HasIntegral I IntegrationParams.Riemann (U.indicator (fun x ↦ |(fderiv ℝ g x).det| * f (g x)))
      BoxAdditiveMap.volume (integral J IntegrationParams.Riemann f BoxAdditiveMap.volume) := by
  have hd (x : E) (hx : x ∈ S) :=
    ((hg x (hSU hx)).contDiffAt (hU.mem_nhds (hSU hx))).differentiableAt one_ne_zero
  have hdS (x : E) (hx : x ∈ S) : HasFDerivWithinAt g (fderiv ℝ g x) S x :=
    (hd x hx).hasFDerivAt.hasFDerivWithinAt
  have hDc : ContinuousOn (fun x ↦ (fderiv ℝ g x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hU le_rfl)
  obtain ⟨C, hC⟩ := exists_forall_abs_le_of_integrable_riemann hf
  have hc : ∀ᵐ y ∂volume, ContinuousAt f y := by
    have hn := volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hf
    filter_upwards [compl_mem_ae_iff.mpr hn] with y hy
    by_cases h : y ∈ tsupport f
    · have ho : IsOpen (Box.Ioo J) := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
      have hN : Box.Icc J ∈ 𝓝 y := mem_of_superset (ho.mem_nhds (hJ h)) J.Ioo_subset_Icc
      have hc' : ContinuousWithinAt f (Box.Icc J) y := by
        by_contra H; exact hy ⟨mem_of_mem_nhds hN, H⟩
      exact hc'.continuousAt hN
    · exact (HasFDerivAt.of_notMem_tsupport (𝕜 := ℝ) h).continuousAt
  have hf0 : Function.support f ⊆ g '' S := hK ▸ subset_tsupport f
  let w (x : E) := |(fderiv ℝ g x).det| * f (g x)
  have hzero {x : E} (hxU : x ∈ U) (hx : x ∉ S) : w x = 0 := by
    apply mul_eq_zero_of_right; apply Function.notMem_support.mp; intro h
    obtain ⟨s, hs, he⟩ := hf0 h
    exact hx (hi (hSU hs) hxU he ▸ hs)
  have heq : U.indicator w = S.indicator w := by
    funext x; by_cases h : x ∈ S
    · simp [h, hSU h]
    · by_cases hu : x ∈ U <;> simp [h, hu, hzero]
  have hcw : ∀ᵐ x ∂volume, ContinuousAt (S.indicator w) x := by
    have hp := ae_pullback_of_regular hS.measurableSet hdS (hi.mono hSU) hdet (ae_restrict_of_ae hc)
    filter_upwards [(ae_restrict_iff' hS.measurableSet).mp hp] with x hx
    by_cases h : x ∈ S
    · have hN := hU.mem_nhds (hSU h)
      have hfC : ContinuousAt w x :=
        ((hDc x (hSU h)).continuousAt hN).abs.mul ((hx h).comp (hd x h).continuousAt)
      apply hfC.congr_of_eventuallyEq
      filter_upwards [hN] with z hz
      by_cases hs : z ∈ S <;> simp [hs, hzero, hz]
    · apply continuousAt_const.congr_of_eventuallyEq (f := fun _ ↦ (0 : ℝ))
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds h] with z hz using indicator_of_notMem hz w
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (hDc.abs.mono hSU)
  have hb : ∃ B, ∀ x ∈ S, ‖w x‖ ≤ B := by
    refine ⟨D * max C 0, fun x hx ↦ ?_⟩
    rw [show w x = _ from rfl, norm_mul]
    apply mul_le_mul (hD x hx) _ (norm_nonneg _) ((norm_nonneg _).trans (hD x hx))
    exact (hC _ (J.Ioo_subset_Icc (hJ (hK ▸ mem_image_of_mem g hx)))).trans (le_max_left ..)
  have hff : (tsupport f).indicator f = f := by
    funext y; by_cases hy : y ∈ tsupport f
    · exact indicator_of_mem hy f
    · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]
  have htag := indicator_box_integral (isClosed_tsupport f).measurableSet
    (hJ.trans J.Ioo_subset_Icc)
    (f := f) ⟨C, fun y hy ↦ hC y (J.Ioo_subset_Icc (hJ hy))⟩ (hff.symm ▸ hc)
  rw [hff] at htag
  rw [heq, htag.integral_eq, ← hK,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS.measurableSet hdS (hi.mono hSU)]
  exact indicator_box_integral hS.measurableSet hI hb hcw

end BoxIntegral
