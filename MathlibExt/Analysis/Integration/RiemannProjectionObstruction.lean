/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.BoxRiemannLebesgueCriterion
public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Instances.Irrational

/-!
# Pulling back Riemann integrands and the obstruction from projection

A differentiable left inverse preserves the null discontinuity criterion under a continuous
pullback between boxes. Projection onto a coordinate face can instead recover an arbitrary
bounded trace from an integrand with tagged integral zero.
-/

public section

open Set Filter MeasureTheory BoxIntegral
open scoped ContDiff Topology

namespace RiemannProjectionObstruction

local notation "Plane" => (Fin 2 → ℝ)
local notation "RI" => IntegrationParams.Riemann
local notation "vol" => BoxAdditiveMap.volume

/-- **Riemann integrability under a continuous substitution with a differentiable left inverse.**
Let $I$ and $J$ be nondegenerate boxes in $\mathbb R^n$. Suppose $g$ is continuous on the
closed box $\bar I$, takes it into $\bar J$, and has a left inverse $h$ on $\bar I$ that is
Fréchet differentiable relative to $\bar J$. If $f$ is tagged Riemann integrable on $J$,
then $f\circ g$ is tagged Riemann integrable on $I$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.4, Exercise 10.4.8(a), p. 122, for a $C^1$ diffeomorphism of open neighborhoods. The
relative left-inverse hypotheses and tagged formulation are derived here. -/
theorem integrable_comp_of_left_inverse {n : ℕ} {I J : Box (Fin n)} {f : (Fin n → ℝ) → ℝ}
    {g h : (Fin n → ℝ) → (Fin n → ℝ)} (hf : BoxIntegral.Integrable J RI f vol)
    (hg : ContinuousOn g (Box.Icc I))
    (hm : MapsTo g (Box.Icc I) (Box.Icc J)) (hi : LeftInvOn h g (Box.Icc I))
    (hd : DifferentiableOn ℝ h (Box.Icc J)) : BoxIntegral.Integrable I RI (f ∘ g) vol := by
  obtain ⟨C, hC⟩ := exists_forall_abs_le_of_integrable_riemann hf
  apply (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero
    ⟨C, fun x hx => hC _ (hm hx)⟩).mpr
  let N := {y ∈ Box.Icc J | ¬ ContinuousWithinAt f (Box.Icc J) y}
  have hN : volume N = 0 := volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hf
  have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hd.mono (show N ⊆ Box.Icc J from fun _ hy => hy.1)) hN
  apply measure_mono_null _ hnull
  rintro x ⟨hx, hn⟩; refine ⟨g x, ⟨hm hx, fun hc => hn (hc.comp (hg x hx) hm)⟩, hi hx⟩

local notation "Q" => (Box.mk (ι := Fin 2) 0 1 (fun _ => zero_lt_one))
local notation "face" => (Set.ofPred (fun z : Plane => z 1 = 0))
local notation "proj" => (fun z : Plane => Function.update z (1 : Fin 2) (0 : ℝ))

/-- **Arbitrary bounded traces on a face of the unit square.**
For every bounded real function $u$ on $\mathbb R$, put $F(x,y)=u(x)$ for $y=0$ and zero
otherwise. Its tagged Riemann integral on the unit square is zero. Pulling it back by the
projection $(x,y)\mapsto(x,0)$ gives $u(x)$ everywhere; no measurability of $u$ is needed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.4, Exercise
10.4.8(b), p. 122, suggests projection onto the lower edge of the unit square. Realizing an
arbitrary bounded trace by an integrand with integral zero is derived here. -/
theorem bounded_face_trace {u : ℝ → ℝ} (hb : ∃ C : ℝ, ∀ x, |u x| ≤ C) :
    let F := (face).indicator (fun z : Plane => u (z 0))
    HasIntegral Q RI F vol 0 ∧ ∀ z : Plane, F (proj z) = u (z 0) := by
  classical
  let F := (face).indicator (fun z : Plane => u (z 0))
  have hae : ∀ᵐ z : Plane ∂volume, z 1 ≠ 0 := Measure.ae_eval_ne (fun _ : Fin 2 => volume) 1 0
  have closed : IsClosed face := isClosed_eq (continuous_apply _) continuous_const
  have zero_off {z : Plane} (hz : z 1 ≠ 0) : F =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [closed.isOpen_compl.mem_nhds hz] with w hw using indicator_of_notMem hw _
  have hcont : ∀ᵐ z ∂volume, ContinuousAt F z := hae.mono fun z hz =>
    continuousAt_const.congr_of_eventuallyEq (zero_off hz)
  have h0 : (∫ z in Q, F z) = 0 := integral_eq_zero_of_ae <|
    (ae_restrict_of_ae hae).mono (fun z hz => indicator_of_notMem hz _)
  obtain ⟨C, hC⟩ := hb
  have H := AEContinuous.hasBoxIntegral (I := Q) (volume : Measure (Plane)) (f := F)
    (show ∃ M : ℝ, ∀ z ∈ Box.Icc Q, ‖F z‖ ≤ M from ⟨max 0 C, fun z _ => by
      by_cases hz : z ∈ face
      · simpa only [F, indicator_of_mem hz, Real.norm_eq_abs] using
          (hC (z 0)).trans (le_max_right 0 C)
      · simp [F, hz]⟩) hcont RI
  rw [h0] at H
  refine ⟨H, fun z => ?_⟩
  rw [indicator_of_mem (show proj z ∈ face from Function.update_self ..)]
  simp [Function.update]

private theorem no_column_limit {g : ℝ → ℝ} (h₁ : ∀ q : ℚ, g q = 1)
    (h₀ : ∀ t, Irrational t → g t = 0) (x : ℝ) : ¬ ContinuousAt g x := by
  intro hc
  have h (s : Set ℝ) (hs : Dense s) (v : ℝ) (he : ∀ t ∈ s, g t = v) : g x = v :=
    (closure_minimal (image_subset_iff.mpr he) isClosed_singleton : closure (g '' s) ⊆ {v})
      (hc.continuousWithinAt.mem_closure_image (hs x))
  have hr : g x = 1 := h _ Rat.denseRange_cast 1 (by rintro _ ⟨q, rfl⟩; exact h₁ q)
  exact one_ne_zero (hr.symm.trans (h _ dense_irrational 0 h₀))

/-- **A smooth projection destroys tagged Riemann integrability.**
There exists a real function with tagged Riemann integral zero on $[0,1]^2$ whose composition
with $(x,y)\mapsto(x,0)$ is not tagged Riemann integrable on that square. The projection is
smooth, maps the closed square into itself, and is not injective even on the closed square.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.4, Exercise 10.4.8(b), p. 122. The projection is the printed hint; the bounded trace using
rational abscissas and the zero integral of the original function are derived here. -/
theorem noninjective_projection : ContDiff ℝ ∞ proj ∧ MapsTo proj (Box.Icc Q) (Box.Icc Q) ∧
    ¬ InjOn proj (Box.Icc Q) ∧ ∃ F : Plane → ℝ, HasIntegral Q RI F vol 0 ∧
      ¬ BoxIntegral.Integrable Q RI (F ∘ proj) vol := by
  classical
  let u := (range ((↑) : ℚ → ℝ)).indicator (fun _ => (1 : ℝ))
  have h := bounded_face_trace (u := u) ⟨1, fun x => by
    by_cases hx : x ∈ range ((↑) : ℚ → ℝ) <;> simp [u, hx]⟩
  refine ⟨?_, ?_, ?_, _, h.1, ?_⟩
  · apply contDiff_pi.mpr; intro i; fin_cases i
    · simp only [Fin.zero_eta, Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1)]
      exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0
    · simp only [Fin.mk_one, Function.update_self]; exact contDiff_const
  · intro z hz
    change (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ 1) at hz
    constructor <;> intro i <;> fin_cases i <;> simp [Function.update, hz.1, hz.2]
  · intro hi
    have ha : (![0, 0] : Plane) ∈ Box.Icc Q := by
      constructor <;> intro i <;> fin_cases i <;> norm_num
    have hb : (![0, 1] : Plane) ∈ Box.Icc Q := by
      constructor <;> intro i <;> fin_cases i <;> norm_num
    have he := hi ha hb (by funext i; fin_cases i <;> simp [Function.update])
    have H := congrFun he 1; norm_num at H
  · intro hint
    have H := volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hint
    let U := (univ : Set (Fin 2)).pi (fun _ => Ioo (0 : ℝ) 1)
    have hop : IsOpen U := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
    have hp : 0 < volume U := hop.measure_pos volume ⟨fun _ => 1 / 2, fun _ _ => by norm_num⟩
    have hsub : U ⊆ Box.Icc Q := fun z hz =>
      ⟨fun i => (hz i trivial).1.le, fun i => (hz i trivial).2.le⟩
    apply hp.ne' (measure_mono_null (s := U) _ H)
    intro z hz; refine ⟨hsub hz, fun hc => ?_⟩
    have hm : Continuous (fun t : ℝ => Function.update z (0 : Fin 2) t) :=
      continuous_const.update _ continuous_id
    have hh := (hc.continuousAt (mem_of_superset (hop.mem_nhds hz) hsub)).comp_of_eq
      hm.continuousAt (Function.update_eq_self 0 z)
    have he (t : ℝ) := h.2 (Function.update z (0 : Fin 2) t)
    simp only [Function.update_self] at he
    apply no_column_limit (g := u) (fun q => indicator_of_mem (mem_range_self q) _) (fun _ hi =>
      indicator_of_notMem hi _) (z 0)
    exact hh.congr (Eventually.of_forall he)

end RiemannProjectionObstruction
