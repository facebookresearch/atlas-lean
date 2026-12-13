/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Chemostat
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Topology.Order.IntermediateValue

/-!
# Global feedback stabilization of the chemostat with mortality

This module proves `global_feedback_stabilization`. For `p₀ > 0`, a mortality rate `b ≥ 0`, a
bounded `C¹` growth rate `μ` on `[0, ∞)` that is zero at zero and positive on `(0, ∞)`, a
target dilution `Dstar > 0` and an equilibrium `(Xstar, Sstar)` at that dilution with
`Xstar > 0` and `0 < Sstar < Sin`, and `p₀ μ(S) > b` on `[Sstar, Sin]`: for every `δ > 0` and
`0 ≤ α < 1`, `feedback` is positive and locally Lipschitz on `stateSpace Sin`, the target is an
equilibrium of `closedLoopField`, forward solutions from `stateSpace Sin` exist, are unique and
stay there, solutions on every finite interval stay there too, and the target is Lyapunov stable
and attracts every forward solution. If `α > 0`, it is locally exponentially stable in the
maximum norm. For `b = 0` the feedback is `p₀ μ(S) X / Xstar`, and for `p₀ = 1` it is
`μ(S) X / Xstar`.

## Proof

Write `w = X / (Sin - S)`. Along the closed loop `|S - Sstar|` does not increase and
`w' = w (p₀ μ(S) - b - μ(S) w)`. Barriers keep every solution in a compact subset of
`stateSpace Sin` on each finite interval, which gives existence through the maximal-solution
exit theorem; uniqueness follows from local Lipschitz continuity. The substrate is monotone and
converges to `Sstar`: any other limit would make a bounded quantity grow linearly. Near the
target, `V = (S - Sstar)² + c (w - Xstar / (Sin - Sstar))²` decays exponentially for a small
`c > 0`, which gives Lyapunov stability, local exponential stability and attraction.

## References

* I. Karafyllis, E. Loko, M. Krstić and A. Chaillet, "Global Stabilization of Chemostats with
  Nonzero Mortality and Substrate Dynamics", arXiv:2502.09310v1 (2025), feedback law (10) and
  Theorem 1. The proof is derived here; it uses a different Lyapunov function from the paper's.
-/

@[expose] public section

namespace WantedExt.Biology.ChemostatFeedbackStabilizationWanted

open Filter Set
open scoped Topology

/-- Biomass is positive and substrate lies strictly between zero and the feed concentration. -/
def stateSpace (Sin : ℝ) : Set (Fin 2 → ℝ) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < Sin}

/-- The dilution feedback at a state with biomass `X = x 0` and substrate `S = x 1`: the dilution
`D(X, S) = Dstar μ(S) X / (μ(Sstar) Xstar)`, plus
`δ b μ(Sstar)^(-(1 + α)) |μ(S) - μ(Sstar)|^(1 + α)` when `S ≤ Sstar`. Karafyllis, Loko, Krstić and
Chaillet give this law as their equation (10), for `δ > 0`, `α ∈ [0, 1)`, `b ≥ 0` and an
equilibrium (2) with `Dstar > 0`. -/
noncomputable def feedback (μ : ℝ → ℝ) (b Dstar Xstar Sstar δ α : ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  Dstar * μ (x 1) * x 0 / (μ Sstar * Xstar) +
    δ * b / Real.rpow (μ Sstar) (1 + α) *
      Real.rpow |μ (x 1) - μ Sstar| (1 + α) * (if x 1 ≤ Sstar then 1 else 0)

/-- The existing chemostat field with growth `p₀ μ`, yield `p₀`, feedback dilution,
and biomass mortality `b X`. -/
noncomputable def closedLoopField (μ : ℝ → ℝ) (p₀ b Sin Dstar Xstar Sstar δ α : ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Domains.Biology.Dynamics.Chemostat.vectorField (fun S ↦ p₀ * μ S)
    (feedback μ b Dstar Xstar Sstar δ α x) Sin p₀ x - ![b * x 0, 0]

/-! ### The feedback in other terms -/

/-- The extra dilution
$u(s) = \delta b\, \mu(S^*)^{-(1+\alpha)}\, |\mu(s) - \mu(S^*)|^{1+\alpha}$ for $s \le S^*$,
and $0$ for $s > S^*$: the second term of `feedback`. -/
private noncomputable def extra (μ : ℝ → ℝ) (b Sstar δ α s : ℝ) : ℝ :=
  δ * b / Real.rpow (μ Sstar) (1 + α) * Real.rpow |μ s - μ Sstar| (1 + α) *
    (if s ≤ Sstar then 1 else 0)

/-- The feedback is $k \mu(S) X + u(S)$ with $k = D^* / (\mu(S^*) X^*)$. -/
private theorem feedback_eq (μ : ℝ → ℝ) (b Dstar Xstar Sstar δ α : ℝ) (x : Fin 2 → ℝ) :
    feedback μ b Dstar Xstar Sstar δ α x =
      Dstar / (μ Sstar * Xstar) * μ (x 1) * x 0 + extra μ b Sstar δ α (x 1) := by
  unfold feedback extra
  ring

/-- The biomass component of the closed-loop field. -/
private theorem closedLoopField_zero (μ : ℝ → ℝ) (p₀ b Sin Dstar Xstar Sstar δ α : ℝ)
    (x : Fin 2 → ℝ) : closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α x 0 =
      (p₀ * μ (x 1) - b - feedback μ b Dstar Xstar Sstar δ α x) * x 0 := by
  simp [closedLoopField]
  ring

/-- The substrate component of the closed-loop field, for $p_0 \ne 0$. -/
private theorem closedLoopField_one (μ : ℝ → ℝ) {p₀ : ℝ} (hp₀ : p₀ ≠ 0)
    (b Sin Dstar Xstar Sstar δ α : ℝ) (x : Fin 2 → ℝ) :
    closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α x 1 =
      feedback μ b Dstar Xstar Sstar δ α x * (Sin - x 1) - μ (x 1) * x 0 := by
  simp [closedLoopField]
  field_simp

/-- The extra dilution is nonnegative for $\delta, b \ge 0$ and $\mu(S^*) > 0$. -/
private theorem extra_nonneg {μ : ℝ → ℝ} {b Sstar δ α : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hμ : 0 < μ Sstar) (s : ℝ) : 0 ≤ extra μ b Sstar δ α s := by
  unfold extra
  have h1 : 0 ≤ Real.rpow (μ Sstar) (1 + α) := Real.rpow_nonneg hμ.le _
  have h2 : 0 ≤ Real.rpow |μ s - μ Sstar| (1 + α) := Real.rpow_nonneg (abs_nonneg _) _
  have h3 : (0 : ℝ) ≤ if s ≤ Sstar then 1 else 0 := by split_ifs <;> norm_num
  have := div_nonneg (mul_nonneg hδ hb) h1
  positivity

/-- The extra dilution vanishes above $S^*$. -/
private theorem extra_of_lt {μ : ℝ → ℝ} {b Sstar δ α s : ℝ} (hs : Sstar < s) :
    extra μ b Sstar δ α s = 0 := by
  simp [extra, not_le.2 hs]

/-- The extra dilution vanishes at $S^*$, for $\alpha \ge 0$. -/
private theorem extra_self {μ : ℝ → ℝ} {b Sstar δ α : ℝ} (hα : 0 ≤ α) :
    extra μ b Sstar δ α Sstar = 0 := by
  have : (0 : ℝ) ^ (1 + α) = 0 := Real.zero_rpow (by linarith)
  simp [extra, Real.rpow_eq_pow, this]

/-- The extra dilution through $\min(s, S^*)$:
$u(s) = c\, |\mu(\min(s, S^*)) - \mu(S^*)|^{1+\alpha}$. -/
private theorem extra_eq_min {μ : ℝ → ℝ} {b Sstar δ α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    extra μ b Sstar δ α s = δ * b / Real.rpow (μ Sstar) (1 + α) *
      Real.rpow |μ (min s Sstar) - μ Sstar| (1 + α) := by
  have h0 : (0 : ℝ) ^ (1 + α) = 0 := Real.zero_rpow (by linarith)
  rcases le_or_gt s Sstar with h | h
  · simp [extra, h]
  · simp [extra, not_le.2 h, min_eq_right h.le, Real.rpow_eq_pow, h0]

/-- The extra dilution is positive below or at $S^*$ where $\mu(s) \ne \mu(S^*)$, for
$\delta, b > 0$. -/
private theorem extra_pos {μ : ℝ → ℝ} {b Sstar δ α s : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hμ : 0 < μ Sstar) (hs : s ≤ Sstar) (hne : μ s ≠ μ Sstar) : 0 < extra μ b Sstar δ α s := by
  simp only [extra, hs, ↓reduceIte, mul_one]
  have h1 : 0 < Real.rpow (μ Sstar) (1 + α) := Real.rpow_pos_of_pos hμ _
  have h2 : 0 < Real.rpow |μ s - μ Sstar| (1 + α) :=
    Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hne)) _
  have := div_pos (mul_pos hδ hb) h1
  positivity

/-! ### Local Lipschitz continuity -/

/-- A composition of locally Lipschitz maps is locally Lipschitz. -/
private theorem locallyLipschitzOn_comp {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {s : Set α} {t : Set β} {f : β → γ}
    {g : α → β} (hf : LocallyLipschitzOn t f) (hg : LocallyLipschitzOn s g)
    (hst : MapsTo g s t) : LocallyLipschitzOn s (f ∘ g) := by
  intro x hx
  obtain ⟨Kf, u, hu, hKf⟩ := hf (hst hx)
  obtain ⟨Kg, v, hv, hKg⟩ := hg hx
  have hxv : x ∈ v := mem_of_mem_nhdsWithin hx hv
  have hcont : ContinuousWithinAt g s x := (hKg.continuousOn x hxv).mono_of_mem_nhdsWithin hv
  have hpre : g ⁻¹' u ∈ 𝓝[s] x := hcont.tendsto_nhdsWithin hst hu
  exact ⟨Kf * Kg, v ∩ g ⁻¹' u, inter_mem hv hpre,
    hKf.comp (hKg.mono inter_subset_left) fun y hy => hy.2⟩

/-- A product of locally Lipschitz real functions is locally Lipschitz. -/
private theorem locallyLipschitzOn_mul {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f g : α → ℝ} (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s fun x => f x * g x := by
  intro x hx
  obtain ⟨Kf, u, hu, hKf⟩ := hf hx
  obtain ⟨Kg, v, hv, hKg⟩ := hg hx
  have hxu : x ∈ u := mem_of_mem_nhdsWithin hx hu
  have hxv : x ∈ v := mem_of_mem_nhdsWithin hx hv
  set w := u ∩ v ∩ Metric.ball x 1
  have hw : w ∈ 𝓝[s] x :=
    inter_mem (inter_mem hu hv) (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x one_pos))
  set Bf := |f x| + Kf
  set Bg := |g x| + Kg
  have hbf : ∀ y ∈ w, |f y| ≤ Bf := fun y hy => by
    have h1 := hKf.dist_le_mul y hy.1.1 x hxu
    have h2 : dist y x < 1 := hy.2
    rw [Real.dist_eq] at h1
    have h3 := abs_sub_abs_le_abs_sub (f y) (f x)
    have h4 : (Kf : ℝ) * dist y x ≤ Kf := by
      have := NNReal.coe_nonneg Kf
      nlinarith [dist_nonneg (x := y) (y := x)]
    simp only [Bf]
    linarith
  have hbg : ∀ y ∈ w, |g y| ≤ Bg := fun y hy => by
    have h1 := hKg.dist_le_mul y hy.1.2 x hxv
    have h2 : dist y x < 1 := hy.2
    rw [Real.dist_eq] at h1
    have h3 := abs_sub_abs_le_abs_sub (g y) (g x)
    have h4 : (Kg : ℝ) * dist y x ≤ Kg := by
      have := NNReal.coe_nonneg Kg
      nlinarith [dist_nonneg (x := y) (y := x)]
    simp only [Bg]
    linarith
  have hBf : 0 ≤ Bf := add_nonneg (abs_nonneg _) (NNReal.coe_nonneg _)
  have hBg : 0 ≤ Bg := add_nonneg (abs_nonneg _) (NNReal.coe_nonneg _)
  refine ⟨Real.toNNReal (Bf * Kg + Bg * Kf), w, hw,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have e : f y * g y - f z * g z = f y * (g y - g z) + g z * (f y - f z) := by ring
  have h1 := hKg.dist_le_mul y hy.1.2 z hz.1.2
  have h2 := hKf.dist_le_mul y hy.1.1 z hz.1.1
  rw [Real.dist_eq] at h1 h2
  rw [e]
  calc |f y * (g y - g z) + g z * (f y - f z)|
      ≤ |f y| * |g y - g z| + |g z| * |f y - f z| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ Bf * (Kg * dist y z) + Bg * (Kf * dist y z) :=
        add_le_add (mul_le_mul (hbf y hy) h1 (abs_nonneg _) hBf)
          (mul_le_mul (hbg z hz) h2 (abs_nonneg _) hBg)
    _ = (Bf * Kg + Bg * Kf) * dist y z := by ring

/-- A map into `Fin 2 → ℝ` whose two components are locally Lipschitz is locally Lipschitz. -/
private theorem locallyLipschitzOn_pi {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {F : α → Fin 2 → ℝ} (h : ∀ i, LocallyLipschitzOn s fun x => F x i) :
    LocallyLipschitzOn s F := by
  intro x hx
  obtain ⟨K0, u, hu, hK0⟩ := h 0 hx
  obtain ⟨K1, v, hv, hK1⟩ := h 1 hx
  refine ⟨max K0 K1, u ∩ v, inter_mem hu hv, LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  fin_cases i
  · refine (hK0.dist_le_mul y hy.1 z hz.1).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact_mod_cast le_max_left K0 K1
  · refine (hK1.dist_le_mul y hy.2 z hz.2).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact_mod_cast le_max_right K0 K1

/-- For $\alpha \ge 0$, $y \mapsto |y|^{1+\alpha}$ is locally Lipschitz. -/
private theorem locallyLipschitz_abs_rpow {α : ℝ} (hα : 0 ≤ α) :
    LocallyLipschitz fun y : ℝ => Real.rpow |y| (1 + α) := by
  have h1 : ContDiff ℝ 1 fun y : ℝ => y ^ (1 + α) := by
    have := Real.contDiff_rpow_const_of_le (p := 1 + α) (n := 1) (by push_cast; linarith)
    simpa using this
  have h2 : LipschitzWith 1 fun y : ℝ => |y| :=
    LipschitzWith.of_dist_le_mul fun y z => by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub y z
  have := h1.locallyLipschitz.comp h2.locallyLipschitz
  simpa [Function.comp_def, Real.rpow_eq_pow] using this

/-- The growth rate is locally Lipschitz on $(0, \infty)$. -/
private theorem locallyLipschitzOn_growth {μ : ℝ → ℝ} (hμ : ContDiffOn ℝ 1 μ (Ici 0)) :
    LocallyLipschitzOn (Ioi 0) μ :=
  ContDiffOn.locallyLipschitzOn (convex_Ioi 0) (hμ.mono Ioi_subset_Ici_self)

/-- A coordinate of `Fin 2 → ℝ` is locally Lipschitz. -/
private theorem locallyLipschitzOn_coord (s : Set (Fin 2 → ℝ)) (i : Fin 2) :
    LocallyLipschitzOn s fun x : Fin 2 → ℝ => x i :=
  (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i).locallyLipschitz.locallyLipschitzOn

/-- The growth rate of the substrate is locally Lipschitz on the state space. -/
private theorem locallyLipschitzOn_growth_substrate {μ : ℝ → ℝ} (hμ : ContDiffOn ℝ 1 μ (Ici 0))
    (Sin : ℝ) : LocallyLipschitzOn (stateSpace Sin) fun x => μ (x 1) :=
  locallyLipschitzOn_comp (locallyLipschitzOn_growth hμ) (locallyLipschitzOn_coord _ 1)
    fun _ hx => hx.2.1

/-- The extra dilution of the substrate is locally Lipschitz on the state space, for
$\alpha \ge 0$ and $S^* > 0$. -/
private theorem locallyLipschitzOn_extra {μ : ℝ → ℝ} (hμ : ContDiffOn ℝ 1 μ (Ici 0))
    {b Sstar δ α : ℝ} (hα : 0 ≤ α) (hSstar : 0 < Sstar) (Sin : ℝ) :
    LocallyLipschitzOn (stateSpace Sin) fun x => extra μ b Sstar δ α (x 1) := by
  have hmin : LocallyLipschitzOn (stateSpace Sin) fun x : Fin 2 → ℝ => min (x 1) Sstar := by
    have h : LipschitzWith 1 fun x : Fin 2 → ℝ => min (x 1) Sstar :=
      LipschitzWith.of_dist_le_mul fun x y => by
        have h1 := dist_le_pi_dist x y 1
        have h2 : dist (min (x 1) Sstar) (min (y 1) Sstar) ≤ dist (x 1) (y 1) := by
          simpa [Real.dist_eq] using abs_min_sub_min_le_max (x 1) Sstar (y 1) Sstar
        simp only [NNReal.coe_one, one_mul]
        exact h2.trans h1
    exact h.locallyLipschitz.locallyLipschitzOn
  have hinner : LocallyLipschitzOn (stateSpace Sin) fun x => μ (min (x 1) Sstar) :=
    locallyLipschitzOn_comp (locallyLipschitzOn_growth hμ) hmin fun x hx =>
      lt_min hx.2.1 hSstar
  have hshift : LocallyLipschitz fun y : ℝ => Real.rpow |y - μ Sstar| (1 + α) := by
    have h : LipschitzWith 1 fun y : ℝ => y - μ Sstar :=
      LipschitzWith.of_dist_le_mul fun y z => by simp [Real.dist_eq]
    exact (locallyLipschitz_abs_rpow hα).comp h.locallyLipschitz
  have hφ := locallyLipschitzOn_comp (hshift.locallyLipschitzOn (s := univ)) hinner
    (mapsTo_univ _ _)
  have := locallyLipschitzOn_mul
    (LocallyLipschitz.const (δ * b / Real.rpow (μ Sstar) (1 + α))).locallyLipschitzOn hφ
  convert this using 1
  funext x
  simp [extra_eq_min hα]

/-- The feedback is locally Lipschitz on the state space. -/
private theorem locallyLipschitzOn_feedback {μ : ℝ → ℝ} (hμ : ContDiffOn ℝ 1 μ (Ici 0))
    {b Dstar Xstar Sstar δ α : ℝ} (hα : 0 ≤ α) (hSstar : 0 < Sstar) (Sin : ℝ) :
    LocallyLipschitzOn (stateSpace Sin) (feedback μ b Dstar Xstar Sstar δ α) := by
  have h := (locallyLipschitzOn_mul (locallyLipschitzOn_mul
    (LocallyLipschitz.const (Dstar / (μ Sstar * Xstar))).locallyLipschitzOn
      (locallyLipschitzOn_growth_substrate hμ Sin)) (locallyLipschitzOn_coord _ 0)).add
        (locallyLipschitzOn_extra hμ (b := b) (δ := δ) hα hSstar Sin)
  convert h using 1
  funext x
  simp [feedback_eq]

/-- The closed-loop field is locally Lipschitz on the state space. -/
private theorem locallyLipschitzOn_closedLoopField {μ : ℝ → ℝ} (hμ : ContDiffOn ℝ 1 μ (Ici 0))
    {p₀ b Sin Dstar Xstar Sstar δ α : ℝ} (hp₀ : p₀ ≠ 0) (hα : 0 ≤ α) (hSstar : 0 < Sstar) :
    LocallyLipschitzOn (stateSpace Sin) (closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α) := by
  have hD := locallyLipschitzOn_feedback hμ (b := b) (Dstar := Dstar) (Xstar := Xstar)
    (δ := δ) hα hSstar Sin
  have hm := locallyLipschitzOn_growth_substrate hμ Sin
  refine locallyLipschitzOn_pi fun i => ?_
  fin_cases i
  · have h := locallyLipschitzOn_mul
      (((locallyLipschitzOn_mul (LocallyLipschitz.const p₀).locallyLipschitzOn hm).sub
        (LocallyLipschitz.const b).locallyLipschitzOn).sub hD) (locallyLipschitzOn_coord _ 0)
    convert h using 1
    funext x
    exact closedLoopField_zero μ p₀ b Sin Dstar Xstar Sstar δ α x
  · have h := (locallyLipschitzOn_mul hD
      ((LocallyLipschitz.const Sin).locallyLipschitzOn.sub (locallyLipschitzOn_coord _ 1))).sub
        (locallyLipschitzOn_mul hm (locallyLipschitzOn_coord _ 0))
    convert h using 1
    funext x
    exact closedLoopField_one μ hp₀ b Sin Dstar Xstar Sstar δ α x

/-! ### Scalar comparison on an interval -/

/-- A derivative within `[a, b]` at a point of `[a, b)` is a right derivative. -/
private theorem hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b t : ℝ} (ht : t ∈ Ico a b) (h : HasDerivWithinAt f f' (Icc a b) t) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- **A barrier.** If $f(a) \le M$ and $f' \le 0$ wherever $f > M$ on `[a, b)`, then $f \le M$
on `[a, b]`. -/
private theorem le_of_deriv_nonpos_of_gt {f f' : ℝ → ℝ} {a b M : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (ha : f a ≤ M) (hneg : ∀ t ∈ Ico a b, M < f t → f' t ≤ 0) : ∀ t ∈ Icc a b, f t ≤ M := by
  intro t ht
  have key : ∀ ε, 0 < ε → f t ≤ M + ε * (1 + (t - a)) := fun ε hε => by
    have hB : ∀ s, HasDerivAt (fun s => M + ε * (1 + (s - a))) ε s := fun s => by
      simpa using ((((hasDerivAt_id s).sub_const a).const_add 1).const_mul ε).const_add M
    refine image_le_of_deriv_right_lt_deriv_boundary' hf hd (B := fun s => M + ε * (1 + (s - a)))
      (B' := fun _ => ε) (by simp; linarith) (fun s _ => (hB s).continuousAt.continuousWithinAt)
      (fun s _ => (hB s).hasDerivWithinAt) (fun s hs hfs => ?_) ht
    have : M < f s := by rw [hfs]; nlinarith [hs.1]
    linarith [hneg s hs this]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < 1 + (t - a) := by linarith [ht.1]
  have := key (ε / (1 + (t - a))) (div_pos hε hc)
  rwa [div_mul_cancel₀ _ hc.ne'] at this

/-- **Grönwall's upper bound.** If $f' \le \kappa f$ on `[a, b)`, then
$f(t) \le f(a) e^{\kappa (t - a)}$ on `[a, b]`. -/
private theorem le_exp_mul_of_deriv_le {f f' : ℝ → ℝ} {a b κ : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hle : ∀ t ∈ Ico a b, f' t ≤ κ * f t) :
    ∀ t ∈ Icc a b, f t ≤ f a * Real.exp (κ * (t - a)) := by
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := f') (δ := f a) (K := κ)
    (ε := 0) hf (fun s hs _r hr => (hd s hs).liminf_right_slope_le hr) le_rfl
    (fun s hs => by simpa using hle s hs) t ht
  simpa [gronwallBound_ε0] using h

/-- **Grönwall's lower bound.** If $f' \ge \kappa f$ on `[a, b)`, then
$f(a) e^{\kappa (t - a)} \le f(t)$ on `[a, b]`. -/
private theorem exp_mul_le_of_le_deriv {f f' : ℝ → ℝ} {a b κ : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hle : ∀ t ∈ Ico a b, κ * f t ≤ f' t) :
    ∀ t ∈ Icc a b, f a * Real.exp (κ * (t - a)) ≤ f t := by
  intro t ht
  have := le_exp_mul_of_deriv_le (f := fun s => -f s) (f' := fun s => -f' s) hf.neg
    (fun s hs => (hd s hs).neg) (fun s hs => by linarith [hle s hs]) t ht
  linarith

/-! ### The closed loop in scalar form -/

section Scalar

variable {μ : ℝ → ℝ} {p₀ b Sin Dstar Xstar Sstar δ α : ℝ}

/-- Along the closed loop, $S' = k \mu(S) X (S^* - S) + (S_{in} - S) u(S)$, with
$k = D^* / (\mu(S^*) X^*)$ and $k (S_{in} - S^*) = 1$. -/
private theorem hasDerivWithinAt_substrate (hp₀ : p₀ ≠ 0)
    (hk : Dstar / (μ Sstar * Xstar) * (Sin - Sstar) = 1) {x : ℝ → Fin 2 → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α (x t)) s t) :
    HasDerivWithinAt (fun t => x t 1)
      (Dstar / (μ Sstar * Xstar) * μ (x t 1) * x t 0 * (Sstar - x t 1) +
        (Sin - x t 1) * extra μ b Sstar δ α (x t 1)) s t := by
  have h := hasDerivWithinAt_pi.1 hx 1
  convert h using 1
  rw [closedLoopField_one μ hp₀, feedback_eq]
  linear_combination (-(μ (x t 1) * x t 0)) * hk

/-- Along the closed loop, $X' = (p_0 \mu(S) - b - D) X$. -/
private theorem hasDerivWithinAt_biomass {x : ℝ → Fin 2 → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α (x t)) s t) :
    HasDerivWithinAt (fun t => x t 0)
      ((p₀ * μ (x t 1) - b - feedback μ b Dstar Xstar Sstar δ α (x t)) * x t 0) s t := by
  have h := hasDerivWithinAt_pi.1 hx 0
  rwa [closedLoopField_zero] at h

/-- Along the closed loop, $w = X / (S_{in} - S)$ satisfies $w' = w (p_0 \mu(S) - b - \mu(S) w)$
where $S < S_{in}$. -/
private theorem hasDerivWithinAt_ratio (hp₀ : p₀ ≠ 0)
    (hk : Dstar / (μ Sstar * Xstar) * (Sin - Sstar) = 1) {x : ℝ → Fin 2 → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α (x t)) s t)
    (hS : x t 1 < Sin) :
    HasDerivWithinAt (fun t => x t 0 / (Sin - x t 1))
      (x t 0 / (Sin - x t 1) * (p₀ * μ (x t 1) - b - μ (x t 1) * (x t 0 / (Sin - x t 1)))) s t := by
  have hX := hasDerivWithinAt_biomass hx
  have hS' := hasDerivWithinAt_substrate hp₀ hk hx
  have hne : Sin - x t 1 ≠ 0 := by linarith
  have h := hX.fun_div (hS'.const_sub Sin) hne
  convert h using 1
  rw [feedback_eq]
  field_simp
  linear_combination (μ (x t 1) * x t 0 ^ 2) * hk

end Scalar

/-! ### Bounds along the closed loop -/

/-- The hypotheses on the model that the dynamics use. -/
private structure Hyp (μ : ℝ → ℝ) (p₀ b Sin Dstar Xstar Sstar δ α : ℝ) : Prop where
  /-- The yield is positive. -/
  hp₀ : 0 < p₀
  /-- The mortality rate is nonnegative. -/
  hb : 0 ≤ b
  /-- The growth rate is continuous on $(0, \infty)$. -/
  hμc : ContinuousOn μ (Ioi 0)
  /-- The growth rate is positive on $(0, \infty)$. -/
  hμpos : ∀ s, 0 < s → 0 < μ s
  /-- The target dilution is positive. -/
  hDstar : 0 < Dstar
  /-- The target biomass is positive. -/
  hXstar : 0 < Xstar
  /-- The target substrate is positive. -/
  hSstar : 0 < Sstar
  /-- The target substrate is below the feed. -/
  hSstarSin : Sstar < Sin
  /-- $k (S_{in} - S^*) = 1$ for $k = D^* / (\mu(S^*) X^*)$. -/
  hk : Dstar / (μ Sstar * Xstar) * (Sin - Sstar) = 1
  /-- The equilibrium balance $p_0 \mu(S^*) = b + D^*$. -/
  hbalance : p₀ * μ Sstar = b + Dstar
  /-- Assumption (A): $p_0 \mu > b$ on $[S^*, S_{in}]$. -/
  hA : ∀ s ∈ Icc Sstar Sin, b < p₀ * μ s
  /-- $\delta > 0$. -/
  hδ : 0 < δ
  /-- $\alpha \ge 0$. -/
  hα : 0 ≤ α

section Trap

variable {μ : ℝ → ℝ} {p₀ b Sin Dstar Xstar Sstar δ α : ℝ}

/-- $k = D^* / (\mu(S^*) X^*)$ is positive. -/
private theorem Hyp.k_pos (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α) :
    0 < Dstar / (μ Sstar * Xstar) := by
  have := H.hμpos _ H.hSstar
  have := H.hDstar
  have := H.hXstar
  positivity

/-- The sign of $S'$: nonpositive above $S^*$, nonnegative below, on the state space. -/
private theorem Hyp.substrate_rate_sign (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α)
    {y : Fin 2 → ℝ} (hy : y ∈ stateSpace Sin) :
    (Sstar < y 1 → Dstar / (μ Sstar * Xstar) * μ (y 1) * y 0 * (Sstar - y 1) +
        (Sin - y 1) * extra μ b Sstar δ α (y 1) ≤ 0) ∧
      (y 1 ≤ Sstar → 0 ≤ Dstar / (μ Sstar * Xstar) * μ (y 1) * y 0 * (Sstar - y 1) +
        (Sin - y 1) * extra μ b Sstar δ α (y 1)) := by
  obtain ⟨hX, hS, hSin⟩ := hy
  have hk := H.k_pos
  have hμ := H.hμpos _ hS
  have hu := extra_nonneg (α := α) (s := y 1) H.hb H.hδ.le (H.hμpos _ H.hSstar)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [extra_of_lt h, mul_zero, add_zero]
    have : 0 < Dstar / (μ Sstar * Xstar) * μ (y 1) * y 0 := by positivity
    nlinarith
  · have : 0 ≤ Dstar / (μ Sstar * Xstar) * μ (y 1) * y 0 * (Sstar - y 1) := by
      have : 0 ≤ Sstar - y 1 := by linarith
      positivity
    have : 0 ≤ (Sin - y 1) * extra μ b Sstar δ α (y 1) := mul_nonneg (by linarith) hu
    linarith

/-- **Bounds along the closed loop.** For an initial state $x_0$ of the state space there are
$0 < m \le M < S_{in}$, $W \ge 0$ and $c \ge 0$ such that every solution segment on `[0, s]` that
starts at $x_0$ and stays in the state space has $m \le S \le M$ and
$w(0) e^{-c t} \le w \le W$ for $w = X / (S_{in} - S)$. -/
private theorem Hyp.bounds (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α) {x₀ : Fin 2 → ℝ}
    (hx₀ : x₀ ∈ stateSpace Sin) :
    ∃ m M W c : ℝ, 0 < m ∧ M < Sin ∧ 0 ≤ W ∧ 0 ≤ c ∧
      ∀ s, ∀ x : ℝ → Fin 2 → ℝ, x 0 = x₀ →
        (∀ t ∈ Icc 0 s, HasDerivWithinAt x
          (closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α (x t)) (Icc 0 s) t) →
        (∀ t ∈ Icc 0 s, x t ∈ stateSpace Sin) → ∀ t ∈ Icc 0 s, m ≤ x t 1 ∧ x t 1 ≤ M ∧
          x₀ 0 / (Sin - x₀ 1) * Real.exp (-c * t) ≤ x t 0 / (Sin - x t 1) ∧
          x t 0 / (Sin - x t 1) ≤ W := by
  obtain ⟨hX0, hS0, hSin0⟩ := hx₀
  set m := min (x₀ 1) Sstar with hm
  set M := max (x₀ 1) Sstar with hM
  have hm0 : 0 < m := lt_min hS0 H.hSstar
  have hMSin : M < Sin := max_lt hSin0 H.hSstarSin
  have hmM : m ≤ M := min_le_max
  have hμc : ContinuousOn μ (Icc m M) := H.hμc.mono fun s hs => lt_of_lt_of_le hm0 hs.1
  obtain ⟨slo, hslo, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hmM) hμc
  obtain ⟨shi, hshi, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hmM) hμc
  have hμlo : 0 < μ slo := H.hμpos _ (lt_of_lt_of_le hm0 hslo.1)
  have hμbd : ∀ s ∈ Icc m M, μ slo ≤ μ s ∧ μ s ≤ μ shi := fun s hs => ⟨hmin hs, hmax hs⟩
  have hμhi : 0 < μ shi := lt_of_lt_of_le hμlo (hμbd shi hshi).1
  set w₀ := x₀ 0 / (Sin - x₀ 1) with hw₀
  have hw₀pos : 0 < w₀ := div_pos hX0 (by linarith)
  set W := max w₀ (p₀ * μ shi / μ slo) with hW
  have hWpos : 0 < W := lt_of_lt_of_le hw₀pos (le_max_left _ _)
  set c := b + μ shi * W with hc
  have hc0 : 0 ≤ c := by have := H.hb; positivity
  refine ⟨m, M, W, c, hm0, hMSin, hWpos.le, hc0, ?_⟩
  intro s x hx0 hx hΩ
  have hdS := fun t (ht : t ∈ Icc 0 s) =>
    hasDerivWithinAt_substrate (b := b) (δ := δ) (α := α) H.hp₀.ne' H.hk (hx t ht)
  have hSle : ∀ t ∈ Icc 0 s, x t 1 ≤ M :=
    le_of_deriv_nonpos_of_gt (fun t ht => (hdS t ht).continuousWithinAt)
      (fun t ht => hasDerivWithinAt_Ici_of_Icc ht (hdS t (Ico_subset_Icc_self ht)))
      (by rw [hx0]; exact le_max_left _ _)
      (fun t ht hgt => (H.substrate_rate_sign (hΩ t (Ico_subset_Icc_self ht))).1
        (lt_of_le_of_lt (le_max_right _ _) hgt))
  have hSge : ∀ t ∈ Icc 0 s, m ≤ x t 1 := fun t ht => by
    have := le_of_deriv_nonpos_of_gt (f := fun t => -x t 1) (M := -m)
      (fun t ht => (hdS t ht).continuousWithinAt.neg)
      (fun t ht => (hasDerivWithinAt_Ici_of_Icc ht (hdS t (Ico_subset_Icc_self ht))).neg)
      (by rw [hx0]; exact neg_le_neg (min_le_left _ _))
      (fun t ht hgt => by
        have := (H.substrate_rate_sign (hΩ t (Ico_subset_Icc_self ht))).2
          (by linarith [min_le_right (x₀ 1) Sstar])
        linarith) t ht
    linarith
  have hdw := fun t (ht : t ∈ Icc 0 s) =>
    hasDerivWithinAt_ratio (b := b) (δ := δ) (α := α) H.hp₀.ne' H.hk (hx t ht) (hΩ t ht).2.2
  have hwle : ∀ t ∈ Icc 0 s, x t 0 / (Sin - x t 1) ≤ W :=
    le_of_deriv_nonpos_of_gt (fun t ht => (hdw t ht).continuousWithinAt)
      (fun t ht => hasDerivWithinAt_Ici_of_Icc ht (hdw t (Ico_subset_Icc_self ht)))
      (by rw [hx0]; exact le_max_left _ _)
      (fun t ht hgt => by
        have ht' := Ico_subset_Icc_self ht
        obtain ⟨hX, hS, hSin⟩ := hΩ t ht'
        have hw : 0 < x t 0 / (Sin - x t 1) := div_pos hX (by linarith)
        obtain ⟨h1, h2⟩ := hμbd _ ⟨hSge t ht', hSle t ht'⟩
        have hgt' : p₀ * μ shi / μ slo < x t 0 / (Sin - x t 1) :=
          lt_of_le_of_lt (le_max_right _ _) hgt
        have h4 : p₀ * μ shi < x t 0 / (Sin - x t 1) * μ slo := (div_lt_iff₀ hμlo).1 hgt'
        have h3 : p₀ * μ (x t 1) - b - μ (x t 1) * (x t 0 / (Sin - x t 1)) < 0 := by
          have := H.hb
          nlinarith [mul_le_mul_of_nonneg_left h2 H.hp₀.le, mul_le_mul_of_nonneg_right h1 hw.le]
        exact (mul_neg_of_pos_of_neg hw h3).le)
  have hwge : ∀ t ∈ Icc 0 s, w₀ * Real.exp (-c * (t - 0)) ≤ x t 0 / (Sin - x t 1) := by
    have := exp_mul_le_of_le_deriv (f := fun t => x t 0 / (Sin - x t 1)) (κ := -c)
      (fun t ht => (hdw t ht).continuousWithinAt)
      (fun t ht => hasDerivWithinAt_Ici_of_Icc ht (hdw t (Ico_subset_Icc_self ht)))
      (fun t ht => by
        have ht' := Ico_subset_Icc_self ht
        obtain ⟨hX, hS, hSin⟩ := hΩ t ht'
        have hw : 0 < x t 0 / (Sin - x t 1) := div_pos hX (by linarith)
        obtain ⟨h1, h2⟩ := hμbd _ ⟨hSge t ht', hSle t ht'⟩
        have h5 : μ (x t 1) * (x t 0 / (Sin - x t 1)) ≤ μ shi * W :=
          mul_le_mul h2 (hwle t ht') hw.le hμhi.le
        have h6 : 0 ≤ p₀ * μ (x t 1) := mul_nonneg H.hp₀.le (H.hμpos _ hS).le
        have h7 : -c ≤ p₀ * μ (x t 1) - b - μ (x t 1) * (x t 0 / (Sin - x t 1)) := by
          simp only [hc]; linarith
        nlinarith [mul_le_mul_of_nonneg_left h7 hw.le])
    simpa [hx0] using this
  intro t ht
  refine ⟨hSge t ht, hSle t ht, ?_, hwle t ht⟩
  simpa [hx0] using hwge t ht

/-- **A compact trap.** For an initial state in the state space and a horizon $T$, a compact
subset of the state space holds every solution segment on `[0, s]`, $s \le T$, that starts
there and stays in the state space. -/
private theorem Hyp.exists_trap (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α) {x₀ : Fin 2 → ℝ}
    (hx₀ : x₀ ∈ stateSpace Sin) (T : ℝ) :
    ∃ K : Set (Fin 2 → ℝ), IsCompact K ∧ K ⊆ stateSpace Sin ∧
      ∀ s ≤ T, ∀ x : ℝ → Fin 2 → ℝ, x 0 = x₀ →
        (∀ t ∈ Icc 0 s, HasDerivWithinAt x
          (closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α (x t)) (Icc 0 s) t) →
        (∀ t ∈ Icc 0 s, x t ∈ stateSpace Sin) → ∀ t ∈ Icc 0 s, x t ∈ K := by
  obtain ⟨m, M, W, c, hm0, hMSin, hW, hc0, hbd⟩ := H.bounds hx₀
  have hw₀ : 0 < x₀ 0 / (Sin - x₀ 1) := div_pos hx₀.1 (by linarith [hx₀.2.2])
  set lo : Fin 2 → ℝ := ![x₀ 0 / (Sin - x₀ 1) * Real.exp (-c * T) * (Sin - M), m] with hlo
  set hi : Fin 2 → ℝ := ![W * Sin, M] with hhi
  refine ⟨pi univ fun i => Icc (lo i) (hi i), isCompact_univ_pi fun _ => isCompact_Icc, ?_, ?_⟩
  · intro y hy
    have h0 := hy 0 (mem_univ _)
    have h1 := hy 1 (mem_univ _)
    simp only [lo, hi, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc] at h0 h1
    refine ⟨lt_of_lt_of_le ?_ h0.1, lt_of_lt_of_le hm0 h1.1, lt_of_le_of_lt h1.2 hMSin⟩
    have := Real.exp_pos (-c * T)
    have : 0 < Sin - M := by linarith
    positivity
  intro s hsT x hx0 hx hΩ t ht
  obtain ⟨h1, h2, h4, h3⟩ := hbd s x hx0 hx hΩ t ht
  obtain ⟨hX, hS, hSin⟩ := hΩ t ht
  have hSinS : 0 < Sin - x t 1 := by linarith
  have hXw : x t 0 = x t 0 / (Sin - x t 1) * (Sin - x t 1) := (div_mul_cancel₀ _ hSinS.ne').symm
  have hexp : Real.exp (-c * T) ≤ Real.exp (-c * t) :=
    Real.exp_le_exp.2 (by nlinarith [ht.2, hsT])
  intro i _
  fin_cases i
  · simp only [lo, hi, Fin.zero_eta, Matrix.cons_val_zero, mem_Icc]
    constructor
    · rw [hXw]
      have hw₀e : x₀ 0 / (Sin - x₀ 1) * Real.exp (-c * T) ≤ x t 0 / (Sin - x t 1) :=
        (mul_le_mul_of_nonneg_left hexp hw₀.le).trans h4
      have := Real.exp_pos (-c * T)
      exact mul_le_mul hw₀e (by linarith) (by linarith) (div_pos hX hSinS).le
    · rw [hXw]
      exact mul_le_mul h3 (by linarith) hSinS.le hW
  · simp only [lo, hi, Fin.mk_one, Matrix.cons_val_one, mem_Icc]
    exact ⟨h1, h2⟩

/-- The state space is open. -/
private theorem isOpen_stateSpace (Sin : ℝ) : IsOpen (stateSpace Sin) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) continuous_const))

/-- **Solution segments stay in the state space.** -/
private theorem Hyp.mem_stateSpace (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α) {T : ℝ}
    {x : ℝ → Fin 2 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α)
      (Icc 0 T)) (hx0 : x 0 ∈ stateSpace Sin) : ∀ t ∈ Icc 0 T, x t ∈ stateSpace Sin := by
  set φ : (Fin 2 → ℝ) → ℝ := fun y => min (min (y 0) (y 1)) (Sin - y 1) with hφ
  have hφΩ : ∀ y, y ∈ stateSpace Sin ↔ 0 < φ y := fun y => by
    simp only [hφ, stateSpace, mem_ofPred_eq, lt_min_iff, sub_pos, and_assoc]
  have hφc : Continuous φ := by fun_prop
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hout⟩ := hcon
  have hg1 : (0 : ℝ) ≤ -φ (x t₁) := by
    have := (hφΩ (x t₁)).not.1 hout
    push Not at this
    linarith
  have hg0 : -φ (x 0) < 0 := by linarith [(hφΩ _).1 hx0]
  obtain ⟨τ, hτ, hgτ, hbefore⟩ := ContinuousOn.exists_first_eq (g := fun t => -φ (x t)) ht₁.1
    ((hφc.comp_continuousOn (hxc.mono (Icc_subset_Icc_right ht₁.2))).neg) hg0 hg1
  have hτpos : 0 < τ := hτ.1.lt_of_ne fun h => by rw [← h] at hgτ; linarith
  have hτT : τ ≤ T := hτ.2.trans ht₁.2
  obtain ⟨K, hK, hKΩ, htrap⟩ := H.exists_trap hx0 T
  have hin : ∀ u ∈ Ico 0 τ, x u ∈ K := fun u hu => by
    have hΩu : ∀ t ∈ Icc 0 u, x t ∈ stateSpace Sin := fun t ht =>
      (hφΩ _).2 (by
        have h : -φ (x t) < 0 := hbefore t ⟨ht.1, lt_of_le_of_lt ht.2 hu.2⟩
        linarith)
    exact htrap u (hu.2.le.trans hτT) x rfl
      (fun t ht => (hx t ⟨ht.1, ht.2.trans (hu.2.le.trans hτT)⟩).mono
        (Icc_subset_Icc_right (hu.2.le.trans hτT))) hΩu u ⟨hu.1, le_rfl⟩
  have hcl : x τ ∈ closure (x '' Ico 0 τ) :=
    ((hxc τ ⟨hτ.1, hτT⟩).mono
      (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hτT))).mem_closure_image
      (by rw [closure_Ico hτpos.ne]; exact ⟨hτ.1, le_rfl⟩)
  have hxτ : x τ ∈ K := hK.isClosed.closure_subset_iff.2 (image_subset_iff.2 hin) hcl
  have := (hφΩ _).1 (hKΩ hxτ)
  have hgτ' : -φ (x τ) = 0 := hgτ
  linarith

/-- **Global solutions.** Every state of the state space starts a forward solution that stays
in the state space, when the field is locally Lipschitz there. -/
private theorem Hyp.exists_solution (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α)
    (hL : LocallyLipschitzOn (stateSpace Sin)
      (closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α)) {x₀ : Fin 2 → ℝ}
    (hx₀ : x₀ ∈ stateSpace Sin) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
      IsIntegralCurveOn x (fun _ => closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α) (Ici 0) ∧
      ∀ t ∈ Ici 0, x t ∈ stateSpace Sin := by
  set F := closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α
  have hΩ := isOpen_stateSpace Sin
  let V : Set (ℝ × (Fin 2 → ℝ)) := univ ×ˢ stateSpace Sin
  have hV : IsOpen V := isOpen_univ.prod hΩ
  obtain ⟨I, x, hx₀', -, h0I, hIcc, hx, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      V (fun p => F p.2) 0 x₀ hV ⟨mem_univ _, hx₀⟩
      (hL.continuousOn.comp continuous_snd.continuousOn fun _ hp => hp.2) (by
        intro p hp
        obtain ⟨L, N, hN, hLN⟩ := hL hp.2
        rw [hΩ.nhdsWithin_eq hp.2] at hN
        exact ⟨L, univ ×ˢ N, prod_mem_nhds univ_mem hN,
          fun _ u v hu hv => hLN.dist_le_mul u hu.1.2 v hv.1.2⟩)
  have hUnb : ¬ BddAbove I := by
    rintro ⟨bnd, hbnd⟩
    obtain ⟨K, hK, hKΩ, htrap⟩ := H.exists_trap hx₀ bnd
    have hKV : Icc 0 bnd ×ˢ K ⊆ V := fun p hp => ⟨mem_univ _, hKΩ hp.2⟩
    obtain ⟨c, hc, hcexit⟩ := (hexit _ (isCompact_Icc.prod hK) hKV).1
    set t := max c 0
    have ht : t ∈ I := by
      rcases le_total c 0 with h | h
      · simpa only [t, max_eq_right h] using h0I
      · simpa only [t, max_eq_left h] using hc
    have htb : t ≤ bnd := hbnd ht
    have hsub : Icc 0 t ⊆ I := hIcc 0 h0I t ht
    refine hcexit t ht (le_max_left _ _) ⟨⟨le_max_right _ _, htb⟩, ?_⟩
    exact htrap t htb x hx₀' (fun s hs => (hx s (hsub hs)).2.hasDerivWithinAt)
      (fun s hs => (hx s (hsub hs)).1.2) t ⟨le_max_right _ _, le_rfl⟩
  have hsub : Ici 0 ⊆ I := by
    rw [not_bddAbove_iff] at hUnb
    intro t ht
    obtain ⟨s, hs, hts⟩ := hUnb t
    exact hIcc 0 h0I s hs ⟨ht, hts.le⟩
  exact ⟨x, hx₀', fun t ht => (hx t (hsub ht)).2.hasDerivWithinAt,
    fun t ht => (hx t (hsub ht)).1.2⟩

/-- **Uniqueness.** Two forward solutions from the same state of the state space agree, when the
field is locally Lipschitz there. -/
private theorem Hyp.eq_of_solution (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α)
    (hL : LocallyLipschitzOn (stateSpace Sin)
      (closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α)) {x y : ℝ → Fin 2 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α) (Ici 0))
    (hy : IsIntegralCurveOn y (fun _ => closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α) (Ici 0))
    (hx0 : x 0 ∈ stateSpace Sin) (h0 : y 0 = x 0) : ∀ t ∈ Ici 0, y t = x t := by
  intro t ht
  have hxΩ := H.mem_stateSpace (T := t) (hx.mono Icc_subset_Ici_self) hx0
  have hyΩ := H.mem_stateSpace (T := t) (hy.mono Icc_subset_Ici_self) (h0 ▸ hx0)
  have hxc : ContinuousOn x (Icc 0 t) := fun s hs =>
    (hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hyc : ContinuousOn y (Icc 0 t) := fun s hs =>
    (hy s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  set C := x '' Icc 0 t ∪ y '' Icc 0 t
  have hC : IsCompact C := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hyc)
  have hCΩ : C ⊆ stateSpace Sin := union_subset (image_subset_iff.2 fun s hs => hxΩ s hs)
    (image_subset_iff.2 fun s hs => hyΩ s hs)
  obtain ⟨K, hK⟩ := (hL.mono hCΩ).exists_lipschitzOnWith_of_compact hC
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => closedLoopField μ p₀ b Sin Dstar
    Xstar Sstar δ α) (s := fun _ => C) (fun _ _ => hK) hyc
    (fun s hs => (hy s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s hs => Or.inr ⟨s, Ico_subset_Icc_self hs, rfl⟩)
    hxc (fun s hs => (hx s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s hs => Or.inl ⟨s, Ico_subset_Icc_self hs, rfl⟩) h0 ⟨ht, le_rfl⟩

end Trap

/-! ### The substrate converges to its target -/

/-- A function whose right derivative stays above $c > 0$ on $[T, \infty)$ is not bounded
above there. -/
private theorem false_of_deriv_ge {f f' : ℝ → ℝ} {T c B : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn f (Ici T)) (hd : ∀ t, T ≤ t → HasDerivWithinAt f (f' t) (Ici t) t)
    (hge : ∀ t, T ≤ t → c ≤ f' t) (hB : ∀ t, T ≤ t → f t ≤ B) : False := by
  set t₁ := T + (|B - f T| + 1) / c with ht₁def
  have ht₁ : T ≤ t₁ := le_add_of_nonneg_right (by positivity)
  have hlin : ∀ s, HasDerivAt (fun s => -(f T + c * (s - T))) (-c) s := fun s => by
    have h := ((((hasDerivAt_id' s).sub_const T).const_mul c).const_add (f T)).fun_neg
    convert h using 1
    ring
  have key := image_le_of_deriv_right_le_deriv_boundary (f := fun s => -f s)
    (f' := fun s => -f' s) (B := fun s => -(f T + c * (s - T))) (B' := fun _ => -c)
    (hcont.mono Icc_subset_Ici_self).neg (fun s hs => (hd s hs.1).neg) (by simp)
    (fun s _ => (hlin s).continuousAt.continuousWithinAt) (fun s _ => (hlin s).hasDerivWithinAt)
    (fun s hs => by linarith [hge s hs.1]) ⟨ht₁, le_rfl⟩
  have key' : -f t₁ ≤ -(f T + c * (t₁ - T)) := key
  have h2 : c * (t₁ - T) = |B - f T| + 1 := by
    simp only [ht₁def, add_sub_cancel_left]
    field_simp
  linarith [hB t₁ ht₁, le_abs_self (B - f T)]

section Limit

variable {μ : ℝ → ℝ} {p₀ b Sin Dstar Xstar Sstar δ α : ℝ}

/-- On the state space at or above $S^*$, $S' \le 0$. -/
private theorem Hyp.substrate_rate_nonpos (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α)
    {y : Fin 2 → ℝ} (hy : y ∈ stateSpace Sin) (h : Sstar ≤ y 1) :
    Dstar / (μ Sstar * Xstar) * μ (y 1) * y 0 * (Sstar - y 1) +
      (Sin - y 1) * extra μ b Sstar δ α (y 1) ≤ 0 := by
  rcases h.lt_or_eq with h | h
  · exact (H.substrate_rate_sign hy).1 h
  · rw [← h, extra_self H.hα]
    simp

/-- **The substrate converges to $S^*$** along every forward solution from the state space. -/
private theorem Hyp.tendsto_substrate (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α)
    {x : ℝ → Fin 2 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α) (Ici 0))
    (hx0 : x 0 ∈ stateSpace Sin) : Tendsto (fun t => x t 1) atTop (𝓝 Sstar) := by
  have hΩ : ∀ t, 0 ≤ t → x t ∈ stateSpace Sin := fun t ht =>
    H.mem_stateSpace (T := t) (hx.mono Icc_subset_Ici_self) hx0 t ⟨ht, le_rfl⟩
  have hdS := fun t (ht : 0 ≤ t) =>
    hasDerivWithinAt_substrate (b := b) (δ := δ) (α := α) H.hp₀.ne' H.hk (hx t ht)
  have hSc : ContinuousOn (fun t => x t 1) (Ici 0) := fun t ht => (hdS t ht).continuousWithinAt
  have hdS' : ∀ t₁, 0 ≤ t₁ → ∀ t, t₁ ≤ t → HasDerivWithinAt (fun t => x t 1)
      (Dstar / (μ Sstar * Xstar) * μ (x t 1) * x t 0 * (Sstar - x t 1) +
        (Sin - x t 1) * extra μ b Sstar δ α (x t 1)) (Ici t) t :=
    fun t₁ ht₁ t ht => (hdS t (ht₁.trans ht)).mono (Ici_subset_Ici.2 (ht₁.trans ht))
  obtain ⟨m, M, W, c, hm0, hMSin, hW, hc0, hbd⟩ := H.bounds hx0
  have hbd' : ∀ t, 0 ≤ t → m ≤ x t 1 ∧ x t 1 ≤ M ∧ x t 0 / (Sin - x t 1) ≤ W := fun t ht => by
    obtain ⟨h1, h2, -, h4⟩ := hbd t x rfl
      (fun s hs => (hx s hs.1).mono Icc_subset_Ici_self) (fun s hs => hΩ s hs.1) t ⟨ht, le_rfl⟩
    exact ⟨h1, h2, h4⟩
  have hk := H.k_pos
  set κ := Dstar / (μ Sstar * Xstar) with hκ
  have hdlog : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => Real.log (x t 0 / (Sin - x t 1)))
      (p₀ * μ (x t 1) - b - μ (x t 1) * (x t 0 / (Sin - x t 1))) (Ici 0) t := fun t ht => by
    obtain ⟨hX, hS, hSin⟩ := hΩ t ht
    have hw : 0 < x t 0 / (Sin - x t 1) := div_pos hX (by linarith)
    have h := (hasDerivWithinAt_ratio (b := b) (δ := δ) (α := α) H.hp₀.ne' H.hk (hx t ht)
      hSin).log hw.ne'
    rwa [mul_div_cancel_left₀ _ hw.ne'] at h
  have hu0 : ∀ s, 0 ≤ extra μ b Sstar δ α s := extra_nonneg H.hb H.hδ.le (H.hμpos _ H.hSstar)
  -- `μ X / (S_in - a) ≥ μ w` for `S ≤ a < S_in`
  have hμw : ∀ t, 0 ≤ t → ∀ a, a < Sin → x t 1 ≤ a →
      μ (x t 1) * (x t 0 / (Sin - x t 1)) ≤ μ (x t 1) * x t 0 / (Sin - a) := fun t ht a ha hSa => by
    obtain ⟨hX, hS, hSin⟩ := hΩ t ht
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg (H.hμpos _ hS).le hX.le) (by linarith)
      (by linarith)
  rcases le_or_gt (x 0 1) Sstar with h0 | h0
  · have hle : ∀ t, 0 ≤ t → x t 1 ≤ Sstar := fun t ht =>
      le_of_deriv_nonpos_of_gt (a := 0) (b := t) (f := fun t => x t 1)
        (hSc.mono Icc_subset_Ici_self) (fun s hs => hdS' 0 le_rfl s hs.1) h0
        (fun s hs hgt => (H.substrate_rate_sign (hΩ s hs.1)).1 hgt) t ⟨ht, le_rfl⟩
    have hmono : ∀ t₁, 0 ≤ t₁ → ∀ t₂, t₁ ≤ t₂ → x t₁ 1 ≤ x t₂ 1 := fun t₁ ht₁ t₂ ht₂ => by
      have := le_of_deriv_nonpos_of_gt (a := t₁) (b := t₂) (f := fun t => -x t 1) (M := -x t₁ 1)
        (hSc.mono fun s (hs : s ∈ Icc t₁ t₂) => (ht₁.trans hs.1 : (0 : ℝ) ≤ s)).neg
        (fun s hs => (hdS' t₁ ht₁ s hs.1).neg) le_rfl
        (fun s hs _ => by
          have := (H.substrate_rate_sign (hΩ s (ht₁.trans hs.1))).2 (hle s (ht₁.trans hs.1))
          linarith) t₂ ⟨ht₂, le_rfl⟩
      linarith
    set g : ℝ → ℝ := fun t => x (max t 0) 1 with hg
    have hgm : Monotone g := fun a c hac => hmono _ (le_max_right _ _) _ (max_le_max hac le_rfl)
    have hgb : BddAbove (range g) := ⟨Sstar, by rintro _ ⟨t, rfl⟩; exact hle _ (le_max_right _ _)⟩
    set L := ⨆ t, g t with hLdef
    have hSL : Tendsto (fun t => x t 1) atTop (𝓝 L) :=
      (tendsto_atTop_ciSup hgm hgb).congr' (eventually_atTop.2 ⟨0, fun t ht => by
        simp [g, max_eq_left ht]⟩)
    have hle_L : ∀ t, 0 ≤ t → x t 1 ≤ L := fun t ht => by
      have := le_ciSup hgb t
      simpa [g, max_eq_left ht] using this
    have hL_le : L ≤ Sstar := ciSup_le fun t => hle _ (le_max_right _ _)
    rcases hL_le.lt_or_eq with hLlt | hLeq
    swap
    · rwa [hLeq] at hSL
    exfalso
    have hL0 : 0 < L := lt_of_lt_of_le hx0.2.1 (hle_L 0 le_rfl)
    have hμL := H.hμpos L hL0
    have hμcL : ContinuousAt μ L := H.hμc.continuousAt (Ioi_mem_nhds hL0)
    have hμS : Tendsto (fun t => μ (x t 1)) atTop (𝓝 (μ L)) := hμcL.tendsto.comp hSL
    have hSinL : 0 < Sin - L := by linarith [H.hSstarSin]
    rcases lt_or_ge b (p₀ * μ L) with hbL | hbL
    · set lam := 1 / (κ * (Sstar - L) * (Sin - L)) with hlamdef
      have hlam0 : 0 ≤ lam := by
        have : 0 < Sstar - L := by linarith
        positivity
      have hlam : lam * (κ * (Sstar - L)) = 1 / (Sin - L) := by
        have : 0 < Sstar - L := by linarith
        rw [hlamdef]
        field_simp
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (((hμS.const_mul p₀).sub_const b).eventually
        (lt_mem_nhds (show (p₀ * μ L - b) / 2 < p₀ * μ L - b by linarith)))
      set T := max T₀ 0
      have hT0 : 0 ≤ T := le_max_right _ _
      have hd : ∀ t, 0 ≤ t → HasDerivWithinAt
          (fun t => Real.log (x t 0 / (Sin - x t 1)) + lam * x t 1)
          (p₀ * μ (x t 1) - b - μ (x t 1) * (x t 0 / (Sin - x t 1)) +
            lam * (κ * μ (x t 1) * x t 0 * (Sstar - x t 1) +
              (Sin - x t 1) * extra μ b Sstar δ α (x t 1))) (Ici 0) t := fun t ht =>
        (hdlog t ht).add ((hdS t ht).const_mul lam)
      refine false_of_deriv_ge (T := T) (c := (p₀ * μ L - b) / 2)
        (B := Real.log W + lam * L) (by linarith)
        (fun t ht => (hd t (hT0.trans ht)).continuousWithinAt.mono (Ici_subset_Ici.2 hT0))
        (fun t ht => (hd t (hT0.trans ht)).mono (Ici_subset_Ici.2 (hT0.trans ht))) (fun t ht => ?_)
        (fun t ht => ?_)
      · have ht0 : 0 ≤ t := hT0.trans ht
        obtain ⟨hX, hS, hSin⟩ := hΩ t ht0
        have hSLt := hle_L t ht0
        have h1 := hT₀ t ((le_max_left _ _).trans ht)
        have hκμX : 0 ≤ κ * μ (x t 1) * x t 0 := by
          have := H.hμpos _ hS
          positivity
        have h2 : lam * (κ * μ (x t 1) * x t 0 * (Sstar - L)) ≤
            lam * (κ * μ (x t 1) * x t 0 * (Sstar - x t 1) +
              (Sin - x t 1) * extra μ b Sstar δ α (x t 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hlam0
          have := mul_le_mul_of_nonneg_left (show Sstar - L ≤ Sstar - x t 1 by linarith) hκμX
          have := mul_nonneg (show 0 ≤ Sin - x t 1 by linarith) (hu0 (x t 1))
          linarith
        have h3 : lam * (κ * μ (x t 1) * x t 0 * (Sstar - L)) =
            μ (x t 1) * x t 0 / (Sin - L) := by
          rw [div_eq_mul_one_div _ (Sin - L), ← hlam]
          ring
        have h4 := hμw t ht0 L (by linarith) hSLt
        linarith
      · have ht0 : 0 ≤ t := hT0.trans ht
        obtain ⟨hX, hS, hSin⟩ := hΩ t ht0
        have hw : 0 < x t 0 / (Sin - x t 1) := div_pos hX (by linarith)
        have h1 := Real.log_le_log hw (hbd' t ht0).2.2
        have h2 := mul_le_mul_of_nonneg_left (hle_L t ht0) hlam0
        linarith
    · have hb0 : 0 < b := lt_of_lt_of_le (mul_pos H.hp₀ hμL) hbL
      have hne : μ L ≠ μ Sstar := fun h => by
        have := H.hbalance
        rw [← h] at this
        linarith [H.hDstar]
      have huL := extra_pos (α := α) hb0 H.hδ (H.hμpos _ H.hSstar) hLlt.le hne
      have hucont : ContinuousAt (extra μ b Sstar δ α) L := by
        have he : extra μ b Sstar δ α = fun s => δ * b / Real.rpow (μ Sstar) (1 + α) *
            |μ (min s Sstar) - μ Sstar| ^ (1 + α) := by
          funext s
          rw [extra_eq_min H.hα]
          simp only [Real.rpow_eq_pow]
        rw [he]
        have hmin : ContinuousAt (fun s => μ (min s Sstar)) L := by
          have : ContinuousAt μ (min L Sstar) := by rw [min_eq_left hLlt.le]; exact hμcL
          exact ContinuousAt.comp (g := μ) (f := fun s => min s Sstar) (x := L) this
            (continuous_id.min continuous_const).continuousAt
        exact continuousAt_const.mul
          (((hmin.sub continuousAt_const).abs).rpow_const (Or.inr (by linarith [H.hα])))
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((hucont.tendsto.comp hSL).eventually
        (lt_mem_nhds (show extra μ b Sstar δ α L / 2 < extra μ b Sstar δ α L by linarith)))
      set T := max T₀ 0
      have hT0 : 0 ≤ T := le_max_right _ _
      refine false_of_deriv_ge (T := T) (c := (Sin - Sstar) * (extra μ b Sstar δ α L / 2))
        (B := Sstar) (by have := H.hSstarSin; positivity) (hSc.mono (Ici_subset_Ici.2 hT0))
        (fun t ht => hdS' 0 le_rfl t (hT0.trans ht)) (fun t ht => ?_)
        (fun t ht => hle t (hT0.trans ht))
      have ht0 : 0 ≤ t := hT0.trans ht
      obtain ⟨hX, hS, hSin⟩ := hΩ t ht0
      have h1 : extra μ b Sstar δ α L / 2 < extra μ b Sstar δ α (x t 1) :=
        hT₀ t ((le_max_left _ _).trans ht)
      have h2 : 0 ≤ κ * μ (x t 1) * x t 0 * (Sstar - x t 1) := by
        have := H.hμpos _ hS
        have : 0 ≤ Sstar - x t 1 := by linarith [hle t ht0]
        positivity
      have h3 : (Sin - Sstar) * (extra μ b Sstar δ α L / 2) ≤
          (Sin - x t 1) * extra μ b Sstar δ α (x t 1) :=
        mul_le_mul (by linarith [hle t ht0]) h1.le (by positivity) (by linarith)
      linarith
  · have hge : ∀ t, 0 ≤ t → Sstar ≤ x t 1 := fun t ht => by
      have h := le_of_deriv_nonpos_of_gt (a := 0) (b := t) (f := fun t => -x t 1) (M := -Sstar)
        (hSc.mono Icc_subset_Ici_self).neg (fun s hs => (hdS' 0 le_rfl s hs.1).neg)
        (show -x 0 1 ≤ -Sstar by linarith)
        (fun s hs hgt => by
          have hgt' : -Sstar < -x s 1 := hgt
          have := (H.substrate_rate_sign (hΩ s hs.1)).2 (by linarith)
          linarith) t ⟨ht, le_rfl⟩
      have h' : -x t 1 ≤ -Sstar := h
      linarith
    have hanti : ∀ t₁, 0 ≤ t₁ → ∀ t₂, t₁ ≤ t₂ → x t₂ 1 ≤ x t₁ 1 := fun t₁ ht₁ t₂ ht₂ =>
      le_of_deriv_nonpos_of_gt (a := t₁) (b := t₂) (f := fun t => x t 1) (M := x t₁ 1)
        (hSc.mono fun s (hs : s ∈ Icc t₁ t₂) => (ht₁.trans hs.1 : (0 : ℝ) ≤ s))
        (fun s hs => hdS' t₁ ht₁ s hs.1) le_rfl
        (fun s hs _ => H.substrate_rate_nonpos (hΩ s (ht₁.trans hs.1)) (hge s (ht₁.trans hs.1)))
        t₂ ⟨ht₂, le_rfl⟩
    set g : ℝ → ℝ := fun t => x (max t 0) 1 with hg
    have hga : Antitone g := fun a c hac => hanti _ (le_max_right _ _) _ (max_le_max hac le_rfl)
    have hgb : BddBelow (range g) := ⟨Sstar, by rintro _ ⟨t, rfl⟩; exact hge _ (le_max_right _ _)⟩
    set L := ⨅ t, g t with hLdef
    have hSL : Tendsto (fun t => x t 1) atTop (𝓝 L) :=
      (tendsto_atTop_ciInf hga hgb).congr' (eventually_atTop.2 ⟨0, fun t ht => by
        simp [g, max_eq_left ht]⟩)
    have hge_L : ∀ t, 0 ≤ t → L ≤ x t 1 := fun t ht => by
      have := ciInf_le hgb t
      simpa [g, max_eq_left ht] using this
    have hL_ge : Sstar ≤ L := le_ciInf fun t => hge _ (le_max_right _ _)
    rcases hL_ge.lt_or_eq with hLgt | hLeq
    swap
    · rwa [← hLeq] at hSL
    exfalso
    have hL0 : 0 < L := lt_trans H.hSstar hLgt
    have hLS0 : L ≤ x 0 1 := hge_L 0 le_rfl
    have hbL : b < p₀ * μ L := H.hA L ⟨hLgt.le, (hLS0.trans hx0.2.2.le)⟩
    have hμcL : ContinuousAt μ L := H.hμc.continuousAt (Ioi_mem_nhds hL0)
    have hμS : Tendsto (fun t => μ (x t 1)) atTop (𝓝 (μ L)) := hμcL.tendsto.comp hSL
    have hSin0 : 0 < Sin - x 0 1 := by linarith [hx0.2.2]
    set lam := 1 / (κ * (L - Sstar) * (Sin - x 0 1)) with hlamdef
    have hlam0 : 0 ≤ lam := by
      have : 0 < L - Sstar := by linarith
      positivity
    have hlam : lam * (κ * (L - Sstar)) = 1 / (Sin - x 0 1) := by
      have : 0 < L - Sstar := by linarith
      rw [hlamdef]
      field_simp
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (((hμS.const_mul p₀).sub_const b).eventually
      (lt_mem_nhds (show (p₀ * μ L - b) / 2 < p₀ * μ L - b by linarith)))
    set T := max T₀ 0
    have hT0 : 0 ≤ T := le_max_right _ _
    have hd : ∀ t, 0 ≤ t → HasDerivWithinAt
        (fun t => Real.log (x t 0 / (Sin - x t 1)) - lam * x t 1)
        (p₀ * μ (x t 1) - b - μ (x t 1) * (x t 0 / (Sin - x t 1)) -
          lam * (κ * μ (x t 1) * x t 0 * (Sstar - x t 1) +
            (Sin - x t 1) * extra μ b Sstar δ α (x t 1))) (Ici 0) t := fun t ht =>
      (hdlog t ht).sub ((hdS t ht).const_mul lam)
    refine false_of_deriv_ge (T := T) (c := (p₀ * μ L - b) / 2)
      (B := Real.log W - lam * L) (by linarith)
      (fun t ht => (hd t (hT0.trans ht)).continuousWithinAt.mono (Ici_subset_Ici.2 hT0))
      (fun t ht => (hd t (hT0.trans ht)).mono (Ici_subset_Ici.2 (hT0.trans ht))) (fun t ht => ?_)
      (fun t ht => ?_)
    · have ht0 : 0 ≤ t := hT0.trans ht
      obtain ⟨hX, hS, hSin⟩ := hΩ t ht0
      have hLS := hge_L t ht0
      have hS0 := hanti 0 le_rfl t ht0
      have h1 := hT₀ t ((le_max_left _ _).trans ht)
      have hext : extra μ b Sstar δ α (x t 1) = 0 := extra_of_lt (by linarith)
      have hκμX : 0 ≤ κ * μ (x t 1) * x t 0 := by
        have := H.hμpos _ hS
        positivity
      have e : -(lam * (κ * μ (x t 1) * x t 0 * (Sstar - x t 1))) =
          lam * (κ * μ (x t 1) * x t 0 * (x t 1 - Sstar)) := by ring
      have h2 : lam * (κ * μ (x t 1) * x t 0 * (L - Sstar)) ≤
          lam * (κ * μ (x t 1) * x t 0 * (x t 1 - Sstar)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (show L - Sstar ≤ x t 1 - Sstar by linarith) hκμX) hlam0
      have h3 : lam * (κ * μ (x t 1) * x t 0 * (L - Sstar)) =
          μ (x t 1) * x t 0 / (Sin - x 0 1) := by
        rw [div_eq_mul_one_div _ (Sin - x 0 1), ← hlam]
        ring
      have h4 := hμw t ht0 (x 0 1) hx0.2.2 hS0
      rw [hext, mul_zero, add_zero]
      linarith
    · have ht0 : 0 ≤ t := hT0.trans ht
      obtain ⟨hX, hS, hSin⟩ := hΩ t ht0
      have hw : 0 < x t 0 / (Sin - x t 1) := div_pos hX (by linarith)
      have h1 := Real.log_le_log hw (hbd' t ht0).2.2
      have h2 := mul_le_mul_of_nonneg_left (hge_L t ht0) hlam0
      linarith

end Limit

/-! ### A Lyapunov function near the target -/

/-- **The pointwise Lyapunov inequality.** With $S' = k \mu X (S^* - S) + (S_{in} - S) u$ where
$(S - S^*) u \le 0$, $X = w (S_{in} - S)$ and $w' = w(-\mu (w - w^*) + f)$ with
$|f| \le L |S - S^*|$, the function $V = (S - S^*)^2 + c (w - w^*)^2$ satisfies
$V' \le -w (k \mu_{lo} \sigma (S - S^*)^2 + c \mu_{lo} (w - w^*)^2)$. -/
private theorem lyap_ineq {k μ μlo σ L c w ws u f Sin S Ss : ℝ}
    (hk : 0 < k) (hμ : μlo ≤ μ) (hμlo : 0 < μlo) (hσ : σ ≤ Sin - S) (hσ0 : 0 < σ)
    (hw : 0 < w) (hc : 0 < c) (hcL : c * L ^ 2 ≤ k * μlo ^ 2 * σ)
    (hu : (S - Ss) * u ≤ 0) (hf : |f| ≤ L * |S - Ss|) :
    2 * (S - Ss) * (k * μ * (w * (Sin - S)) * (Ss - S) + (Sin - S) * u) +
        2 * c * (w - ws) * (w * (-μ * (w - ws) + f)) ≤
      -w * (k * μlo * σ * (S - Ss) ^ 2 + c * μlo * (w - ws) ^ 2) := by
  have hSin : 0 < Sin - S := lt_of_lt_of_le hσ0 hσ
  have h1 : 2 * (S - Ss) * ((Sin - S) * u) ≤ 0 := by nlinarith
  have h2 : k * μlo * σ * (S - Ss) ^ 2 * w ≤ k * μ * (Sin - S) * (S - Ss) ^ 2 * w := by
    have : k * μlo * σ ≤ k * μ * (Sin - S) := by
      have := mul_le_mul hμ hσ hσ0.le (hμlo.le.trans hμ)
      nlinarith
    have hsq : 0 ≤ (S - Ss) ^ 2 * w := by positivity
    nlinarith
  have h3 : 2 * c * w * ((w - ws) * f) ≤
      c * μlo * w * (w - ws) ^ 2 + c * L ^ 2 / μlo * w * (S - Ss) ^ 2 := by
    have hab : |(w - ws) * f| ≤ |w - ws| * (L * |S - Ss|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)
    have hx := le_abs_self ((w - ws) * f)
    have amgm : 2 * |w - ws| * (L * |S - Ss|) ≤
        μlo * (w - ws) ^ 2 + L ^ 2 / μlo * (S - Ss) ^ 2 := by
      have e1 : (w - ws) ^ 2 = |w - ws| ^ 2 := (sq_abs _).symm
      have e2 : (S - Ss) ^ 2 = |S - Ss| ^ 2 := (sq_abs _).symm
      rw [e1, e2]
      set a := |w - ws|
      set b := L * |S - Ss|
      have hb2 : L ^ 2 / μlo * |S - Ss| ^ 2 = b ^ 2 / μlo := by
        simp only [b]; ring
      rw [hb2]
      have h := two_mul_le_add_sq (μlo * a) b
      have key : μlo * (μlo * a ^ 2 + b ^ 2 / μlo) = (μlo * a) ^ 2 + b ^ 2 := by
        field_simp
      have : μlo * (2 * a * b) ≤ μlo * (μlo * a ^ 2 + b ^ 2 / μlo) := by
        rw [key]; linarith
      exact le_of_mul_le_mul_left this hμlo
    have hcw : 0 < c * w := by positivity
    have step : 2 * c * w * ((w - ws) * f) ≤ c * w * (2 * |w - ws| * (L * |S - Ss|)) := by
      have := mul_le_mul_of_nonneg_left (hx.trans hab) (by positivity : (0 : ℝ) ≤ 2 * c * w)
      linarith
    calc 2 * c * w * ((w - ws) * f) ≤ c * w * (2 * |w - ws| * (L * |S - Ss|)) := step
      _ ≤ c * w * (μlo * (w - ws) ^ 2 + L ^ 2 / μlo * (S - Ss) ^ 2) :=
          mul_le_mul_of_nonneg_left amgm hcw.le
      _ = c * μlo * w * (w - ws) ^ 2 + c * L ^ 2 / μlo * w * (S - Ss) ^ 2 := by ring
  have h4 : c * L ^ 2 / μlo * w * (S - Ss) ^ 2 ≤ k * μlo * σ * w * (S - Ss) ^ 2 := by
    have : c * L ^ 2 / μlo ≤ k * μlo * σ := by
      rw [div_le_iff₀ hμlo]; nlinarith
    have hsq : 0 ≤ w * (S - Ss) ^ 2 := by positivity
    nlinarith
  have h5 : c * μlo * w * (w - ws) ^ 2 ≤ c * μ * w * (w - ws) ^ 2 := by
    have hsq : 0 ≤ c * w * (w - ws) ^ 2 := by positivity
    nlinarith
  nlinarith [sq_nonneg (S - Ss), sq_nonneg (w - ws)]

/-- The Lyapunov function $V = (S - S^*)^2 + c (w - w^*)^2$, with $w = X / (S_{in} - S)$ and
$w^* = X^* / (S_{in} - S^*)$. -/
private noncomputable def lyap (Sin Xstar Sstar c : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  (y 1 - Sstar) ^ 2 + c * (y 0 / (Sin - y 1) - Xstar / (Sin - Sstar)) ^ 2

/-- The Lyapunov function is nonnegative for $c \ge 0$. -/
private theorem lyap_nonneg {Sin Xstar Sstar c : ℝ} (hc : 0 ≤ c) (y : Fin 2 → ℝ) :
    0 ≤ lyap Sin Xstar Sstar c y := by
  unfold lyap
  positivity

section Lyapunov

variable {μ : ℝ → ℝ} {p₀ b Sin Dstar Xstar Sstar δ α : ℝ}

/-- **Local constants.** Near $S^*$ the growth rate is Lipschitz at $S^*$ and keeps
$p_0 \mu - b \ge D^*/2$, and $V = (S - S^*)^2 + c (w - w^*)^2$, with $w = X / (S_{in} - S)$ and
$w^* = X^* / (S_{in} - S^*)$, decays at rate $a w$ along the closed loop. -/
private theorem Hyp.exists_local (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α)
    (hdiff : DifferentiableAt ℝ μ Sstar) :
    ∃ ρ c a Lμ : ℝ, 0 < ρ ∧ 0 < c ∧ 0 < a ∧ 0 ≤ Lμ ∧ ρ < Sstar ∧ 2 * ρ < Sin - Sstar ∧
      (∀ s, |s - Sstar| ≤ ρ → |μ s - μ Sstar| ≤ Lμ * |s - Sstar| ∧ Dstar / 2 ≤ p₀ * μ s - b) ∧
      ∀ y ∈ stateSpace Sin, |y 1 - Sstar| ≤ ρ →
        2 * (y 1 - Sstar) * (Dstar / (μ Sstar * Xstar) * μ (y 1) * y 0 * (Sstar - y 1) +
          (Sin - y 1) * extra μ b Sstar δ α (y 1)) +
          2 * c * (y 0 / (Sin - y 1) - Xstar / (Sin - Sstar)) *
            (y 0 / (Sin - y 1) * (p₀ * μ (y 1) - b - μ (y 1) * (y 0 / (Sin - y 1)))) ≤
        -(a * (y 0 / (Sin - y 1))) * lyap Sin Xstar Sstar c y := by
  have hk := H.k_pos
  set κ := Dstar / (μ Sstar * Xstar) with hκ
  have hμs := H.hμpos _ H.hSstar
  have hSinS : 0 < Sin - Sstar := by linarith [H.hSstarSin]
  set ws := Xstar / (Sin - Sstar) with hws
  have hwsμ : μ Sstar * ws = Dstar := by
    have h := H.hk
    have hX0 := H.hXstar.ne'
    rw [hws]
    field_simp at h ⊢
    linarith
  obtain ⟨Lμ, hLμ0, hLμ⟩ := hdiff.hasDerivAt.isBigO_sub.exists_nonneg
  have hev := hLμ.bound.and ((hdiff.continuousAt.const_mul p₀).sub_const b |>.eventually
    (lt_mem_nhds (show Dstar / 2 < p₀ * μ Sstar - b by linarith [H.hbalance, H.hDstar]))) |>.and
    (hdiff.continuousAt.eventually (lt_mem_nhds (show μ Sstar / 2 < μ Sstar by linarith)))
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1 hev
  set ρ := min (ε / 2) (min (Sstar / 2) ((Sin - Sstar) / 4)) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (lt_min (by linarith [H.hSstar]) (by linarith))
  have hρε : ρ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρS : ρ < Sstar := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (by linarith [H.hSstar])
  have hρSin : 2 * ρ < Sin - Sstar := by
    have := (min_le_right (ε / 2) _).trans (min_le_right (Sstar / 2) ((Sin - Sstar) / 4))
    linarith
  have hloc : ∀ s, |s - Sstar| ≤ ρ → (‖μ s - μ Sstar‖ ≤ Lμ * ‖s - Sstar‖ ∧
      Dstar / 2 < p₀ * μ s - b) ∧ μ Sstar / 2 < μ s := fun s hs =>
    hεball (show dist s Sstar < ε by rw [Real.dist_eq]; linarith)
  set μlo := μ Sstar / 2
  set σ := (Sin - Sstar) / 2
  set L := |p₀ - ws| * Lμ
  set c := κ * μlo ^ 2 * σ / (L ^ 2 + 1) with hc
  have hμlo : 0 < μlo := by positivity
  have hσ0 : 0 < σ := by positivity
  have hc0 : 0 < c := by positivity
  have hcL : c * L ^ 2 ≤ κ * μlo ^ 2 * σ := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg L, show 0 < κ * μlo ^ 2 * σ by positivity]
  refine ⟨ρ, c, min (κ * μlo * σ) μlo, Lμ, hρ0, hc0, lt_min (by positivity) hμlo, hLμ0, hρS,
    hρSin, fun s hs => ⟨by simpa [Real.norm_eq_abs] using (hloc s hs).1.1, (hloc s hs).1.2.le⟩,
    fun y hy hyS => ?_⟩
  unfold lyap
  rw [← hws]
  obtain ⟨hX, hS, hSin⟩ := hy
  obtain ⟨⟨hlip, -⟩, hμy⟩ := hloc _ hyS
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  have hSinS' : σ ≤ Sin - y 1 := by
    have := (abs_le.1 hyS).2
    simp only [σ]
    linarith
  set w := y 0 / (Sin - y 1) with hw
  have hw0 : 0 < w := div_pos hX (by linarith)
  have hXw : y 0 = w * (Sin - y 1) := (div_mul_cancel₀ _ (by linarith : Sin - y 1 ≠ 0)).symm
  have hu : (y 1 - Sstar) * extra μ b Sstar δ α (y 1) ≤ 0 := by
    rcases le_or_gt (y 1) Sstar with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (extra_nonneg H.hb H.hδ.le hμs _)
    · rw [extra_of_lt h, mul_zero]
  have hf : |(p₀ - ws) * (μ (y 1) - μ Sstar)| ≤ L * |y 1 - Sstar| := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
  have key := lyap_ineq (k := κ) (μ := μ (y 1)) (ws := ws) hk hμy.le hμlo hSinS' hσ0 hw0 hc0 hcL
    hu hf
  have hw' : w * (p₀ * μ (y 1) - b - μ (y 1) * w) =
      w * (-μ (y 1) * (w - ws) + (p₀ - ws) * (μ (y 1) - μ Sstar)) := by
    linear_combination w * (H.hbalance - hwsμ)
  rw [hXw, hw']
  refine key.trans ?_
  have hd2 := sq_nonneg (y 1 - Sstar)
  have he2 := sq_nonneg (w - ws)
  have hm1 := min_le_left (κ * μlo * σ) μlo
  have hm2 := min_le_right (κ * μlo * σ) μlo
  nlinarith [mul_le_mul_of_nonneg_right hm1 (mul_nonneg hw0.le hd2),
    mul_le_mul_of_nonneg_right hm2 (mul_nonneg (mul_nonneg hw0.le hc0.le) he2)]

end Lyapunov

section Decay

variable {μ : ℝ → ℝ} {p₀ b Sin Dstar Xstar Sstar δ α : ℝ}

/-- The derivative of the Lyapunov function along the closed loop. -/
private theorem hasDerivWithinAt_lyap (hp₀ : p₀ ≠ 0)
    (hk : Dstar / (μ Sstar * Xstar) * (Sin - Sstar) = 1) {x : ℝ → Fin 2 → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α (x t)) s t)
    (hS : x t 1 < Sin) (c : ℝ) :
    HasDerivWithinAt (fun t => lyap Sin Xstar Sstar c (x t))
      (2 * (x t 1 - Sstar) * (Dstar / (μ Sstar * Xstar) * μ (x t 1) * x t 0 * (Sstar - x t 1) +
          (Sin - x t 1) * extra μ b Sstar δ α (x t 1)) +
        2 * c * (x t 0 / (Sin - x t 1) - Xstar / (Sin - Sstar)) *
          (x t 0 / (Sin - x t 1) * (p₀ * μ (x t 1) - b - μ (x t 1) * (x t 0 / (Sin - x t 1)))))
      s t := by
  have hS' := (hasDerivWithinAt_substrate hp₀ hk hx).sub_const Sstar
  have hw' := (hasDerivWithinAt_ratio hp₀ hk hx hS).sub_const (Xstar / (Sin - Sstar))
  have h := (hS'.mul hS').add ((hw'.mul hw').const_mul c)
  have e : (fun t => lyap Sin Xstar Sstar c (x t)) = fun t =>
      (x t 1 - Sstar) * (x t 1 - Sstar) + c * ((x t 0 / (Sin - x t 1) - Xstar / (Sin - Sstar)) *
        (x t 0 / (Sin - x t 1) - Xstar / (Sin - Sstar))) := by
    funext t
    simp only [lyap, sq]
  rw [e]
  convert h using 1
  ring

/-- **Decay of the Lyapunov function** on a segment along which the substrate stays within $\rho$
of $S^*$ and $w \ge w_{lo}$. -/
private theorem lyap_decay (hp₀ : p₀ ≠ 0) (hk : Dstar / (μ Sstar * Xstar) * (Sin - Sstar) = 1)
    {ρ c a wlo : ℝ} (hc : 0 ≤ c) (ha : 0 < a)
    (hV : ∀ y ∈ stateSpace Sin, |y 1 - Sstar| ≤ ρ →
      2 * (y 1 - Sstar) * (Dstar / (μ Sstar * Xstar) * μ (y 1) * y 0 * (Sstar - y 1) +
        (Sin - y 1) * extra μ b Sstar δ α (y 1)) +
        2 * c * (y 0 / (Sin - y 1) - Xstar / (Sin - Sstar)) *
          (y 0 / (Sin - y 1) * (p₀ * μ (y 1) - b - μ (y 1) * (y 0 / (Sin - y 1)))) ≤
      -(a * (y 0 / (Sin - y 1))) * lyap Sin Xstar Sstar c y)
    {x : ℝ → Fin 2 → ℝ} {t₀ t₁ : ℝ}
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x
      (closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α (x t)) (Icc t₀ t₁) t)
    (hΩ : ∀ t ∈ Icc t₀ t₁, x t ∈ stateSpace Sin) (hρ : ∀ t ∈ Icc t₀ t₁, |x t 1 - Sstar| ≤ ρ)
    (hw : ∀ t ∈ Icc t₀ t₁, wlo ≤ x t 0 / (Sin - x t 1)) :
    ∀ t ∈ Icc t₀ t₁, lyap Sin Xstar Sstar c (x t) ≤
      lyap Sin Xstar Sstar c (x t₀) * Real.exp (-(a * wlo) * (t - t₀)) := by
  have hd := fun t (ht : t ∈ Icc t₀ t₁) => hasDerivWithinAt_lyap hp₀ hk (hx t ht) (hΩ t ht).2.2 c
  refine le_exp_mul_of_deriv_le (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => hasDerivWithinAt_Ici_of_Icc ht (hd t (Ico_subset_Icc_self ht))) fun t ht => ?_
  have ht' := Ico_subset_Icc_self ht
  have h1 := hV _ (hΩ t ht') (hρ t ht')
  have hV0 := lyap_nonneg (Sin := Sin) (Xstar := Xstar) (Sstar := Sstar) hc (x t)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw t ht') ha.le) hV0
  linarith

/-- Below the level $\min(\rho^2, c (w^*/2)^2)$ the substrate is within $\rho$ of $S^*$ and
$w \ge w^*/2$. -/
private theorem lyap_region {Sin Xstar Sstar ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < c)
    (hws : 0 < Xstar / (Sin - Sstar)) {y : Fin 2 → ℝ}
    (hy : lyap Sin Xstar Sstar c y ≤ min (ρ ^ 2) (c * (Xstar / (Sin - Sstar) / 2) ^ 2)) :
    |y 1 - Sstar| ≤ ρ ∧ Xstar / (Sin - Sstar) / 2 ≤ y 0 / (Sin - y 1) := by
  unfold lyap at hy
  have h1 := (le_min_iff.1 hy).1
  have h2 := (le_min_iff.1 hy).2
  have hd : (y 1 - Sstar) ^ 2 ≤ ρ ^ 2 := by
    have := mul_nonneg hc.le (sq_nonneg (y 0 / (Sin - y 1) - Xstar / (Sin - Sstar)))
    linarith
  have he : (y 0 / (Sin - y 1) - Xstar / (Sin - Sstar)) ^ 2 ≤ (Xstar / (Sin - Sstar) / 2) ^ 2 := by
    have := sq_nonneg (y 1 - Sstar)
    have h3 : c * (y 0 / (Sin - y 1) - Xstar / (Sin - Sstar)) ^ 2 ≤
        c * (Xstar / (Sin - Sstar) / 2) ^ 2 := by linarith
    exact le_of_mul_le_mul_left h3 hc
  have habs : ∀ u v : ℝ, 0 ≤ v → u ^ 2 ≤ v ^ 2 → |u| ≤ v := fun u v hv h =>
    (sq_le_sq.1 h).trans_eq (abs_of_nonneg hv)
  refine ⟨habs _ _ hρ hd, ?_⟩
  have := (abs_le.1 (habs _ _ (half_pos hws).le he)).1
  linarith

/-- The squared distance to the target is at most a constant times the Lyapunov function. -/
private theorem norm_sq_le_lyap {Sin Xstar Sstar c : ℝ} (hc : 0 < c)
    (hws : 0 ≤ Xstar / (Sin - Sstar)) (hSstarSin : Sstar < Sin) {y : Fin 2 → ℝ}
    (hy : y ∈ stateSpace Sin) :
    ‖y - ![Xstar, Sstar]‖ ^ 2 ≤
      2 * (Sin ^ 2 / c + (Xstar / (Sin - Sstar) + 1) ^ 2) * lyap Sin Xstar Sstar c y := by
  obtain ⟨hX, hS, hSin⟩ := hy
  set ws := Xstar / (Sin - Sstar) with hwsdef
  set w := y 0 / (Sin - y 1) with hw
  have hSinS : 0 < Sin - y 1 := by linarith
  have hXs : Xstar = ws * (Sin - Sstar) := by
    rw [hwsdef]; field_simp [(by linarith : Sin - Sstar ≠ 0)]
  have hy0 : y 0 = w * (Sin - y 1) := (div_mul_cancel₀ _ hSinS.ne').symm
  set R := Sin * |w - ws| + (ws + 1) * |y 1 - Sstar| with hR
  have hR0 : 0 ≤ R := add_nonneg (mul_nonneg (by linarith) (abs_nonneg _))
    (mul_nonneg (by linarith) (abs_nonneg _))
  have hnorm : ‖y - ![Xstar, Sstar]‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR0).2 fun i => ?_
    fin_cases i
    · change |y 0 - Xstar| ≤ R
      have e : y 0 - Xstar = (w - ws) * (Sin - y 1) - ws * (y 1 - Sstar) := by
        rw [hy0, hXs]; ring
      rw [e]
      calc |(w - ws) * (Sin - y 1) - ws * (y 1 - Sstar)|
          ≤ |w - ws| * (Sin - y 1) + ws * |y 1 - Sstar| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos hSinS, abs_of_nonneg hws]
        _ ≤ R := by
            have := mul_le_mul_of_nonneg_left (show Sin - y 1 ≤ Sin by linarith)
              (abs_nonneg (w - ws))
            have := abs_nonneg (y 1 - Sstar)
            simp only [hR]
            nlinarith
    · change |y 1 - Sstar| ≤ R
      have := mul_nonneg (show (0 : ℝ) ≤ Sin by linarith) (abs_nonneg (w - ws))
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ws + 1 by linarith)
        (abs_nonneg (y 1 - Sstar))
      simp only [hR]
      linarith
  have h1 : ‖y - ![Xstar, Sstar]‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have h2 : R ^ 2 ≤ 2 * (Sin * |w - ws|) ^ 2 + 2 * ((ws + 1) * |y 1 - Sstar|) ^ 2 := by
    simp only [hR]
    nlinarith [sq_nonneg (Sin * |w - ws| - (ws + 1) * |y 1 - Sstar|)]
  have h3 : 2 * (Sin * |w - ws|) ^ 2 + 2 * ((ws + 1) * |y 1 - Sstar|) ^ 2 ≤
      2 * (Sin ^ 2 / c + (ws + 1) ^ 2) * lyap Sin Xstar Sstar c y := by
    unfold lyap
    rw [← hw, ← hwsdef]
    have e1 : (Sin * |w - ws|) ^ 2 = Sin ^ 2 / c * (c * (w - ws) ^ 2) := by
      rw [mul_pow, sq_abs]; field_simp
    have e2 : ((ws + 1) * |y 1 - Sstar|) ^ 2 = (ws + 1) ^ 2 * (y 1 - Sstar) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [e1, e2]
    have := mul_nonneg (div_nonneg (sq_nonneg Sin) hc.le) (sq_nonneg (y 1 - Sstar))
    have := mul_nonneg (sq_nonneg (ws + 1)) (mul_nonneg hc.le (sq_nonneg (w - ws)))
    nlinarith
  linarith

/-- Near the target, the Lyapunov function is at most a constant times the squared distance to
the target. -/
private theorem lyap_le_norm_sq {Sin Xstar Sstar c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (hρSin : 2 * ρ < Sin - Sstar) (hws : 0 ≤ Xstar / (Sin - Sstar)) {y : Fin 2 → ℝ}
    (hy : ‖y - ![Xstar, Sstar]‖ ≤ ρ) :
    lyap Sin Xstar Sstar c y ≤
      (1 + c * (1 + Xstar / (Sin - Sstar)) ^ 2 / (Sin - Sstar - ρ) ^ 2) *
        ‖y - ![Xstar, Sstar]‖ ^ 2 := by
  set r := ‖y - ![Xstar, Sstar]‖ with hr
  set ws := Xstar / (Sin - Sstar) with hwsdef
  have h0 : |y 0 - Xstar| ≤ r := norm_le_pi_norm (y - ![Xstar, Sstar]) 0
  have h1 : |y 1 - Sstar| ≤ r := norm_le_pi_norm (y - ![Xstar, Sstar]) 1
  have hσ : 0 < Sin - Sstar - ρ := by linarith
  have hSinS : Sin - Sstar - ρ ≤ Sin - y 1 := by linarith [(abs_le.1 (h1.trans hy)).2]
  have hSin1 : 0 < Sin - y 1 := lt_of_lt_of_le hσ hSinS
  have hXs : Xstar = ws * (Sin - Sstar) := by
    rw [hwsdef]; field_simp [(by linarith : Sin - Sstar ≠ 0)]
  have hew : y 0 / (Sin - y 1) - ws = ((y 0 - Xstar) + ws * (y 1 - Sstar)) / (Sin - y 1) := by
    rw [hXs]; field_simp; ring
  have hnum : |(y 0 - Xstar) + ws * (y 1 - Sstar)| ≤ (1 + ws) * r := by
    calc _ ≤ |y 0 - Xstar| + |ws * (y 1 - Sstar)| := abs_add_le _ _
      _ = |y 0 - Xstar| + ws * |y 1 - Sstar| := by rw [abs_mul, abs_of_nonneg hws]
      _ ≤ r + ws * r := add_le_add h0 (mul_le_mul_of_nonneg_left h1 hws)
      _ = (1 + ws) * r := by ring
  have hewb : |y 0 / (Sin - y 1) - ws| ≤ (1 + ws) * r / (Sin - Sstar - ρ) := by
    rw [hew, abs_div, abs_of_pos hSin1]
    exact div_le_div₀ (by positivity) hnum hσ hSinS
  have hew2 : (y 0 / (Sin - y 1) - ws) ^ 2 ≤ ((1 + ws) * r / (Sin - Sstar - ρ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hewb 2
  have hd2 : (y 1 - Sstar) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  unfold lyap
  rw [← hwsdef]
  have h3 : c * (y 0 / (Sin - y 1) - ws) ^ 2 ≤ c * ((1 + ws) * r / (Sin - Sstar - ρ)) ^ 2 :=
    mul_le_mul_of_nonneg_left hew2 hc
  have e : c * ((1 + ws) * r / (Sin - Sstar - ρ)) ^ 2 =
      c * (1 + ws) ^ 2 / (Sin - Sstar - ρ) ^ 2 * r ^ 2 := by
    field_simp
  linarith

end Decay

section Stability

variable {μ : ℝ → ℝ} {p₀ b Sin Dstar Xstar Sstar δ α : ℝ}

/-- **Trapping below a level.** A solution segment that starts below the level
$\min(\rho^2, c (w^*/2)^2)$ stays below it, and its Lyapunov function decays at rate
$a w^* / 2$. -/
private theorem lyap_trapped (hp₀ : p₀ ≠ 0) (hk : Dstar / (μ Sstar * Xstar) * (Sin - Sstar) = 1)
    {ρ c a : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < c) (ha : 0 < a) (hws : 0 < Xstar / (Sin - Sstar))
    (hV : ∀ y ∈ stateSpace Sin, |y 1 - Sstar| ≤ ρ →
      2 * (y 1 - Sstar) * (Dstar / (μ Sstar * Xstar) * μ (y 1) * y 0 * (Sstar - y 1) +
        (Sin - y 1) * extra μ b Sstar δ α (y 1)) +
        2 * c * (y 0 / (Sin - y 1) - Xstar / (Sin - Sstar)) *
          (y 0 / (Sin - y 1) * (p₀ * μ (y 1) - b - μ (y 1) * (y 0 / (Sin - y 1)))) ≤
      -(a * (y 0 / (Sin - y 1))) * lyap Sin Xstar Sstar c y)
    {T : ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ ↦ closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α)
      (Icc 0 T)) (hΩ : ∀ t ∈ Icc 0 T, x t ∈ stateSpace Sin)
    (hV0 : lyap Sin Xstar Sstar c (x 0) < min (ρ ^ 2) (c * (Xstar / (Sin - Sstar) / 2) ^ 2)) :
    ∀ t ∈ Icc 0 T, lyap Sin Xstar Sstar c (x t) ≤
      lyap Sin Xstar Sstar c (x 0) * Real.exp (-(a * (Xstar / (Sin - Sstar) / 2)) * (t - 0)) := by
  set v₀ := min (ρ ^ 2) (c * (Xstar / (Sin - Sstar) / 2) ^ 2) with hv₀
  have hd := fun t (ht : t ∈ Icc 0 T) => hasDerivWithinAt_lyap hp₀ hk (hx t ht) (hΩ t ht).2.2 c
  have hstay : ∀ t ∈ Icc 0 T, lyap Sin Xstar Sstar c (x t) < v₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t₁, ht₁, hge⟩ := hcon
    obtain ⟨τ, hτ, hgτ, hbefore⟩ := ContinuousOn.exists_first_eq
      (g := fun t => lyap Sin Xstar Sstar c (x t)) ht₁.1
      (fun s hs => ((hd s ⟨hs.1, hs.2.trans ht₁.2⟩).continuousWithinAt).mono
        (Icc_subset_Icc_right ht₁.2)) hV0 hge
    have hτT : τ ≤ T := hτ.2.trans ht₁.2
    have hle : ∀ s ∈ Icc 0 τ, lyap Sin Xstar Sstar c (x s) ≤ v₀ := fun s hs => by
      rcases hs.2.lt_or_eq with h | h
      · exact (hbefore s ⟨hs.1, h⟩).le
      · rw [h]; exact hgτ.le
    have hreg := fun s (hs : s ∈ Icc 0 τ) => lyap_region hρ hc hws (hle s hs)
    have hdec : lyap Sin Xstar Sstar c (x τ) ≤ lyap Sin Xstar Sstar c (x 0) *
        Real.exp (-(a * (Xstar / (Sin - Sstar) / 2)) * (τ - 0)) :=
      lyap_decay hp₀ hk hc.le ha hV
        (fun s hs => (hx s ⟨hs.1, hs.2.trans hτT⟩).mono (Icc_subset_Icc_right hτT))
        (fun s hs => hΩ s ⟨hs.1, hs.2.trans hτT⟩) (fun s hs => (hreg s hs).1)
        (fun s hs => (hreg s hs).2) τ ⟨hτ.1, le_rfl⟩
    have hexp : Real.exp (-(a * (Xstar / (Sin - Sstar) / 2)) * (τ - 0)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
        (by linarith [hτ.1]))
    have h0 := lyap_nonneg (Sin := Sin) (Xstar := Xstar) (Sstar := Sstar) hc.le (x 0)
    have h1 := mul_le_of_le_one_right h0 hexp
    have hgτ' : lyap Sin Xstar Sstar c (x τ) = v₀ := hgτ
    linarith
  have hreg := fun s (hs : s ∈ Icc 0 T) => lyap_region hρ hc hws (hstay s hs).le
  exact lyap_decay hp₀ hk hc.le ha hV hx hΩ (fun s hs => (hreg s hs).1) (fun s hs => (hreg s hs).2)

/-- From $N^2 \le A (B n^2 E^2)$ with $A, B > 0$ and $n, E \ge 0$, $N \le (AB + 1) E n$. -/
private theorem le_of_sq_le_bound {N A B n E : ℝ} (hN : 0 ≤ N) (hA : 0 < A) (hB : 0 < B)
    (hn : 0 ≤ n) (hE : 0 ≤ E) (h : N ^ 2 ≤ A * (B * n ^ 2 * E ^ 2)) :
    N ≤ (A * B + 1) * E * n := by
  rw [← pow_le_pow_iff_left₀ hN (by positivity) two_ne_zero]
  have hAB : A * B ≤ (A * B + 1) ^ 2 := by nlinarith [mul_pos hA hB]
  have hnE : 0 ≤ n ^ 2 * E ^ 2 := by positivity
  calc N ^ 2 ≤ A * B * (n ^ 2 * E ^ 2) := by linarith
    _ ≤ (A * B + 1) ^ 2 * (n ^ 2 * E ^ 2) := mul_le_mul_of_nonneg_right hAB hnE
    _ = ((A * B + 1) * E * n) ^ 2 := by ring

/-- **Local exponential stability** of the target on solution segments. -/
private theorem Hyp.local_exponential (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α)
    (hdiff : DifferentiableAt ℝ μ Sstar) :
    ∃ C rate r : ℝ, 0 < C ∧ 0 < rate ∧ 0 < r ∧
      ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 2 → ℝ,
        IsIntegralCurveOn x (fun _ ↦ closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α)
          (Icc 0 T) → x 0 ∈ stateSpace Sin → ‖x 0 - ![Xstar, Sstar]‖ < r → ∀ t ∈ Icc 0 T,
          ‖x t - ![Xstar, Sstar]‖ ≤ C * Real.exp (-rate * t) * ‖x 0 - ![Xstar, Sstar]‖ := by
  obtain ⟨ρ, c, a, Lμ, hρ, hc, ha, -, hρS, hρSin, -, hV⟩ := H.exists_local hdiff
  have hSinS : 0 < Sin - Sstar := by linarith [H.hSstarSin]
  have hws : 0 < Xstar / (Sin - Sstar) := div_pos H.hXstar hSinS
  have hv₀0 : 0 < min (ρ ^ 2) (c * (Xstar / (Sin - Sstar) / 2) ^ 2) :=
    lt_min (by positivity) (by positivity)
  have hA0 : 0 < 2 * (Sin ^ 2 / c + (Xstar / (Sin - Sstar) + 1) ^ 2) := by positivity
  have hB1 : 1 ≤ 1 + c * (1 + Xstar / (Sin - Sstar)) ^ 2 / (Sin - Sstar - ρ) ^ 2 := by
    have : 0 ≤ c * (1 + Xstar / (Sin - Sstar)) ^ 2 / (Sin - Sstar - ρ) ^ 2 := by positivity
    linarith
  have hB0 := lt_of_lt_of_le one_pos hB1
  set A := 2 * (Sin ^ 2 / c + (Xstar / (Sin - Sstar) + 1) ^ 2) with hA
  set B := 1 + c * (1 + Xstar / (Sin - Sstar)) ^ 2 / (Sin - Sstar - ρ) ^ 2 with hB
  set v₀ := min (ρ ^ 2) (c * (Xstar / (Sin - Sstar) / 2) ^ 2) with hv₀
  refine ⟨A * B + 1, a * (Xstar / (Sin - Sstar) / 2) / 2, min ρ (v₀ / (B * ρ)),
    by positivity, by positivity, lt_min hρ (by positivity), ?_⟩
  intro T hT x hx hx0 hr t ht
  have hΩ := H.mem_stateSpace hx hx0
  set n₀ := ‖x 0 - ![Xstar, Sstar]‖ with hn₀
  have hn₀0 : 0 ≤ n₀ := norm_nonneg _
  have hn₀ρ : n₀ ≤ ρ := (lt_of_lt_of_le hr (min_le_left _ _)).le
  have hlyap0 : lyap Sin Xstar Sstar c (x 0) ≤ B * n₀ ^ 2 :=
    lyap_le_norm_sq hc.le hρ.le hρSin hws.le hn₀ρ
  have hV0 : lyap Sin Xstar Sstar c (x 0) < v₀ := by
    have h2 : B * n₀ ^ 2 ≤ B * ρ * n₀ := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hn₀ρ (mul_nonneg hB0.le hn₀0) |>.trans_eq (by ring)
    have h3 : B * ρ * n₀ < v₀ := by
      have := lt_of_lt_of_le hr (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    linarith
  have hdec := lyap_trapped (b := b) (δ := δ) (α := α) H.hp₀.ne' H.hk hρ.le hc ha hws hV hx hΩ
    hV0 t ht
  have h1 : ‖x t - ![Xstar, Sstar]‖ ^ 2 ≤ A * lyap Sin Xstar Sstar c (x t) :=
    norm_sq_le_lyap hc hws.le H.hSstarSin (hΩ t ht)
  have hE : Real.exp (-(a * (Xstar / (Sin - Sstar) / 2)) * (t - 0)) =
      Real.exp (-(a * (Xstar / (Sin - Sstar) / 2) / 2) * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hE] at hdec
  refine (le_of_sq_le_bound (norm_nonneg _) hA0 hB0 hn₀0 (Real.exp_pos _).le ?_).trans_eq
    (by ring)
  calc ‖x t - ![Xstar, Sstar]‖ ^ 2 ≤ A * lyap Sin Xstar Sstar c (x t) := h1
    _ ≤ A * (lyap Sin Xstar Sstar c (x 0) *
          Real.exp (-(a * (Xstar / (Sin - Sstar) / 2) / 2) * t) ^ 2) :=
        mul_le_mul_of_nonneg_left hdec hA0.le
    _ ≤ A * (B * n₀ ^ 2 * Real.exp (-(a * (Xstar / (Sin - Sstar) / 2) / 2) * t) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlyap0 (by positivity)) hA0.le

end Stability

section Attraction

variable {μ : ℝ → ℝ} {p₀ b Sin Dstar Xstar Sstar δ α : ℝ}

/-- **Attraction.** Every forward solution from the state space converges to the target. -/
private theorem Hyp.tendsto_target (H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α)
    (hdiff : DifferentiableAt ℝ μ Sstar) {x : ℝ → Fin 2 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α) (Ici 0))
    (hx0 : x 0 ∈ stateSpace Sin) : Tendsto x atTop (𝓝 ![Xstar, Sstar]) := by
  obtain ⟨ρ, c, a, Lμ, hρ, hc, ha, hLμ0, -, -, hloc, hV⟩ := H.exists_local hdiff
  have hSinS : 0 < Sin - Sstar := by linarith [H.hSstarSin]
  have hΩ : ∀ t, 0 ≤ t → x t ∈ stateSpace Sin := fun t ht =>
    H.mem_stateSpace (T := t) (hx.mono Icc_subset_Ici_self) hx0 t ⟨ht, le_rfl⟩
  have hS := H.tendsto_substrate hx hx0
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hS) ρ hρ)
  set T₁ := max T₀ 0 with hT₁def
  have hT₁ : 0 ≤ T₁ := le_max_right _ _
  have hρt : ∀ t, T₁ ≤ t → |x t 1 - Sstar| ≤ ρ := fun t ht => by
    have := hT₀ t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq] at this
    exact this.le
  have hμs := H.hμpos _ H.hSstar
  set μhi := μ Sstar + Lμ * ρ with hμhidef
  have hμhi : 0 < μhi := by positivity
  have hμle : ∀ s, |s - Sstar| ≤ ρ → μ s ≤ μhi := fun s hs => by
    have h1 := (abs_le.1 (hloc s hs).1).2
    have h2 := mul_le_mul_of_nonneg_left hs hLμ0
    linarith
  set wc := Dstar / (2 * μhi) with hwcdef
  have hwc : 0 < wc := div_pos H.hDstar (by positivity)
  have hw₁ : 0 < x T₁ 0 / (Sin - x T₁ 1) :=
    div_pos (hΩ T₁ hT₁).1 (by linarith [(hΩ T₁ hT₁).2.2])
  set wlo := min (x T₁ 0 / (Sin - x T₁ 1)) wc with hwlodef
  have hwlo : 0 < wlo := lt_min hw₁ hwc
  have hdw := fun t (ht : 0 ≤ t) => hasDerivWithinAt_ratio (b := b) (δ := δ) (α := α)
    H.hp₀.ne' H.hk (hx t ht) (hΩ t ht).2.2
  have hwcont : ContinuousOn (fun t => x t 0 / (Sin - x t 1)) (Ici 0) := fun t ht =>
    (hdw t ht).continuousWithinAt
  have hwge : ∀ t, T₁ ≤ t → wlo ≤ x t 0 / (Sin - x t 1) := fun t ht => by
    have h := le_of_deriv_nonpos_of_gt (a := T₁) (b := t)
      (f := fun t => -(x t 0 / (Sin - x t 1))) (M := -wlo)
      (hwcont.mono fun s (hs : s ∈ Icc T₁ t) => (hT₁.trans hs.1 : (0 : ℝ) ≤ s)).neg
      (fun s hs => ((hdw s (hT₁.trans hs.1)).mono (Ici_subset_Ici.2 (hT₁.trans hs.1))).neg)
      (show -(x T₁ 0 / (Sin - x T₁ 1)) ≤ -wlo from neg_le_neg (min_le_left _ _))
      (fun s hs hgt => by
        have hgt' : -wlo < -(x s 0 / (Sin - x s 1)) := hgt
        have hs0 : 0 ≤ s := hT₁.trans hs.1
        obtain ⟨hX, hSpos, hSin⟩ := hΩ s hs0
        have hw : 0 < x s 0 / (Sin - x s 1) := div_pos hX (by linarith)
        have hρs := hρt s hs.1
        have h1 := (hloc _ hρs).2
        have h2 := hμle _ hρs
        have hwlt : x s 0 / (Sin - x s 1) < wc :=
          lt_of_lt_of_le (neg_lt_neg_iff.1 hgt') (min_le_right _ _)
        have h3 : μ (x s 1) * (x s 0 / (Sin - x s 1)) ≤ μhi * wc :=
          mul_le_mul h2 hwlt.le hw.le hμhi.le
        have h4 : μhi * wc = Dstar / 2 := by
          rw [hwcdef]
          field_simp
        have h5 : 0 ≤ p₀ * μ (x s 1) - b - μ (x s 1) * (x s 0 / (Sin - x s 1)) := by linarith
        exact neg_nonpos.2 (mul_nonneg hw.le h5)) t ⟨ht, le_rfl⟩
    exact neg_le_neg_iff.1 h
  have hdec : ∀ t, T₁ ≤ t → lyap Sin Xstar Sstar c (x t) ≤
      lyap Sin Xstar Sstar c (x T₁) * Real.exp (-(a * wlo) * (t - T₁)) := fun t ht =>
    lyap_decay (b := b) (δ := δ) (α := α) H.hp₀.ne' H.hk hc.le ha hV
      (fun s hs => (hx s (hT₁.trans hs.1)).mono fun u hu => (hT₁.trans hu.1 : (0 : ℝ) ≤ u))
      (fun s hs => hΩ s (hT₁.trans hs.1)) (fun s hs => hρt s hs.1) (fun s hs => hwge s hs.1) t
      ⟨ht, le_rfl⟩
  have hexp : Tendsto (fun t => lyap Sin Xstar Sstar c (x T₁) *
      Real.exp (-(a * wlo) * (t - T₁))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => -(a * wlo) * (t - T₁)) atTop atBot :=
      (tendsto_atTop_atTop.2 fun B => ⟨B + T₁, fun t ht => by linarith⟩).const_mul_atTop_of_neg
        (neg_neg_of_pos (mul_pos ha hwlo))
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (lyap Sin Xstar Sstar c (x T₁))
  have hwt : Tendsto (fun t => x t 0 / (Sin - x t 1)) atTop (𝓝 (Xstar / (Sin - Sstar))) := by
    have hsq : Tendsto (fun t => Real.sqrt (lyap Sin Xstar Sstar c (x T₁) *
        Real.exp (-(a * wlo) * (t - T₁)) / c)) atTop (𝓝 0) := by
      have h2 := hexp.div_const c
      rw [zero_div] at h2
      have h := (Real.continuous_sqrt.tendsto 0).comp h2
      rw [Real.sqrt_zero] at h
      exact h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      (eventually_atTop.2 ⟨T₁, fun t ht => ?_⟩) hsq
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hc]
    have h1 := hdec t ht
    have h2 : c * (x t 0 / (Sin - x t 1) - Xstar / (Sin - Sstar)) ^ 2 ≤
        lyap Sin Xstar Sstar c (x t) :=
      le_add_of_nonneg_left (sq_nonneg (x t 1 - Sstar))
    calc (x t 0 / (Sin - x t 1) - Xstar / (Sin - Sstar)) ^ 2 * c
        = c * (x t 0 / (Sin - x t 1) - Xstar / (Sin - Sstar)) ^ 2 := mul_comm _ _
      _ ≤ _ := h2.trans h1
  have hX : Tendsto (fun t => x t 0) atTop (𝓝 Xstar) := by
    have h := hwt.mul (tendsto_const_nhds (x := Sin).sub hS)
    rw [div_mul_cancel₀ _ hSinS.ne'] at h
    refine h.congr' (eventually_atTop.2 ⟨0, fun t ht => ?_⟩)
    exact div_mul_cancel₀ _ (by linarith [(hΩ t ht).2.2])
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · simpa using hX
  · simpa using hS

end Attraction

/-- **Global feedback stabilization of the chemostat with mortality.** For `p₀ > 0`, a
mortality rate `b ≥ 0` and bounded `C¹` growth on `[0, ∞)`, zero at zero and positive on
`(0, ∞)`, fix a target dilution `Dstar > 0` and an equilibrium `(Xstar, Sstar)` at that
dilution, with `Xstar > 0` and `0 < Sstar < Sin`. Assume `p₀ μ(S) > b` throughout
`[Sstar, Sin]`. For every `δ > 0` and `0 ≤ α < 1`, `feedback` is positive and locally Lipschitz
on `stateSpace Sin`, and globally asymptotically stabilizes the target for the balances
`X' = (p₀ μ(S) - b - D) X`, `S' = D (Sin - S) - μ(S) X`.

Global asymptotic stability includes the equilibrium identities, existence and uniqueness
of forward solutions from every admissible initial state, invariance on every finite forward
interval, Lyapunov stability, and attraction of every forward solution. If `α > 0`, the
equilibrium is locally exponentially stable, with uniform constants in the maximum norm
on `Fin 2 → ℝ`. For `b = 0` the controller is `p₀ μ(S) X / Xstar`, and for `p₀ = 1`
it is `μ(S) X / Xstar`. No monotonicity of `μ` is assumed.
The proof does not use that `μ` is bounded or zero at zero, or that `α < 1`; the statement
keeps these hypotheses.

Sources: I. Karafyllis, E. Loko, M. Krstić and A. Chaillet,
"Global stabilisation of chemostats with nonzero mortality and substrate dynamics",
International Journal of Control 99 (2026), 3122–3142,
https://doi.org/10.1080/00207179.2026.2713102;
"Global Stabilization of Chemostats with Nonzero Mortality and Substrate Dynamics",
arXiv:2502.09310 (2025), Section 2, assumption (A) and Theorem 1, and Section 5.1,
https://doi.org/10.48550/arXiv.2502.09310. -/
theorem global_feedback_stabilization (μ : ℝ → ℝ)
    (p₀ b Sin Dstar Xstar Sstar : ℝ)
    (hp₀ : 0 < p₀) (hb : 0 ≤ b)
    (_hμbounded : Bornology.IsBounded (μ '' Ici 0))
    (hμsmooth : ContDiffOn ℝ 1 μ (Ici 0))
    (_hμzero : μ 0 = 0) (hμpos : ∀ S : ℝ, 0 < S → 0 < μ S)
    (hDstar : 0 < Dstar) (hXstar : 0 < Xstar)
    (hSstar : 0 < Sstar) (hSstarSin : Sstar < Sin)
    (hbalance : p₀ * μ Sstar = b + Dstar)
    (hbiomass : Xstar = Dstar * (Sin - Sstar) / μ Sstar)
    (hA : ∀ S ∈ Icc Sstar Sin, b < p₀ * μ S)
    (δ α : ℝ) (hδ : 0 < δ) (hαnonneg : 0 ≤ α) (_hαlt : α < 1) :
    let D := feedback μ b Dstar Xstar Sstar δ α
    let F := closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α
    let e : Fin 2 → ℝ := ![Xstar, Sstar]
    let Ω := stateSpace Sin
    (∀ x : Fin 2 → ℝ,
      F x 0 = (p₀ * μ (x 1) - b - D x) * x 0 ∧
      F x 1 = D x * (Sin - x 1) - μ (x 1) * x 0) ∧
    (∀ x ∈ Ω, 0 < D x) ∧ LocallyLipschitzOn Ω D ∧
    (e ∈ Ω ∧ D e = Dstar ∧ F e = 0) ∧
    (∀ x₀ ∈ Ω, ∃ x : ℝ → Fin 2 → ℝ,
      x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ ↦ F) (Ici 0) ∧
      (∀ t ∈ Ici 0, x t ∈ Ω) ∧
      ∀ y : ℝ → Fin 2 → ℝ, y 0 = x₀ →
        IsIntegralCurveOn y (fun _ ↦ F) (Ici 0) → ∀ t ∈ Ici 0, y t = x t) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 2 → ℝ,
      IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ∀ t ∈ Icc 0 T, x t ∈ Ω) ∧
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 2 → ℝ,
        IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ‖x 0 - e‖ < η → ∀ t ∈ Icc 0 T, ‖x t - e‖ < ε) ∧
    (∀ x : ℝ → Fin 2 → ℝ,
      IsIntegralCurveOn x (fun _ ↦ F) (Ici 0) → x 0 ∈ Ω → Tendsto x atTop (𝓝 e)) ∧
    (0 < α → ∃ C rate r : ℝ, 0 < C ∧ 0 < rate ∧ 0 < r ∧
      ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 2 → ℝ,
        IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ‖x 0 - e‖ < r → ∀ t ∈ Icc 0 T,
          ‖x t - e‖ ≤ C * Real.exp (-rate * t) * ‖x 0 - e‖) ∧
    (b = 0 → ∀ x ∈ Ω, D x = p₀ * μ (x 1) * x 0 / Xstar) ∧
    (b = 0 → p₀ = 1 → ∀ x ∈ Ω, D x = μ (x 1) * x 0 / Xstar) := by
  intro D F e Ω
  have hμs : 0 < μ Sstar := hμpos _ hSstar
  have hSinS : 0 < Sin - Sstar := sub_pos.2 hSstarSin
  have hk : Dstar / (μ Sstar * Xstar) * (Sin - Sstar) = 1 := by
    rw [hbiomass]
    field_simp
  have hdiff : DifferentiableAt ℝ μ Sstar :=
    (hμsmooth.contDiffAt (Ici_mem_nhds hSstar)).differentiableAt one_ne_zero
  have H : Hyp μ p₀ b Sin Dstar Xstar Sstar δ α :=
    ⟨hp₀, hb, hμsmooth.continuousOn.mono Ioi_subset_Ici_self, hμpos, hDstar, hXstar, hSstar,
      hSstarSin, hk, hbalance, hA, hδ, hαnonneg⟩
  have hL : LocallyLipschitzOn Ω F :=
    locallyLipschitzOn_closedLoopField hμsmooth hp₀.ne' hαnonneg hSstar
  have hDe : D e = Dstar := by
    change feedback μ b Dstar Xstar Sstar δ α ![Xstar, Sstar] = Dstar
    rw [feedback_eq]
    change Dstar / (μ Sstar * Xstar) * μ Sstar * Xstar + extra μ b Sstar δ α Sstar = Dstar
    rw [extra_self hαnonneg, add_zero]
    field_simp
  obtain ⟨C, rate, r, hC, hrate, hr, hexp⟩ := H.local_exponential hdiff
  refine ⟨fun x => ⟨closedLoopField_zero μ p₀ b Sin Dstar Xstar Sstar δ α x,
      closedLoopField_one μ hp₀.ne' b Sin Dstar Xstar Sstar δ α x⟩, fun x hx => ?_,
    locallyLipschitzOn_feedback hμsmooth hαnonneg hSstar Sin,
    ⟨⟨hXstar, hSstar, hSstarSin⟩, hDe, ?_⟩,
    fun x₀ hx₀ => ?_, fun T _ x hx hx0 => H.mem_stateSpace hx hx0, fun ε hε => ?_,
    fun x hx hx0 => H.tendsto_target hdiff hx hx0, fun _ => ⟨C, rate, r, hC, hrate, hr, hexp⟩,
    fun hb0 x _ => ?_, fun hb0 hp1 x _ => ?_⟩
  · change 0 < feedback μ b Dstar Xstar Sstar δ α x
    rw [feedback_eq]
    have := H.k_pos
    have := hμpos _ hx.2.1
    have := hx.1
    exact add_pos_of_pos_of_nonneg (by positivity) (extra_nonneg hb hδ.le hμs _)
  · funext i
    fin_cases i
    · change closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α e 0 = 0
      rw [closedLoopField_zero]
      change (p₀ * μ Sstar - b - D e) * Xstar = 0
      rw [hDe, hbalance]
      ring
    · change closedLoopField μ p₀ b Sin Dstar Xstar Sstar δ α e 1 = 0
      rw [closedLoopField_one μ hp₀.ne']
      change D e * (Sin - Sstar) - μ Sstar * Xstar = 0
      rw [hDe, hbiomass]
      field_simp
      ring
  · obtain ⟨x, hx0, hx, hxΩ⟩ := H.exists_solution hL hx₀
    exact ⟨x, hx0, hx, hxΩ, fun y hy0 hy t ht =>
      H.eq_of_solution hL hx hy (hx0 ▸ hx₀) (hy0.trans hx0.symm) t ht⟩
  · refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), fun T hT x hx hx0 hη t ht => ?_⟩
    have h := hexp T hT x hx hx0 (lt_of_lt_of_le hη (min_le_left _ _)) t ht
    have h1 : Real.exp (-rate * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hrate.le) ht.1)
    have h2 : ‖x 0 - e‖ < ε / C := lt_of_lt_of_le hη (min_le_right _ _)
    calc ‖x t - e‖ ≤ C * Real.exp (-rate * t) * ‖x 0 - e‖ := h
      _ ≤ C * ‖x 0 - e‖ := by
          have := mul_le_mul_of_nonneg_left h1 hC.le
          nlinarith [norm_nonneg (x 0 - e)]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left h2 hC
      _ = ε := by field_simp
  · change feedback μ b Dstar Xstar Sstar δ α x = p₀ * μ (x 1) * x 0 / Xstar
    subst hb0
    rw [feedback_eq]
    have hext : extra μ 0 Sstar δ α (x 1) = 0 := by simp [extra]
    have hD : Dstar = p₀ * μ Sstar := by linarith
    rw [hext, add_zero, hD]
    field_simp
  · change feedback μ b Dstar Xstar Sstar δ α x = μ (x 1) * x 0 / Xstar
    subst hb0 hp1
    rw [feedback_eq]
    have hext : extra μ 0 Sstar δ α (x 1) = 0 := by simp [extra]
    have hD : Dstar = μ Sstar := by linarith
    rw [hext, add_zero, hD]
    field_simp

end WantedExt.Biology.ChemostatFeedbackStabilizationWanted
