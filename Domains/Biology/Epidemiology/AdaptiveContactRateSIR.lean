/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.Analysis.ODE.LaSalle
import MathlibExt.Analysis.ODE.CompactSublevel
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.TubeBootstrap
import Domains.Biology.Epidemiology.BehavioralFeedbackSIR.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Algebra.Order.Monovary
import Mathlib.Order.Monotone.Monovary
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Adaptive regulation of the contact rate in a prolonged SIR epidemic

M. A. Al-Radhawi, M. Sadeghi and E. D. Sontag couple the SIR model to a contact rate `β` that
relaxes towards a desired level falling with prevalence,

  `S' = -c β S I`,   `I' = c β S I - γ I`,   `β' = -α (g(β) - h(u I))`,

with adaptation speed `α > 0`, a perception parameter `u > 0`, an increasing response `g` and a
decreasing response `h`. When the susceptibles far outnumber the infectives they are frozen on
the fast time scale, `cs = c S`, and the infectives and the contact rate follow the reduced model

  `I' = (cs β - γ) I`,   `β' = -α (g(β) - h(u I))`   (`IsSolution`).

In the rescaled variables `S̃ = ε S`, `c̃ = c / ε` and the slow time `τ = ε t`, the full model is
`S̃' = -c̃ β S̃ I`, `ε I' = (c̃ S̃ β - γ) I`, `ε β' = -α (g(β) - h(u I))` (`IsFullSolution`).

## Hypotheses and conventions

* `g : ℝ → ℝ` is `C¹` and strictly increasing on all of `ℝ`: the contact rate of a solution can
  become negative, as `β' = α (h(u I) - g(0)) < 0` at `(I, 0)` whenever `h(u I) < g(0)`.
* `h : ℝ → ℝ` is `C¹` and strictly decreasing on `[0, ∞)` (`ContDiffOn ℝ 1 h (Ici 0)`,
  `StrictAntiOn h (Ici 0)`); its values on `(-∞, 0)` play no role. The nonnegativity of `g`
  and the positivity of `h` assumed in the source are not used.
* (A4) is `g(γ / cs) ∈ interior (h '' Ici 0)`, the interior of the range of `h` on `[0, ∞)`, and
  `h⁻¹` is `Function.invFunOn h (Ici 0)`, the inverse of `h` on `[0, ∞)`.
* Solutions of the reduced model have two-sided derivatives at every `t ≥ 0`, also at `t = 0`.
  States `(I, β)` are compared with the maximum distance of `ℝ × ℝ`.
* `vectorField` is the reduced field on `Fin 2 → ℝ` (`x 0 = I`, `x 1 = β`) and `jacobian` its
  Jacobian matrix, in which the derivative of `h` is taken within `[0, ∞)`
  (`derivWithin h (Ici 0)`), so that it is also defined at the disease-free states `I = 0`.
  The maximum distance of `ℝ × ℝ` is the sup distance of `Fin 2 → ℝ`.

## Main definitions

* `IsSolution`: the reduced model on `[0, ∞)`.
* `IsFullSolution`: the full model in slow time on a window `[0, T]`.
* `endemicInfected`: the endemic infective level `I_e = h⁻¹(g(γ / cs)) / u`.

## Main results

* `contactRate_regulation`: (1) for the reduced model, when a steady state with `I > 0` exists,
  every disease-free steady state `(0, βd)` has the eigenvalue `cs βd - γ > 0` and every solution
  with `I(0) > 0` leaves a neighbourhood of it at an exponential rate; (2) under (A4),
  `(I_e, γ / cs)` is the only steady state with `I > 0`, solutions with `I(0) > 0` exist, are
  unique and keep `I > 0`, and `(I_e, γ / cs)` is Lyapunov stable, attracts every solution with
  `I(0) > 0`, and is locally exponentially stable when `g'(γ / cs) > 0` and `h'(u I_e) < 0`;
  (3) for the full model on a slow-time window `[0, T]` along whose reduced slow flow `S̄` (A4),
  `g'(γ / cs) > 0` and `h'(u I_e) < 0` hold at `cs = c S̄`, solutions exist for small `ε`, and
  `|S̃ - S̄| ≤ C ε` and `(I, β)` is within `C (e^{-κ τ / ε} + ε)` of the quasi-steady state at
  `cs = c S̄(τ)`, a weaker form of the source's Tikhonov statement (Proposition 2); (4) the
  contact rate tends to `γ / cs` for every `u > 0`, and the contact rate after a step of `u` from
  a steady state depends only on the ratio of the new to the old value of `u`; (5)
  `u = h⁻¹(g(γ / cs)) / I*` puts the endemic level at `I* > 0`.
* `tikhonov_approximation`: item (3) on its own.

## Proofs

In the coordinates `(p, β) = (log I, β)` the reduced field is `C¹` on `ℝ²`. With `J = u I_e` and
`p_e = log I_e`, the function

  `W(p, β) = ∫_{p_e}^p (h(J) - h(u e^q)) dq + cs / (2 α) (β - γ / cs)²`

is nonnegative, vanishes only at `(p_e, γ / cs)`, grows at least linearly in `|p - p_e|`, and has
orbital derivative `-cs (β - γ / cs) (g(β) - g(γ / cs)) ≤ 0`. Its compact sublevel sets give
global solutions (`MathlibExt.Analysis.ODE.exists_forward_solution_of_compact_sublevel_nonpos`),
LaSalle's principle (`MathlibExt.Analysis.ODE.tendsto_of_lasalle`) gives the attraction, and the
minimum of `W` on small spheres gives Lyapunov stability. Local exponential stability is Lyapunov's
indirect method (`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`)
with the planar Routh–Hurwitz criterion
(`MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos`): the trace is
`-α g'(γ / cs)` and the determinant `-cs I_e α u h'(u I_e)`. Near a disease-free state with
`cs βd > γ`, `(log I)' = cs β - γ` stays above any `κ < cs βd - γ`. Fold-change detection follows
from the invariance of the model under `(I, u) ↦ (λ I, u / λ)` and uniqueness of solutions.

For the full model, the values of `cs` near the reduced slow flow lie in a compact interval on
which the quasi-steady level `J(cs) = h⁻¹(g(γ / cs))` is differentiable, by the inverse function
theorem, with a bounded logarithmic derivative, and the derivative conditions hold uniformly.
With `a = log I - log (J / u)` and `b = β - γ / cs` at `cs = c S̃`, the function
`V = W + η a b`, with `W` taken at `cs = c S̃` and a small `η > 0`, is comparable to `a² + b²`
near the quasi-steady states, and along the full model
`V' ≤ -(κ₀ / ε) (a² + b²) + M (|a| + |b|)`, so that `V` decays at the rate `1 / ε` to `O(ε²)`.
A comparison argument bounds the slow error `c |S̃ - S̄|` by `O(ε)`, and a bootstrap on both
keeps the solution near the quasi-steady states after an initial layer. In the initial layer the
full model in fast time is an `O(ε)` perturbation of the reduced model frozen at `cs = c S̄(0)`,
whose solution approaches the quasi-steady state
(`MathlibExt.Analysis.ODE.TubeBootstrap.tube_bootstrap`). These bounds and the maximal solutions
of `MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact` give the
existence of solutions on `[0, T]`.

## References

* M. A. Al-Radhawi, M. Sadeghi and E. D. Sontag, *Long-term regulation of prolonged epidemic
  outbreaks in large populations via adaptive control: a singular perturbation approach*, IEEE
  Control Systems Letters 6 (2022), 578–583, <https://doi.org/10.1109/lcsys.2021.3083983>;
  arXiv:2103.08488v2, Sections II–IV.
* H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), Section 11.1,
  Theorem 11.1.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.AdaptiveContactRateSIR

/-- **Solution of the reduced adaptive-contact-rate SIR model.** For a contact-rate response `g`,
a perceived-severity response `h`, a frozen infection coefficient `cs` (the product `c S` of the
full model), a removal rate `γ`, an adaptation speed `α` and a perception parameter `u`, the
infectives and the contact rate `(I, β)` satisfy `I' = (cs β - γ) I` and
`β' = -α (g(β) - h(u I))` at every time `t ≥ 0`, with two-sided derivatives (also at `t = 0`).

Source: Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2, Section III.A, (6). -/
structure IsSolution (g h : ℝ → ℝ) (cs γ α u : ℝ) (I β : ℝ → ℝ) : Prop where
  /-- `I' = (cs β - γ) I` at every `t ≥ 0`. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t → HasDerivAt I ((cs * β t - γ) * I t) t
  /-- `β' = -α (g(β) - h(u I))` at every `t ≥ 0`. -/
  hasDerivAt_contactRate : ∀ t, 0 ≤ t → HasDerivAt β (-α * (g (β t) - h (u * I t))) t

/-- **Solution of the full adaptive-contact-rate SIR model in slow time.** For responses `g` and
`h`, an infection coefficient `c`, a removal rate `γ`, an adaptation speed `α`, a perception
parameter `u`, a time-scale ratio `ε` and a horizon `T`, the functions `(S, I, β)` satisfy
`S' = -c β S I`, `I' = (c S β - γ) I / ε` and `β' = -α (g(β) - h(u I)) / ε` at every
`τ ∈ [0, T]`, with derivatives within `[0, T]` (one-sided at the ends); the quotients by `ε`
follow `x / 0 = 0`. Here `S`, `c` and `τ` are rescaled: for the number of susceptibles `S₀`, the
infection coefficient `c₀` and the time `t` of the original model, `S = ε S₀`, `c = c₀ / ε` and
`τ = ε t`.

Source: Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2, Section II.B, (1)–(5), and
Section III.C, (8), whose first equation is printed without its minus sign. -/
structure IsFullSolution (g h : ℝ → ℝ) (c γ α u ε T : ℝ) (S I β : ℝ → ℝ) : Prop where
  /-- `S' = -c β S I` at every `τ ∈ [0, T]`, within `[0, T]`. -/
  hasDerivWithinAt_susceptible :
    ∀ τ ∈ Icc 0 T, HasDerivWithinAt S (-(c * β τ * S τ * I τ)) (Icc 0 T) τ
  /-- `I' = (c S β - γ) I / ε` at every `τ ∈ [0, T]`, within `[0, T]`. -/
  hasDerivWithinAt_infected :
    ∀ τ ∈ Icc 0 T, HasDerivWithinAt I ((c * S τ * β τ - γ) * I τ / ε) (Icc 0 T) τ
  /-- `β' = -α (g(β) - h(u I)) / ε` at every `τ ∈ [0, T]`, within `[0, T]`. -/
  hasDerivWithinAt_contactRate :
    ∀ τ ∈ Icc 0 T, HasDerivWithinAt β (-α * (g (β τ) - h (u * I τ)) / ε) (Icc 0 T) τ

/-- **Endemic infective level of the reduced adaptive-contact-rate SIR model.**
`I_e = h⁻¹(g(γ / cs)) / u`, where `h⁻¹ = Function.invFunOn h (Ici 0)`: at `y` it is some
`x ≥ 0` with `h x = y` when one exists, and an unspecified real number otherwise. Divisions
follow `x / 0 = 0`.

Source: Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2, Section III.B, Theorem 1. -/
noncomputable def endemicInfected (g h : ℝ → ℝ) (cs γ u : ℝ) : ℝ :=
  Function.invFunOn h (Ici 0) (g (γ / cs)) / u

-- The reduced field on `Fin 2 → ℝ`, with `x 0 = I` and `x 1 = β`.
noncomputable def vectorField (g h : ℝ → ℝ) (cs γ α u : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(cs * x 1 - γ) * x 0, -α * (g (x 1) - h (u * x 0))]

-- The matrix `[[cs β - γ, cs I], [α u h'(u I), -α g'(β)]]` at the state `(I, β)`, with `h'` the
-- derivative of `h` within `[0, ∞)`. For `u ≥ 0`, it is the Jacobian matrix of `vectorField`
-- within the half-space `I ≥ 0` where `g` and `h` are differentiable.
noncomputable def jacobian (g h : ℝ → ℝ) (cs γ α u I β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cs * β - γ, cs * I; α * u * derivWithin h (Ici 0) (u * I), -(α * deriv g β)]

variable {g h : ℝ → ℝ} {cs γ α u : ℝ}

/-! ### The endemic level -/

/-- For `h` strictly decreasing on `[0, ∞)` and `y` in the interior of `h '' [0, ∞)`, the value
`Function.invFunOn h (Ici 0) y` is a positive solution of `h x = y`. -/
private lemma invFunOn_spec (hanti : StrictAntiOn h (Ici 0)) {y : ℝ}
    (hy : y ∈ interior (h '' Ici 0)) :
    0 < Function.invFunOn h (Ici 0) y ∧ h (Function.invFunOn h (Ici 0) y) = y := by
  have hex : ∃ a ∈ Ici (0 : ℝ), h a = y := interior_subset hy
  have hJ : h (Function.invFunOn h (Ici 0) y) = y := Function.invFunOn_eq hex
  refine ⟨lt_of_le_of_ne (Function.invFunOn_mem hex) fun h0 => ?_, hJ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hy
  have hmem : y + ε / 2 ∈ h '' Ici 0 := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : (0 : ℝ) < y + ε / 2 - y)]
    linarith
  obtain ⟨x, hx, hxe⟩ := hmem
  have hle : h x ≤ h 0 := hanti.antitoneOn (mem_Ici.2 le_rfl) hx (mem_Ici.1 hx)
  rw [h0, hJ] at hle
  linarith

/-! ### The fields -/

/-- The reduced field in the coordinates `(log I, β)`. -/
private noncomputable def logField (g h : ℝ → ℝ) (cs γ α u : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (cs * x.2 - γ, -α * (g x.2 - h (u * exp x.1)))

private lemma contDiff_logField (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hu : 0 < u) : ContDiff ℝ 1 (logField g h cs γ α u) := by
  unfold logField
  have h1 : ContDiff ℝ 1 fun x : ℝ × ℝ => g x.2 := hg.comp contDiff_snd
  have h2 : ContDiff ℝ 1 fun x : ℝ × ℝ => h (u * exp x.1) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hh.contDiffAt (Ici_mem_nhds (by positivity : 0 < u * exp x.1))).comp x
      (contDiff_const.mul (contDiff_exp.comp contDiff_fst)).contDiffAt
  exact ((contDiff_const.mul contDiff_snd).sub contDiff_const).prodMk
    (contDiff_const.mul (h1.sub h2))

/-! ### The Lyapunov function -/

/-- `F(x) = ∫₀ˣ h(u e^q) dq`. -/
private noncomputable def primH (h : ℝ → ℝ) (u x : ℝ) : ℝ := ∫ q in (0 : ℝ)..x, h (u * exp q)

private lemma hasDerivAt_primH (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu0 : 0 ≤ u) (x : ℝ) :
    HasDerivAt (primH h u) (h (u * exp x)) x := by
  have hc : Continuous fun q : ℝ => h (u * exp q) :=
    hh.continuousOn.comp_continuous (by fun_prop) fun q => mem_Ici.2 (by positivity)
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- `Φ(p) = k (p - L) - F(p) + F(L)`, for a level `k` and a base point `L`. -/
private noncomputable def lyapPhi (h : ℝ → ℝ) (u k L p : ℝ) : ℝ :=
  k * (p - L) - primH h u p + primH h u L

/-- `W(p, β) = Φ(p) + cs / (2 α) (β - γ / cs)²` in the coordinates `(log I, β)`, with `Φ` at
level `h(J)` and base point `log (J / u)`. -/
private noncomputable def lyap (h : ℝ → ℝ) (cs γ α u J : ℝ) (x : ℝ × ℝ) : ℝ :=
  lyapPhi h u (h J) (log (J / u)) x.1 + cs / (2 * α) * (x.2 - γ / cs) ^ 2

private lemma hasDerivAt_lyapPhi (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu0 : 0 ≤ u) (k L p : ℝ) :
    HasDerivAt (lyapPhi h u k L) (k - h (u * exp p)) p :=
  (((((hasDerivAt_id' p).sub_const L).const_mul k).sub (hasDerivAt_primH hh hu0 p)).add_const
    (primH h u L)).congr_deriv (by ring)

private lemma deriv_lyapPhi (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu0 : 0 ≤ u) (k L : ℝ) :
    deriv (lyapPhi h u k L) = fun p => k - h (u * exp p) :=
  funext fun p => (hasDerivAt_lyapPhi hh hu0 k L p).deriv

private lemma differentiable_lyapPhi (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu0 : 0 ≤ u) (k L : ℝ) :
    Differentiable ℝ (lyapPhi h u k L) :=
  fun p => (hasDerivAt_lyapPhi hh hu0 k L p).differentiableAt

private lemma lyapPhi_self (u k L : ℝ) : lyapPhi h u k L L = 0 := by
  simp [lyapPhi]

/-- For `h` strictly decreasing on `[0, ∞)` and `u > 0`, `q ↦ h(J) - h(u e^q)` is monotone. -/
private lemma phiIntegrand_monotone (hanti : StrictAntiOn h (Ici 0)) (hu : 0 < u) (J : ℝ) :
    Monotone fun q : ℝ => h J - h (u * exp q) := by
  intro a b hab
  have ha : 0 ≤ u * exp a := by positivity
  have hb : 0 ≤ u * exp b := by positivity
  have : h (u * exp b) ≤ h (u * exp a) :=
    hanti.antitoneOn ha hb (mul_le_mul_of_nonneg_left (exp_le_exp.2 hab) hu.le)
  simp only
  linarith

private lemma phiIntegrand_pos (hanti : StrictAntiOn h (Ici 0)) (hu : 0 < u) {J : ℝ}
    (hJ : 0 < J) {q : ℝ} (hq : log (J / u) < q) : 0 < h J - h (u * exp q) := by
  have hlt : J < u * exp q := by
    have := exp_lt_exp.2 hq
    rw [exp_log (div_pos hJ hu)] at this
    rwa [div_lt_iff₀ hu, mul_comm] at this
  have := hanti (mem_Ici.2 hJ.le) (mem_Ici.2 (by positivity)) hlt
  linarith

private lemma phiIntegrand_neg (hanti : StrictAntiOn h (Ici 0)) (hu : 0 < u) {J : ℝ}
    (hJ : 0 < J) {q : ℝ} (hq : q < log (J / u)) : h J - h (u * exp q) < 0 := by
  have hlt : u * exp q < J := by
    have := exp_lt_exp.2 hq
    rw [exp_log (div_pos hJ hu)] at this
    rwa [lt_div_iff₀ hu, mul_comm] at this
  have := hanti (mem_Ici.2 (by positivity)) (mem_Ici.2 hJ.le) hlt
  linarith

private lemma lyapPhi_strictMonoOn (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) :
    StrictMonoOn (lyapPhi h u (h J) (log (J / u))) (Ici (log (J / u))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (differentiable_lyapPhi hh hu.le (h J) (log (J / u))).continuous.continuousOn fun q hq => ?_
  rw [interior_Ici] at hq
  rw [deriv_lyapPhi hh hu.le]
  exact phiIntegrand_pos hanti hu hJ hq

private lemma lyapPhi_strictAntiOn (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) :
    StrictAntiOn (lyapPhi h u (h J) (log (J / u))) (Iic (log (J / u))) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _)
    (differentiable_lyapPhi hh hu.le (h J) (log (J / u))).continuous.continuousOn fun q hq => ?_
  rw [interior_Iic] at hq
  rw [deriv_lyapPhi hh hu.le]
  exact phiIntegrand_neg hanti hu hJ hq

private lemma lyapPhi_pos (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) {p : ℝ} (hp : p ≠ log (J / u)) :
    0 < lyapPhi h u (h J) (log (J / u)) p := by
  rcases lt_or_gt_of_ne hp with hp | hp
  · have := lyapPhi_strictAntiOn hh hanti hu hJ (mem_Iic.2 hp.le) (mem_Iic.2 le_rfl) hp
    rwa [lyapPhi_self] at this
  · have := lyapPhi_strictMonoOn hh hanti hu hJ (mem_Ici.2 le_rfl) (mem_Ici.2 hp.le) hp
    rwa [lyapPhi_self] at this

private lemma lyapPhi_nonneg (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) (p : ℝ) : 0 ≤ lyapPhi h u (h J) (log (J / u)) p := by
  by_cases hp : p = log (J / u)
  · rw [hp, lyapPhi_self]
  · exact (lyapPhi_pos hh hanti hu hJ hp).le

/-- For `h` `C¹` and strictly decreasing on `[0, ∞)`, `u > 0` and `J > 0`, `Φ` (at level `h(J)`
and base point `log (J / u)`) grows at least linearly away from `log (J / u)`. -/
private lemma lyapPhi_coercive (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) :
    ∃ m > 0, ∀ p, m * (|p - log (J / u)| - 1) ≤ lyapPhi h u (h J) (log (J / u)) p := by
  set pe := log (J / u)
  set φ := fun q : ℝ => h J - h (u * exp q) with hφ
  have hφp : 0 < φ (pe + 1) := phiIntegrand_pos hanti hu hJ (by linarith)
  have hφn : φ (pe - 1) < 0 := phiIntegrand_neg hanti hu hJ (by linarith)
  have hmono := phiIntegrand_monotone hanti hu J
  have hdiff := differentiable_lyapPhi hh hu.le (h J) (log (J / u))
  refine ⟨min (φ (pe + 1)) (-φ (pe - 1)), lt_min hφp (by linarith), fun p => ?_⟩
  set m := min (φ (pe + 1)) (-φ (pe - 1))
  have hm1 : m ≤ φ (pe + 1) := min_le_left _ _
  have hm2 : m ≤ -φ (pe - 1) := min_le_right _ _
  have hm0 : 0 < m := lt_min hφp (by linarith)
  rcases le_total (pe + 1) p with hp | hp
  · -- right branch
    have key := (convex_Ici (pe + 1)).mul_sub_le_image_sub_of_le_deriv
      (f := lyapPhi h u (h J) (log (J / u))) hdiff.continuous.continuousOn hdiff.differentiableOn
        (C := φ (pe + 1)) ?_ (pe + 1) (mem_Ici.2 le_rfl) p (mem_Ici.2 hp) hp
    · have h0 : 0 ≤ lyapPhi h u (h J) (log (J / u)) (pe + 1) := lyapPhi_nonneg hh hanti hu hJ _
      have habs : |p - pe| = p - pe := abs_of_nonneg (by linarith)
      rw [habs]
      nlinarith
    · intro q hq
      rw [interior_Ici] at hq
      rw [deriv_lyapPhi hh hu.le]
      exact hmono (le_of_lt hq)
  · rcases le_total p (pe - 1) with hp' | hp'
    · -- left branch
      have key := (convex_Iic (pe - 1)).image_sub_le_mul_sub_of_deriv_le
        (f := lyapPhi h u (h J) (log (J / u))) hdiff.continuous.continuousOn hdiff.differentiableOn
          (C := φ (pe - 1)) ?_ p (mem_Iic.2 hp') (pe - 1) (mem_Iic.2 le_rfl) hp'
      · have h0 : 0 ≤ lyapPhi h u (h J) (log (J / u)) (pe - 1) := lyapPhi_nonneg hh hanti hu hJ _
        have habs : |p - pe| = pe - p := by rw [abs_of_nonpos (by linarith)]; ring
        rw [habs]
        nlinarith
      · intro q hq
        rw [interior_Iic] at hq
        rw [deriv_lyapPhi hh hu.le]
        exact hmono (le_of_lt hq)
    · -- middle: the left side is nonpositive
      have habs : |p - pe| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have h0 := lyapPhi_nonneg hh hanti hu hJ p
      nlinarith

/-- The linear map `(v₁, v₂) ↦ (h(J) - h(u e^p)) v₁ + cs / (2 α) · 2 (β - γ / cs) v₂` at
`x = (p, β)`. -/
private noncomputable def lyapDeriv (h : ℝ → ℝ) (cs γ α u J : ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (h J - h (u * exp x.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (cs / (2 * α) * (2 * (x.2 - γ / cs))) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma hasFDerivAt_lyap (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu0 : 0 ≤ u) {J : ℝ}
    (x : ℝ × ℝ) :
    HasFDerivAt (lyap h cs γ α u J) (lyapDeriv h cs γ α u J x) x := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => lyapPhi h u (h J) (log (J / u)) y.1)
      ((h J - h (u * exp x.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (hasDerivAt_lyapPhi hh hu0 (h J) (log (J / u)) x.1).comp_hasFDerivAt x hasFDerivAt_fst
  have hd : HasDerivAt (fun z : ℝ => cs / (2 * α) * (z - γ / cs) ^ 2)
      (cs / (2 * α) * (2 * (x.2 - γ / cs))) x.2 := by
    have := (((hasDerivAt_id x.2).sub_const (γ / cs)).pow 2).const_mul (cs / (2 * α))
    convert this using 1 <;> simp
  exact h1.add (hd.comp_hasFDerivAt x hasFDerivAt_snd)

private lemma differentiable_lyap (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu0 : 0 ≤ u) {J : ℝ} :
    Differentiable ℝ (lyap h cs γ α u J) :=
  fun x => (hasFDerivAt_lyap hh hu0 x).differentiableAt

/-- For `cs ≠ 0`, `α ≠ 0` and `h(J) = g(γ / cs)`, the orbital derivative of `W` along
`logField` is `-cs (β - γ / cs) (g(β) - g(γ / cs))`. -/
private lemma lyapDeriv_logField (hcs : cs ≠ 0) (hα : α ≠ 0) {J : ℝ} (hJe : h J = g (γ / cs))
    (x : ℝ × ℝ) :
    lyapDeriv h cs γ α u J x (logField g h cs γ α u x) =
      -cs * ((x.2 - γ / cs) * (g x.2 - g (γ / cs))) := by
  simp only [lyapDeriv, logField]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [← hJe]
  field_simp
  ring

private lemma lyapDeriv_logField_nonpos (hmono : StrictMono g) (hcs : 0 < cs) (hα : 0 < α)
    {J : ℝ} (hJe : h J = g (γ / cs)) (x : ℝ × ℝ) :
    lyapDeriv h cs γ α u J x (logField g h cs γ α u x) ≤ 0 := by
  rw [lyapDeriv_logField hcs.ne' hα.ne' hJe]
  have := (hmono.monotone.monovary monotone_id).sub_mul_sub_nonneg x.2 (γ / cs)
  simp only [id] at this
  nlinarith

private lemma lyapDeriv_logField_eq_zero_iff (hmono : StrictMono g) (hcs : 0 < cs) (hα : 0 < α)
    {J : ℝ} (hJe : h J = g (γ / cs)) (x : ℝ × ℝ) :
    lyapDeriv h cs γ α u J x (logField g h cs γ α u x) = 0 ↔ x.2 = γ / cs := by
  rw [lyapDeriv_logField hcs.ne' hα.ne' hJe]
  constructor
  · intro h0
    have : (x.2 - γ / cs) * (g x.2 - g (γ / cs)) = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 (by linarith)
      · exact h1
    rcases mul_eq_zero.1 this with h2 | h2
    · linarith
    · exact hmono.injective (by linarith)
  · intro h0
    rw [h0]
    ring

private lemma lyap_nonneg (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hcs : 0 < cs)
    (hα : 0 < α) (hu : 0 < u) {J : ℝ} (hJ : 0 < J) (x : ℝ × ℝ) :
    0 ≤ lyap h cs γ α u J x := by
  unfold lyap
  have := lyapPhi_nonneg hh hanti hu hJ x.1
  positivity

private lemma lyap_pos (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hcs : 0 < cs)
    (hα : 0 < α) (hu : 0 < u) {J : ℝ} (hJ : 0 < J) {x : ℝ × ℝ}
    (hx : x ≠ (log (J / u), γ / cs)) : 0 < lyap h cs γ α u J x := by
  unfold lyap
  have h1 := lyapPhi_nonneg hh hanti hu hJ x.1
  by_cases hp : x.1 = log (J / u)
  · have h2 : x.2 ≠ γ / cs := fun h2 => hx (Prod.ext hp h2)
    have : 0 < (x.2 - γ / cs) ^ 2 := by
      have : x.2 - γ / cs ≠ 0 := sub_ne_zero.2 h2
      positivity
    have : 0 < cs / (2 * α) * (x.2 - γ / cs) ^ 2 := by positivity
    linarith
  · have := lyapPhi_pos hh hanti hu hJ hp
    have : 0 ≤ cs / (2 * α) * (x.2 - γ / cs) ^ 2 := by positivity
    linarith

private lemma lyap_eq (u J : ℝ) : lyap h cs γ α u J (log (J / u), γ / cs) = 0 := by
  simp [lyap, lyapPhi_self]

private lemma isCompact_lyap_sublevel (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hanti : StrictAntiOn h (Ici 0))
    (hcs : 0 < cs) (hα : 0 < α) (hu : 0 < u) {J : ℝ} (hJ : 0 < J) (c : ℝ) :
    IsCompact {x : ℝ × ℝ | lyap h cs γ α u J x ≤ c} := by
  obtain ⟨m, hm, hcoer⟩ := lyapPhi_coercive hh hanti hu hJ
  set pe := log (J / u)
  have hcont : Continuous (lyap h cs γ α u J) := (differentiable_lyap hh hu.le).continuous
  have hbox : {x : ℝ × ℝ | lyap h cs γ α u J x ≤ c} ⊆
      Icc (pe - (1 + c / m)) (pe + (1 + c / m)) ×ˢ
        Icc (γ / cs - (1 + 2 * α * c / cs)) (γ / cs + (1 + 2 * α * c / cs)) := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    have hq : 0 ≤ cs / (2 * α) * (x.2 - γ / cs) ^ 2 := by positivity
    have hφ := lyapPhi_nonneg hh hanti hu hJ x.1
    have h1 : lyapPhi h u (h J) (log (J / u)) x.1 ≤ c := by unfold lyap at hx; linarith
    have h2 : cs / (2 * α) * (x.2 - γ / cs) ^ 2 ≤ c := by unfold lyap at hx; linarith
    have hc1 : |x.1 - pe| ≤ 1 + c / m := by
      have := hcoer x.1
      have : m * |x.1 - pe| ≤ c + m := by linarith
      have : |x.1 - pe| ≤ (c + m) / m := (le_div_iff₀ hm).2 (by linarith)
      calc |x.1 - pe| ≤ (c + m) / m := this
        _ = 1 + c / m := by field_simp; ring
    have hc2 : |x.2 - γ / cs| ≤ 1 + 2 * α * c / cs := by
      have hsq : (x.2 - γ / cs) ^ 2 ≤ 2 * α * c / cs := by
        rw [le_div_iff₀ hcs]
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * α)
        calc (x.2 - γ / cs) ^ 2 * cs = 2 * α * (cs / (2 * α) * (x.2 - γ / cs) ^ 2) := by
              field_simp
          _ ≤ 2 * α * c := this
      have : |x.2 - γ / cs| ≤ 1 + (x.2 - γ / cs) ^ 2 := by
        rcases abs_cases (x.2 - γ / cs) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
      linarith
    rw [abs_le] at hc1 hc2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_le hcont continuous_const) hbox

/-! ### Well-posedness -/

/-- For `g` `C¹` and strictly increasing, `h` `C¹` and strictly decreasing on `[0, ∞)`,
`cs, α, u, J > 0` and `h(J) = g(γ / cs)`: from every `y₀` with `W(y₀) ≤ c` there is a solution
on `[0, ∞)` in the coordinates `(log I, β)` that stays in `{W ≤ c}`. -/
private lemma exists_logSolution (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hmono : StrictMono g)
    (hanti : StrictAntiOn h (Ici 0)) (hcs : 0 < cs) (hα : 0 < α) (hu : 0 < u) {J : ℝ}
    (hJ : 0 < J) (hJe : h J = g (γ / cs)) {c : ℝ} {y₀ : ℝ × ℝ}
    (hc : lyap h cs γ α u J y₀ ≤ c) :
    ∃ x : ℝ → ℝ × ℝ, x 0 = y₀ ∧ (∀ t, 0 ≤ t → lyap h cs γ α u J (x t) ≤ c) ∧
      ∀ t, 0 ≤ t → HasDerivAt x (logField g h cs γ α u (x t)) t := by
  obtain ⟨x, hx0, hxc, hxd⟩ :=
    MathlibExt.Analysis.ODE.exists_forward_solution_of_compact_sublevel_nonpos
      (contDiff_logField hg hh hu).locallyLipschitz (differentiable_lyap hh hu.le)
      (isCompact_lyap_sublevel hh hanti hcs hα hu hJ c) 0 hc fun y => by
        rw [(hasFDerivAt_lyap hh hu.le y).fderiv]
        exact lyapDeriv_logField_nonpos hmono hcs hα hJe y
  exact ⟨x, hx0, fun t ht => hxc t ht, fun t ht => hxd t ht⟩

/-- A solution in the coordinates `(log I, β)` gives a solution of the model. -/
private lemma isSolution_of_logSolution {x : ℝ → ℝ × ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (logField g h cs γ α u (x t)) t) :
    IsSolution g h cs γ α u (fun t => exp (x t).1) (fun t => (x t).2) := by
  constructor
  · intro t ht
    have h1 : HasDerivAt (fun t => (x t).1) (cs * (x t).2 - γ) t := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t (hx t ht)
      simpa [logField, Function.comp_def] using this
    convert h1.exp using 1
    ring
  · intro t ht
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t (hx t ht)
    simpa [logField, Function.comp_def] using this

/-- Forward uniqueness for a locally Lipschitz autonomous field on `ℝ × ℝ`. -/
private lemma eq_of_locallyLipschitz {F : ℝ × ℝ → ℝ × ℝ} (hF : LocallyLipschitz F)
    {X Y : ℝ → ℝ × ℝ} (hX : ∀ t, 0 ≤ t → HasDerivAt X (F (X t)) t)
    (hY : ∀ t, 0 ≤ t → HasDerivAt Y (F (Y t)) t) (h0 : X 0 = Y 0) :
    ∀ t, 0 ≤ t → X t = Y t := by
  intro T hT
  have hXc : ContinuousOn X (Icc 0 T) := fun t ht => (hX t ht.1).continuousAt.continuousWithinAt
  have hYc : ContinuousOn Y (Icc 0 T) := fun t ht => (hY t ht.1).continuousAt.continuousWithinAt
  set K := X '' Icc 0 T ∪ Y '' Icc 0 T
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hXc).union (isCompact_Icc.image_of_continuousOn hYc)
  obtain ⟨L, hL⟩ := (hF.locallyLipschitzOn (s := K)).exists_lipschitzOnWith_of_compact hK
  have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => K) (K := L)
    (fun _ _ => hL) hXc (fun t ht => (hX t ht.1).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hYc
    (fun t ht => (hY t ht.1).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h0
  exact this ⟨hT, le_rfl⟩

/-- The infectives of a solution with `I(0) > 0` stay positive, as
`I(t) = I(0) e^{∫₀ᵗ (cs β - γ)}`. -/
private lemma IsSolution.infected_pos {I β : ℝ → ℝ} (hsol : IsSolution g h cs γ α u I β)
    (hI0 : 0 < I 0) : ∀ t, 0 ≤ t → 0 < I t := by
  intro t ht
  rw [Domains.Biology.Epidemiology.BehavioralFeedbackSIR.eq_mul_exp_integral_of_right
    (k := fun s => cs * β s - γ) (t₀ := 0) (T := t)
    (fun s hs => ((continuousAt_const.mul (hsol.hasDerivAt_contactRate s hs.1).continuousAt).sub
      continuousAt_const).continuousWithinAt)
    (fun s hs => (hsol.hasDerivAt_infected s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hsol.hasDerivAt_infected s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩]
  positivity

/-- For a solution with `I(0) > 0`, the pair `(log I, β)` solves the reduced model in the
coordinates `(log I, β)` on `[0, ∞)`. -/
private lemma hasDerivAt_log_of_isSolution {I β : ℝ → ℝ} (hsol : IsSolution g h cs γ α u I β)
    (hI0 : 0 < I 0) :
    ∀ t, 0 ≤ t → HasDerivAt (fun s => (log (I s), β s))
      (logField g h cs γ α u (log (I t), β t)) t := by
  intro t ht
  have hpos := hsol.infected_pos hI0 t ht
  have h1 : HasDerivAt (fun s => log (I s)) (cs * β t - γ) t := by
    have := (hsol.hasDerivAt_infected t ht).log hpos.ne'
    convert this using 1
    field_simp
  convert h1.prodMk (hsol.hasDerivAt_contactRate t ht) using 1
  simp [logField, exp_log hpos]

/-- For `g` `C¹`, `h` `C¹` on `[0, ∞)` and `u > 0`, two solutions of the model with the same
initial state, with `I(0) > 0`, agree for `t ≥ 0`. -/
private lemma isSolution_unique (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hu : 0 < u) {I β I' β' : ℝ → ℝ} (h₁ : IsSolution g h cs γ α u I β)
    (h₂ : IsSolution g h cs γ α u I' β') (hI0 : 0 < I 0) (hI : I 0 = I' 0) (hβ : β 0 = β' 0) :
    ∀ t, 0 ≤ t → I t = I' t ∧ β t = β' t := by
  have hI0' : 0 < I' 0 := hI ▸ hI0
  have key := eq_of_locallyLipschitz
    (contDiff_logField (cs := cs) (γ := γ) (α := α) hg hh hu).locallyLipschitz
    (hasDerivAt_log_of_isSolution h₁ hI0) (hasDerivAt_log_of_isSolution h₂ hI0')
    (by rw [hI, hβ])
  intro t ht
  have hk := Prod.ext_iff.1 (key t ht)
  simp only at hk
  refine ⟨?_, hk.2⟩
  rw [← exp_log (h₁.infected_pos hI0 t ht), ← exp_log (h₂.infected_pos hI0' t ht), hk.1]

/-- Under the hypotheses of `exists_logSolution`, a solution of the model with `I(0) > 0` is the
image of a solution `(p, β)` in the coordinates `(log I, β)`: `I(t) = e^{p(t)}`, and
`W(p(t), β(t)) ≤ W(p(0), β(0))`. -/
private lemma exists_logSolution_of_isSolution (hg : ContDiff ℝ 1 g)
    (hh : ContDiffOn ℝ 1 h (Ici 0)) (hmono : StrictMono g) (hanti : StrictAntiOn h (Ici 0))
    (hcs : 0 < cs) (hα : 0 < α) (hu : 0 < u) {J : ℝ} (hJ : 0 < J) (hJe : h J = g (γ / cs))
    {I β : ℝ → ℝ} (hsol : IsSolution g h cs γ α u I β) (hI0 : 0 < I 0) :
    ∃ x : ℝ → ℝ × ℝ, x 0 = (log (I 0), β 0) ∧
      (∀ t, 0 ≤ t → lyap h cs γ α u J (x t) ≤ lyap h cs γ α u J (log (I 0), β 0)) ∧
      (∀ t, 0 ≤ t → HasDerivAt x (logField g h cs γ α u (x t)) t) ∧
      ∀ t, 0 ≤ t → I t = exp (x t).1 ∧ β t = (x t).2 := by
  obtain ⟨x, hx0, hxc, hxd⟩ := exists_logSolution hg hh hmono hanti hcs hα hu hJ hJe le_rfl
    (y₀ := (log (I 0), β 0))
  refine ⟨x, hx0, hxc, hxd, ?_⟩
  exact isSolution_unique hg hh hu hsol (isSolution_of_logSolution hxd) hI0
    (by simp [hx0, exp_log hI0]) (by simp [hx0])

/-! ### Global asymptotic stability -/

/-- LaSalle's principle in the coordinates `(log I, β)`, under the hypotheses of
`exists_logSolution`: every forward solution in a sublevel set of `W` tends to
`(log (J / u), γ / cs)`. -/
private lemma logSolution_tendsto (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hmono : StrictMono g) (hanti : StrictAntiOn h (Ici 0)) (hcs : 0 < cs) (hα : 0 < α)
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) (hJe : h J = g (γ / cs)) {x : ℝ → ℝ × ℝ} {c : ℝ}
    (hxc : ∀ t, 0 ≤ t → lyap h cs γ α u J (x t) ≤ c)
    (hxd : ∀ t, 0 ≤ t → HasDerivAt x (logField g h cs γ α u (x t)) t) :
    Tendsto x atTop (𝓝 (log (J / u), γ / cs)) := by
  set K := {y : ℝ × ℝ | lyap h cs γ α u J y ≤ c}
  have hK : IsCompact K := isCompact_lyap_sublevel hh hanti hcs hα hu hJ c
  obtain ⟨L, hL⟩ := ((contDiff_logField (cs := cs) (γ := γ) (α := α) (u := u)
    hg hh hu).locallyLipschitz.locallyLipschitzOn (s := K)).exists_lipschitzOnWith_of_compact hK
  have hinv : MathlibExt.Analysis.ODE.IsForwardInvariant (logField g h cs γ α u) K := by
    intro y hy
    obtain ⟨φ, hφ0, hφc, hφd⟩ := exists_logSolution hg hh hmono hanti hcs hα hu hJ hJe hy
    exact ⟨φ, fun t ht => (hφd t ht).hasDerivWithinAt, hφ0, hφc⟩
  refine MathlibExt.Analysis.ODE.tendsto_of_lasalle hK hL hinv
    (fun t ht => (hxd t ht).hasDerivWithinAt) hxc (V' := lyapDeriv h cs γ α u J)
    (fun y _ => hasFDerivAt_lyap hh hu.le y)
    (fun y _ => lyapDeriv_logField_nonpos hmono hcs hα hJe y)
    ?_
  intro y hy
  obtain ⟨A, ⟨hAZ, hAinv⟩, hyA⟩ := hy
  obtain ⟨φ, hφ, hφ0, hφA⟩ := hAinv y hyA
  have hβ : ∀ t, 0 ≤ t → (φ t).2 = γ / cs := fun t ht =>
    (lyapDeriv_logField_eq_zero_iff hmono hcs hα hJe _).1 (hAZ (hφA t ht)).2
  have hd : HasDerivWithinAt (fun t => (φ t).2) (logField g h cs γ α u (φ 0)).2 (Ici 0) 0 := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := φ 0)).comp_hasDerivWithinAt 0 (hφ 0 le_rfl)
    simpa [Function.comp_def] using this
  have hd0 : HasDerivWithinAt (fun t => (φ t).2) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (γ / cs)).congr (fun t ht => hβ t ht) (hβ 0 le_rfl)
  have heq := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd hd0
  simp only [logField] at heq
  rw [hβ 0 le_rfl] at heq
  have hhe : h (u * exp (φ 0).1) = h J := by
    rw [hJe]
    have : g (γ / cs) - h (u * exp (φ 0).1) = 0 := by
      rcases mul_eq_zero.1 heq with h1 | h1
      · exact absurd h1 (by linarith)
      · exact h1
    linarith
  have hJ' : u * exp (φ 0).1 = J :=
    hanti.injOn (mem_Ici.2 (by positivity)) (mem_Ici.2 hJ.le) hhe
  have hp : (φ 0).1 = log (J / u) := by
    rw [← hJ', mul_div_cancel_left₀ _ hu.ne', log_exp]
  rw [mem_singleton_iff, ← hφ0]
  exact Prod.ext hp (hβ 0 le_rfl)

/-- For `h` `C¹` and strictly decreasing on `[0, ∞)`, `cs, α, u, J > 0` and `r > 0`, there is
`δ > 0` such that every curve continuous on `[0, ∞)`, along which `W` stays at most its initial
value, that starts within `δ` of `(log (J / u), γ / cs)` stays within `r` of it. -/
private lemma logSolution_stable (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hcs : 0 < cs) (hα : 0 < α) (hu : 0 < u) {J : ℝ} (hJ : 0 < J) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x : ℝ → ℝ × ℝ, ContinuousOn x (Ici 0) →
      (∀ t, 0 ≤ t → lyap h cs γ α u J (x t) ≤ lyap h cs γ α u J (x 0)) →
      dist (x 0) (log (J / u), γ / cs) < δ → ∀ t, 0 ≤ t → dist (x t) (log (J / u), γ / cs) < r := by
  set ye : ℝ × ℝ := (log (J / u), γ / cs)
  set W := lyap h cs γ α u J
  have hWc : Continuous W := (differentiable_lyap hh hu.le).continuous
  have hS : IsCompact (Metric.sphere ye (r / 2)) := isCompact_sphere _ _
  have hSne : (Metric.sphere ye (r / 2)).Nonempty := by
    refine ⟨(ye.1 + r / 2, ye.2), ?_⟩
    rw [mem_sphere_iff_norm]
    simp [Prod.norm_def, abs_of_pos hr, (half_pos hr).le]
  obtain ⟨y₁, hy₁S, hy₁min⟩ := hS.exists_isMinOn hSne hWc.continuousOn
  have hm : 0 < W y₁ := by
    refine lyap_pos hh hanti hcs hα hu hJ fun hy => ?_
    rw [Metric.mem_sphere, hy, dist_self] at hy₁S
    linarith
  obtain ⟨δ₁, hδ₁, hδ₁W⟩ := Metric.continuousAt_iff.1 hWc.continuousAt (W y₁) hm
  refine ⟨min δ₁ (r / 2), lt_min hδ₁ (half_pos hr), fun x hx hxW hx0 t ht => ?_⟩
  have hWe : W ye = 0 := lyap_eq u J
  have hW0 : W (x 0) < W y₁ := by
    have := hδ₁W (lt_of_lt_of_le hx0 (min_le_left _ _))
    rw [hWe, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  by_contra hcon
  push Not at hcon
  have hx' : ContinuousOn x (Icc 0 t) := hx.mono fun s (hs : s ∈ Icc 0 t) => mem_Ici.2 hs.1
  have hcont : ContinuousOn (fun s => dist (x s) ye) (Icc 0 t) := by fun_prop
  obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc ht hcont
    ⟨(lt_of_lt_of_le hx0 (min_le_right _ _)).le, by linarith⟩
  have hxs : x s ∈ Metric.sphere ye (r / 2) := hsr
  have h1 := isMinOn_iff.1 hy₁min _ hxs
  have h2 := hxW s hs.1
  linarith

/-- Under the hypotheses of `exists_logSolution`, every solution with `I(0) > 0` tends to the
endemic state `(J / u, γ / cs)`. -/
private lemma tendsto_of_isSolution (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hmono : StrictMono g) (hanti : StrictAntiOn h (Ici 0)) (hcs : 0 < cs) (hα : 0 < α)
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) (hJe : h J = g (γ / cs)) {I β : ℝ → ℝ}
    (hsol : IsSolution g h cs γ α u I β) (hI0 : 0 < I 0) :
    Tendsto (fun t => (I t, β t)) atTop (𝓝 (J / u, γ / cs)) := by
  obtain ⟨x, -, hxc, hxd, hrep⟩ :=
    exists_logSolution_of_isSolution hg hh hmono hanti hcs hα hu hJ hJe hsol hI0
  have hx := logSolution_tendsto hg hh hmono hanti hcs hα hu hJ hJe hxc hxd
  have hcont : Continuous fun y : ℝ × ℝ => (exp y.1, y.2) := by fun_prop
  have := (hcont.tendsto _).comp hx
  rw [show ((exp (log (J / u)), γ / cs) : ℝ × ℝ) = (J / u, γ / cs) by
    rw [exp_log (div_pos hJ hu)]] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  obtain ⟨h1, h2⟩ := hrep t ht
  simp [h1, h2]

/-- Under the hypotheses of `exists_logSolution`, the endemic state `(J / u, γ / cs)` is Lyapunov
stable. -/
private lemma stable_of_isSolution (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hmono : StrictMono g) (hanti : StrictAntiOn h (Ici 0)) (hcs : 0 < cs) (hα : 0 < α)
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) (hJe : h J = g (γ / cs)) :
    ∀ ε > 0, ∃ δ > 0, ∀ I β : ℝ → ℝ, IsSolution g h cs γ α u I β →
      dist (I 0, β 0) (J / u, γ / cs) < δ → ∀ t, 0 ≤ t → dist (I t, β t) (J / u, γ / cs) < ε := by
  intro ε hε
  have hJu : 0 < J / u := div_pos hJ hu
  -- `(p, β) ↦ (e^p, β)` is continuous at the equilibrium
  have hΨ : ContinuousAt (fun y : ℝ × ℝ => (exp y.1, y.2)) (log (J / u), γ / cs) := by
    fun_prop
  obtain ⟨r, hr, hrΨ⟩ := Metric.continuousAt_iff.1 hΨ ε hε
  obtain ⟨δ', hδ', hδ'stab⟩ := logSolution_stable (γ := γ) hh hanti hcs hα hu hJ hr
  -- `(I, β) ↦ (log I, β)` is continuous at the endemic state
  have hΛ : ContinuousAt (fun z : ℝ × ℝ => (log z.1, z.2)) (J / u, γ / cs) :=
    (continuousAt_fst.log hJu.ne').prodMk continuousAt_snd
  obtain ⟨δ₂, hδ₂, hδ₂Λ⟩ := Metric.continuousAt_iff.1 hΛ δ' hδ'
  refine ⟨min δ₂ (J / u), lt_min hδ₂ hJu, fun I β hsol h0 t ht => ?_⟩
  have hI0 : 0 < I 0 := by
    have h1 : dist (I 0) (J / u) < J / u :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h0 (min_le_right _ _))
    rw [Real.dist_eq] at h1
    linarith [neg_abs_le (I 0 - J / u)]
  obtain ⟨x, hx0, hxc, hxd, hrep⟩ :=
    exists_logSolution_of_isSolution hg hh hmono hanti hcs hα hu hJ hJe hsol hI0
  have hxcont : ContinuousOn x (Ici 0) := fun t ht =>
    (hxd t ht).continuousAt.continuousWithinAt
  have hx0d : dist (x 0) (log (J / u), γ / cs) < δ' := by
    rw [hx0]
    exact hδ₂Λ (lt_of_lt_of_le h0 (min_le_left _ _))
  have hW : ∀ t, 0 ≤ t → lyap h cs γ α u J (x t) ≤ lyap h cs γ α u J (x 0) := by
    intro t ht
    rw [hx0]
    exact hxc t ht
  have := hrΨ (hδ'stab x hxcont hW hx0d t ht)
  obtain ⟨h1, h2⟩ := hrep t ht
  simpa [h1, h2, exp_log hJu] using this

/-! ### Linearization -/

-- For `u ≥ 0`, `g` differentiable at `β` and `h` differentiable within `[0, ∞)` at `u I`,
-- `vectorField` has the derivative `jacobian` at `(I, β)` within the half-space `I ≥ 0`.
private lemma hasFDerivWithinAt_vectorField (hu : 0 ≤ u) {I β : ℝ} (hg : DifferentiableAt ℝ g β)
    (hh : DifferentiableWithinAt ℝ h (Ici 0) (u * I)) :
    HasFDerivWithinAt (vectorField g h cs γ α u)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian g h cs γ α u I β)))
      {x | 0 ≤ x 0} ![I, β] := by
  have hX := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (![I, β] : Fin 2 → ℝ)).hasFDerivWithinAt
    (s := {x : Fin 2 → ℝ | 0 ≤ x 0})
  have hB := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (![I, β] : Fin 2 → ℝ)).hasFDerivWithinAt
    (s := {x : Fin 2 → ℝ | 0 ≤ x 0})
  apply hasFDerivWithinAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivWithinAt (fun x => vectorField g h cs γ α u x 0) _ _ _
    simp only [vectorField, Matrix.cons_val_zero]
    convert ((hB.const_mul cs).sub_const γ).mul hX using 1
    ext v
    simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · change HasFDerivWithinAt (fun x => vectorField g h cs γ α u x 1) _ _ _
    simp only [vectorField, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hg' := hg.hasDerivAt.comp_hasFDerivWithinAt (![I, β] : Fin 2 → ℝ) hB
    have hh' := hh.hasDerivWithinAt.comp_hasFDerivWithinAt (![I, β] : Fin 2 → ℝ)
      (hX.const_mul u) (fun x (hx : 0 ≤ x 0) => mem_Ici.2 (mul_nonneg hu hx))
    have key := (hg'.sub hh').const_mul (-α)
    simp only [Function.comp_def] at key
    convert key using 1
    ext v
    simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring

-- For `u > 0`, `I > 0`, `g` differentiable at `β` and `h` differentiable within `[0, ∞)` at
-- `u I`, `vectorField` has the derivative `jacobian` at `(I, β)`.
private lemma hasFDerivAt_vectorField (hu : 0 < u) {I β : ℝ} (hI : 0 < I)
    (hg : DifferentiableAt ℝ g β) (hh : DifferentiableWithinAt ℝ h (Ici 0) (u * I)) :
    HasFDerivAt (vectorField g h cs γ α u)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian g h cs γ α u I β))) ![I, β] :=
  (hasFDerivWithinAt_vectorField hu.le hg hh).hasFDerivAt
    ((continuous_apply 0).continuousAt.preimage_mem_nhds (Ici_mem_nhds (by simpa using hI)))

private lemma norm_vec_two (a b : ℝ) : ‖(![a, b] : Fin 2 → ℝ)‖ = max |a| |b| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg a))).2 fun i => ?_
    fin_cases i <;> simp [Real.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 0
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 1

private lemma dist_eq_norm_vec_two (a b c d : ℝ) :
    dist (a, b) (c, d) = ‖(![a, b] : Fin 2 → ℝ) - ![c, d]‖ := by
  have : (![a, b] : Fin 2 → ℝ) - ![c, d] = ![a - c, b - d] := by
    ext i; fin_cases i <;> simp
  rw [this, norm_vec_two, Prod.dist_eq, Real.dist_eq, Real.dist_eq]

private lemma hasDerivAt_vec_of_isSolution {I β : ℝ → ℝ} (hsol : IsSolution g h cs γ α u I β)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (![I s, β s] : Fin 2 → ℝ)) (vectorField g h cs γ α u ![I t, β t]) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [vectorField] using hsol.hasDerivAt_infected t ht
  · simpa [vectorField] using hsol.hasDerivAt_contactRate t ht

/-- For `g` `C¹`, `h` `C¹` on `[0, ∞)`, `cs, α, u, J > 0`, `h(J) = g(γ / cs)`, `g'(γ / cs) > 0`
and `h'(J) < 0`, the endemic state `(J / u, γ / cs)` is locally exponentially stable. -/
private lemma exponentiallyStable_of_isSolution (hg : ContDiff ℝ 1 g)
    (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hcs : 0 < cs) (hα : 0 < α) (hu : 0 < u) {J : ℝ} (hJe : h J = g (γ / cs))
    (hg' : 0 < deriv g (γ / cs)) (hh' : deriv h J < 0) (hJ : 0 < J) :
    ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ I β : ℝ → ℝ, IsSolution g h cs γ α u I β →
      dist (I 0, β 0) (J / u, γ / cs) < δ → ∀ t, 0 ≤ t →
        dist (I t, β t) (J / u, γ / cs) ≤
          C * exp (-(μ * t)) * dist (I 0, β 0) (J / u, γ / cs) := by
  have huJ : u * (J / u) = J := mul_div_cancel₀ J hu.ne'
  have hf : vectorField g h cs γ α u ![J / u, γ / cs] = 0 := by
    ext i
    fin_cases i
    · simp [vectorField, mul_div_cancel₀ γ hcs.ne']
    · simp [vectorField, huJ, hJe]
  have hfA := hasFDerivAt_vectorField (cs := cs) (γ := γ) (α := α) (I := J / u)
    (β := γ / cs) hu (div_pos hJ hu) (hg.differentiable one_ne_zero (γ / cs))
    ((hh.differentiableOn one_ne_zero) _ (mem_Ici.2 (by positivity)))
  set A := jacobian g h cs γ α u (J / u) (γ / cs)
  have hA : A.IsHurwitz := by
    rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
    have htr : A.trace = -(α * deriv g (γ / cs)) := by
      simp [A, jacobian, Matrix.trace_fin_two, mul_div_cancel₀ γ hcs.ne']
    have hdet : A.det = -(cs * (J / u) * (α * u * deriv h J)) := by
      simp [A, jacobian, Matrix.det_fin_two, mul_div_cancel₀ γ hcs.ne', huJ,
        derivWithin_of_mem_nhds (Ici_mem_nhds hJ)]
    rw [htr, hdet]
    constructor
    · have := mul_pos hα hg'
      linarith
    · have h1 : 0 < cs * (J / u) * (α * u) := by positivity
      nlinarith
  obtain ⟨δ, C, μ, hδ, hC, hμ, hdecay⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hf hfA hA
  refine ⟨δ, C, μ, hδ, hC, hμ, fun I β hsol h0 t ht => ?_⟩
  rw [dist_eq_norm_vec_two] at h0 ⊢
  rw [dist_eq_norm_vec_two]
  exact hdecay (fun s => ![I s, β s]) (fun s hs => hasDerivAt_vec_of_isSolution hsol hs) h0 t ht

/-! ### The disease-free state -/

/-- For `g` strictly increasing, `h` strictly decreasing on `[0, ∞)` and `cs > 0`: if
`h(J) = g(γ / cs)` for some `J > 0` and `g(βd) = h(0)`, then `cs βd - γ > 0`. -/
private lemma diseaseFree_rate_pos (hmono : StrictMono g) (hanti : StrictAntiOn h (Ici 0))
    (hcs : 0 < cs) {J : ℝ} (hJ : 0 < J) (hJe : h J = g (γ / cs)) {βd : ℝ} (hd : g βd = h 0) :
    0 < cs * βd - γ := by
  have h1 : h J < h 0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hJ.le) hJ
  rw [hJe, ← hd] at h1
  have h2 : γ / cs < βd := hmono.lt_iff_lt.1 h1
  have h3 := (div_lt_iff₀ hcs).1 h2
  linarith

/-- For a solution with `I > 0` on `[0, ∞)` and `T ≥ 0`, if `cs β - γ ≥ κ` on `[0, T]`, then
`I(T) ≥ I(0) e^{κ T}`. -/
private lemma infected_ge_exp {I β : ℝ → ℝ} (hsol : IsSolution g h cs γ α u I β)
    (hpos : ∀ t, 0 ≤ t → 0 < I t) {κ T : ℝ} (hT : 0 ≤ T)
    (hκ : ∀ t ∈ Icc 0 T, κ ≤ cs * β t - γ) : I 0 * exp (κ * T) ≤ I T := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun s => log (I s)) (cs * β t - γ) t := by
    intro t ht
    have := (hsol.hasDerivAt_infected t ht).log (hpos t ht).ne'
    convert this using 1
    field_simp [(hpos t ht).ne']
  have key := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv (f := fun s => log (I s))
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
    (C := κ) (fun t ht => by
      rw [(hd t (interior_subset ht).1).deriv]
      exact hκ t (interior_subset ht)) 0 (left_mem_Icc.2 hT) T (right_mem_Icc.2 hT) hT
  have h1 : log (I 0) + κ * T ≤ log (I T) := by
    simp only [sub_zero] at key
    linarith
  have h2 := exp_le_exp.2 h1
  rw [exp_add, exp_log (hpos 0 le_rfl), exp_log (hpos T hT)] at h2
  exact h2

/-- Under the hypotheses of `exists_logSolution`, there is a solution through every state with
`I > 0`. -/
private lemma exists_isSolution (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hmono : StrictMono g)
    (hanti : StrictAntiOn h (Ici 0)) (hcs : 0 < cs) (hα : 0 < α) (hu : 0 < u) {J : ℝ}
    (hJ : 0 < J) (hJe : h J = g (γ / cs)) {I₀ β₀ : ℝ} (hI₀ : 0 < I₀) :
    ∃ I β : ℝ → ℝ, IsSolution g h cs γ α u I β ∧ I 0 = I₀ ∧ β 0 = β₀ := by
  obtain ⟨x, hx0, -, hxd⟩ := exists_logSolution hg hh hmono hanti hcs hα hu hJ hJe le_rfl
    (y₀ := (log I₀, β₀))
  exact ⟨_, _, isSolution_of_logSolution hxd, by simp [hx0, exp_log hI₀], by simp [hx0]⟩

/-- Escape from the disease-free state `(0, βd)`: for `cs > 0`, `0 < κ < cs βd - γ` and
`r = (cs βd - γ - κ) / cs`, every solution with `I(0) > 0` grows at least like `I(0) e^{κ t}` while
it stays within `r` of `(0, βd)`, and it leaves that neighbourhood. -/
private lemma diseaseFree_escape (hcs : 0 < cs) {βd κ : ℝ} (hκ0 : 0 < κ)
    (hκ : κ < cs * βd - γ) {I β : ℝ → ℝ} (hsol : IsSolution g h cs γ α u I β) (hI0 : 0 < I 0) :
    (∀ T, 0 ≤ T → (∀ t ∈ Icc 0 T, dist (I t, β t) (0, βd) ≤ (cs * βd - γ - κ) / cs) →
      I 0 * exp (κ * T) ≤ I T) ∧
    ∃ t, 0 ≤ t ∧ (cs * βd - γ - κ) / cs < dist (I t, β t) (0, βd) := by
  set r := (cs * βd - γ - κ) / cs with hr
  have hrpos : 0 < r := div_pos (by linarith) hcs
  have hpos := hsol.infected_pos hI0
  have hgrow : ∀ T, 0 ≤ T → (∀ t ∈ Icc 0 T, dist (I t, β t) (0, βd) ≤ r) →
      I 0 * exp (κ * T) ≤ I T := by
    intro T hT hball
    refine infected_ge_exp hsol hpos hT fun t ht => ?_
    have h1 : dist (β t) βd ≤ r := le_trans (le_max_right _ _) (hball t ht)
    rw [Real.dist_eq, abs_le] at h1
    have h2 : cs * r = cs * βd - γ - κ := by rw [hr]; field_simp
    nlinarith
  refine ⟨hgrow, ?_⟩
  by_contra hcon
  push Not at hcon
  set T := r / (κ * I 0) with hT
  have hT0 : 0 ≤ T := by positivity
  have h1 := hgrow T hT0 fun t ht => hcon t ht.1
  have h2 : I T ≤ r := by
    have := le_trans (le_max_left _ _) (hcon T hT0)
    rw [Real.dist_eq, sub_zero] at this
    exact le_trans (le_abs_self _) this
  have h3 : 1 + κ * T ≤ exp (κ * T) := by linarith [add_one_le_exp (κ * T)]
  have h4 : I 0 * (κ * T) = r := by rw [hT]; field_simp
  nlinarith

/-- The matrix `jacobian` at `(0, βd)` has the eigenvalue `cs βd - γ` (a point of the spectrum of
its complexification). -/
private lemma mem_spectrum_jacobian_diseaseFree (βd : ℝ) :
    ((cs * βd - γ : ℝ) : ℂ) ∈ spectrum ℂ ((jacobian g h cs γ α u 0 βd).map (algebraMap ℝ ℂ)) := by
  rw [MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_isCharRoot,
    MathlibExt.Biology.Dynamics.PlanarStability.IsCharRoot]
  simp only [jacobian, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  push_cast
  ring

/-! ### Fold-change detection -/

/-- Rescaling: if `(I, β)` solves the model with perception `u₁`, then `((u₁ / u₂) I, β)` solves
it with perception `u₂`. -/
private lemma isSolution_rescale {u₁ u₂ : ℝ} (hu₂ : u₂ ≠ 0) {I β : ℝ → ℝ}
    (hsol : IsSolution g h cs γ α u₁ I β) :
    IsSolution g h cs γ α u₂ (fun t => u₁ / u₂ * I t) β := by
  constructor
  · intro t ht
    convert (hsol.hasDerivAt_infected t ht).const_mul (u₁ / u₂) using 1
    ring
  · intro t ht
    have : u₂ * (u₁ / u₂ * I t) = u₁ * I t := by field_simp
    rw [this]
    exact hsol.hasDerivAt_contactRate t ht

/-- Fold-change detection: for `g` `C¹`, `h` `C¹` on `[0, ∞)`, `J = h⁻¹(g(γ / cs)) > 0` and
`u₁, u₂, q > 0`, solutions with perception parameters `q u₁` and `q u₂` that start at
`I = J / u₁` and `I = J / u₂` with the same contact rate have the same contact rate at every
`t ≥ 0`. -/
private lemma contactRate_eq_of_foldChange (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hJ : 0 < Function.invFunOn h (Ici 0) (g (γ / cs))) {u₁ u₂ q : ℝ} (hu₁ : 0 < u₁)
    (hu₂ : 0 < u₂) (hq : 0 < q) {I₁ β₁ I₂ β₂ : ℝ → ℝ}
    (h₁ : IsSolution g h cs γ α (q * u₁) I₁ β₁) (h₂ : IsSolution g h cs γ α (q * u₂) I₂ β₂)
    (hI₁ : I₁ 0 = endemicInfected g h cs γ u₁) (hI₂ : I₂ 0 = endemicInfected g h cs γ u₂)
    (hβ : β₁ 0 = β₂ 0) : ∀ t, 0 ≤ t → β₁ t = β₂ t := by
  have hs := isSolution_rescale (mul_pos hq hu₂).ne' h₁
  have hinit : q * u₁ / (q * u₂) * I₁ 0 = I₂ 0 := by
    simp only [hI₁, hI₂, endemicInfected]
    field_simp
  have hpos : 0 < q * u₁ / (q * u₂) * I₁ 0 := by
    rw [hinit, hI₂, endemicInfected]
    positivity
  have key := isSolution_unique hg hh (mul_pos hq hu₂) hs h₂ hpos hinit hβ
  exact fun t ht => (key t ht).2

/-! ### The full model -/

/-- A solution of a linear equation `f' = a f` on `[0, T]`, with `a` continuous, keeps the sign
of `f(0) > 0`. -/
private lemma pos_of_linear {f a : ℝ → ℝ} {T : ℝ} (ha : ContinuousOn a (Icc 0 T))
    (hf : ∀ τ ∈ Icc 0 T, HasDerivWithinAt f (a τ * f τ) (Icc 0 T) τ) (h0 : 0 < f 0) :
    ∀ τ ∈ Icc 0 T, 0 < f τ := by
  intro τ hτ
  rw [Domains.Biology.Epidemiology.BehavioralFeedbackSIR.eq_mul_exp_integral_of_right ha
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) τ hτ]
  positivity

/-- The compartments of a solution of the full model with `S(0) > 0` and `I(0) > 0` stay positive
on `[0, T]`. -/
private lemma IsFullSolution.pos {c ε T : ℝ} {S I β : ℝ → ℝ}
    (hsol : IsFullSolution g h c γ α u ε T S I β) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    ∀ τ ∈ Icc 0 T, 0 < S τ ∧ 0 < I τ := by
  have hcS : ContinuousOn S (Icc 0 T) := fun τ hτ =>
    (hsol.hasDerivWithinAt_susceptible τ hτ).continuousWithinAt
  have hcI : ContinuousOn I (Icc 0 T) := fun τ hτ =>
    (hsol.hasDerivWithinAt_infected τ hτ).continuousWithinAt
  have hcβ : ContinuousOn β (Icc 0 T) := fun τ hτ =>
    (hsol.hasDerivWithinAt_contactRate τ hτ).continuousWithinAt
  have hS := pos_of_linear (a := fun τ => -(c * β τ * I τ)) (by fun_prop)
    (fun τ hτ => by
      convert hsol.hasDerivWithinAt_susceptible τ hτ using 1
      ring) hS0
  have hI := pos_of_linear (a := fun τ => (c * S τ * β τ - γ) / ε) (by fun_prop)
    (fun τ hτ => by
      convert hsol.hasDerivWithinAt_infected τ hτ using 1
      ring) hI0
  exact fun τ hτ => ⟨hS τ hτ, hI τ hτ⟩

/-! ### The quasi-steady state as a function of `cs` -/

/-- The quasi-steady level `J(cs) = h⁻¹(g(γ / cs))` of `u I`. -/
private noncomputable def qssLevel (g h : ℝ → ℝ) (γ σ : ℝ) : ℝ :=
  Function.invFunOn h (Ici 0) (g (γ / σ))

/-- For `h` strictly decreasing on `[0, ∞)`, `Function.invFunOn h (Ici 0)` is continuous at every
interior point of `h '' [0, ∞)`. -/
private lemma continuousAt_invFunOn (hanti : StrictAntiOn h (Ici 0)) {y₀ : ℝ}
    (hy₀ : y₀ ∈ interior (h '' Ici 0)) :
    ContinuousAt (Function.invFunOn h (Ici 0)) y₀ := by
  have hspec : ∀ y ∈ interior (h '' Ici 0),
      0 < Function.invFunOn h (Ici 0) y ∧ h (Function.invFunOn h (Ici 0) y) = y :=
    fun y hy => invFunOn_spec hanti hy
  set hinv := Function.invFunOn h (Ici 0)
  obtain ⟨hx₀, hhx₀⟩ := hspec y₀ hy₀
  set x₀ := hinv y₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set e := min ε (x₀ / 2) with he
  have he0 : 0 < e := lt_min hε (half_pos hx₀)
  have hlo : h (x₀ + e) < y₀ := by
    rw [← hhx₀]
    exact hanti (mem_Ici.2 hx₀.le) (mem_Ici.2 (by linarith)) (by linarith)
  have hhi : y₀ < h (x₀ - e) := by
    rw [← hhx₀]
    exact hanti (mem_Ici.2 (by linarith [min_le_right ε (x₀ / 2)])) (mem_Ici.2 hx₀.le)
      (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hy₀
  refine ⟨min r (min (y₀ - h (x₀ + e)) (h (x₀ - e) - y₀)),
    lt_min hr (lt_min (by linarith) (by linarith)), fun y hy => ?_⟩
  have hyint : y ∈ interior (h '' Ici 0) := hball (lt_of_lt_of_le hy (min_le_left _ _))
  obtain ⟨hxpos, hhx⟩ := hspec y hyint
  have hy' := lt_of_lt_of_le hy (min_le_right _ _)
  rw [Real.dist_eq, abs_lt] at hy'
  rw [Real.dist_eq, abs_lt]
  have h1 := lt_of_lt_of_le hy'.2 (min_le_right _ _)
  have h2 := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hy'.1
  constructor
  · by_contra hcon
    push Not at hcon
    have : h (x₀ - e) ≤ h (hinv y) :=
      hanti.antitoneOn (mem_Ici.2 hxpos.le) (mem_Ici.2 (by linarith [min_le_right ε (x₀ / 2)]))
        (by linarith [min_le_left ε (x₀ / 2)])
    rw [hhx] at this
    linarith
  · by_contra hcon
    push Not at hcon
    have : h (hinv y) ≤ h (x₀ + e) :=
      hanti.antitoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 hxpos.le)
        (by linarith [min_le_left ε (x₀ / 2)])
    rw [hhx] at this
    linarith

/-- For `g` `C¹`, `h` `C¹` and strictly decreasing on `[0, ∞)`, the quasi-steady level is
differentiable at every `cs > 0` where (A4) holds and `h'(J(cs)) ≠ 0`. -/
private lemma hasDerivAt_qssLevel (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hanti : StrictAntiOn h (Ici 0)) {σ : ℝ} (hσ : 0 < σ)
    (hA4 : g (γ / σ) ∈ interior (h '' Ici 0)) (hh' : deriv h (qssLevel g h γ σ) ≠ 0) :
    HasDerivAt (qssLevel g h γ)
      ((deriv h (qssLevel g h γ σ))⁻¹ * (deriv g (γ / σ) * (-(γ / σ ^ 2)))) σ := by
  obtain ⟨hJ, hJe⟩ := invFunOn_spec hanti hA4
  have hinv : HasDerivAt (Function.invFunOn h (Ici 0)) (deriv h (qssLevel g h γ σ))⁻¹
      (g (γ / σ)) := by
    refine HasDerivAt.of_local_left_inverse (f := h) (continuousAt_invFunOn hanti hA4) ?_ hh' ?_
    · exact ((hh.contDiffAt (Ici_mem_nhds hJ)).differentiableAt one_ne_zero).hasDerivAt
    · filter_upwards [isOpen_interior.mem_nhds hA4] with y hy
      exact Function.invFunOn_eq (interior_subset hy)
  have hgσ : HasDerivAt (fun σ => g (γ / σ)) (deriv g (γ / σ) * (-(γ / σ ^ 2))) σ := by
    have h1 : HasDerivAt (fun σ : ℝ => γ / σ) (-(γ / σ ^ 2)) σ := by
      have := (hasDerivAt_inv hσ.ne').const_mul γ
      convert this using 1
      · ext x; simp [div_eq_mul_inv]
      · field_simp
    exact ((hg.differentiable one_ne_zero) _).hasDerivAt.comp σ h1
  exact hinv.comp σ hgσ

/-! ### Uniform estimates near the quasi-steady states -/

/-- A function continuous on an open set `t` and positive on a compact set `s ⊆ t` is bounded
below by a positive constant on a closed neighbourhood of `s` inside `t`. -/
private lemma exists_pos_on_cthickening {f : ℝ → ℝ} {s t : Set ℝ} (hs : IsCompact s)
    (ht : IsOpen t) (hst : s ⊆ t) (hf : ContinuousOn f t) (hpos : ∀ x ∈ s, 0 < f x) :
    ∃ m > 0, ∃ ρ > 0, Metric.cthickening ρ s ⊆ t ∧ ∀ x ∈ Metric.cthickening ρ s, m ≤ f x := by
  rcases s.eq_empty_or_nonempty with hse | hne
  · exact ⟨1, one_pos, 1, one_pos, by simp [hse], by simp [hse]⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hs.exists_isMinOn hne (hf.mono hst)
  have hm₀ : 0 < f x₀ := hpos x₀ hx₀
  have hU : IsOpen (t ∩ f ⁻¹' Ioi (f x₀ / 2)) := hf.isOpen_inter_preimage ht isOpen_Ioi
  have hsU : s ⊆ t ∩ f ⁻¹' Ioi (f x₀ / 2) := fun x hx => ⟨hst hx, by
    have := isMinOn_iff.1 hmin x hx
    rw [mem_preimage, mem_Ioi]
    linarith⟩
  obtain ⟨ρ, hρ, hρU⟩ := hs.exists_cthickening_subset_open hU hsU
  exact ⟨f x₀ / 2, half_pos hm₀, ρ, hρ, fun x hx => (hρU hx).1, fun x hx => (hρU hx).2.le⟩

/-- Mean-value bounds: if `f` is differentiable on `[x - ρ, x + ρ]` with `m ≤ f'` and `|f'| ≤ M`
there, then for `|b| ≤ ρ`, `m b² ≤ b (f (x + b) - f x)` and `|f (x + b) - f x| ≤ M |b|`. -/
private lemma mvt_bounds {f : ℝ → ℝ} {x ρ m M : ℝ}
    (hd : ∀ y ∈ Icc (x - ρ) (x + ρ), HasDerivAt f (deriv f y) y)
    (hm : ∀ y ∈ Icc (x - ρ) (x + ρ), m ≤ deriv f y)
    (hM : ∀ y ∈ Icc (x - ρ) (x + ρ), |deriv f y| ≤ M) {b : ℝ} (hb : |b| ≤ ρ) :
    m * b ^ 2 ≤ b * (f (x + b) - f x) ∧ |f (x + b) - f x| ≤ M * |b| := by
  have hD : Convex ℝ (Icc (x - ρ) (x + ρ)) := convex_Icc (x - ρ) (x + ρ)
  have hρ : 0 ≤ ρ := (abs_nonneg b).trans hb
  have hx : x ∈ Icc (x - ρ) (x + ρ) := ⟨by linarith, by linarith⟩
  have hxb : x + b ∈ Icc (x - ρ) (x + ρ) :=
    ⟨by linarith [neg_abs_le b], by linarith [le_abs_self b]⟩
  have hle := hD.mul_sub_le_image_sub_of_le_deriv
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => hm y (interior_subset hy))
  refine ⟨?_, ?_⟩
  · rcases le_total 0 b with hb0 | hb0
    · have h1 := hle x hx (x + b) hxb (by linarith)
      rw [add_sub_cancel_left] at h1
      nlinarith
    · have h1 := hle (x + b) hxb x hx (by linarith)
      rw [sub_add_cancel_left] at h1
      nlinarith
  · have := hD.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := deriv f)
      (fun y hy => (hd y hy).hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact hM y hy) hx hxb
    simpa [Real.norm_eq_abs] using this

/-- Uniform constants for the quasi-steady states on an interval `[σlo, σhi]` of `cs`. -/
private structure QssRegion (g h : ℝ → ℝ) (γ u σlo σhi ρ mg Mg mh Mh ML L0 : ℝ) : Prop where
  pos : 0 < σlo
  le : σlo ≤ σhi
  ρpos : 0 < ρ
  ρle : ρ ≤ 1 / 2
  mgpos : 0 < mg
  mhpos : 0 < mh
  A4 : ∀ σ ∈ Icc σlo σhi, g (γ / σ) ∈ interior (h '' Ici 0)
  levelPos : ∀ σ ∈ Icc σlo σhi, 0 < qssLevel g h γ σ
  levelEq : ∀ σ ∈ Icc σlo σhi, h (qssLevel g h γ σ) = g (γ / σ)
  logDeriv : ∀ σ ∈ Icc σlo σhi,
    ∃ L', HasDerivAt (fun σ => log (qssLevel g h γ σ / u)) L' σ ∧ |L'| ≤ ML
  logBound : ∀ σ ∈ Icc σlo σhi, |log (qssLevel g h γ σ / u)| ≤ L0
  gDeriv : ∀ σ ∈ Icc σlo σhi, |deriv g (γ / σ)| ≤ Mg
  gBound : ∀ σ ∈ Icc σlo σhi, ∀ b, |b| ≤ ρ →
    mg * b ^ 2 ≤ b * (g (γ / σ + b) - g (γ / σ)) ∧ |g (γ / σ + b) - g (γ / σ)| ≤ Mg * |b|
  hBound : ∀ σ ∈ Icc σlo σhi, ∀ a, |a| ≤ ρ →
    mh * a ^ 2 ≤ a * (h (qssLevel g h γ σ) - h (qssLevel g h γ σ * exp a)) ∧
      |h (qssLevel g h γ σ) - h (qssLevel g h γ σ * exp a)| ≤ Mh * |a|

/-- For `g` `C¹`, `h` `C¹` and strictly decreasing on `[0, ∞)`, `u, c > 0` and `T ≥ 0`: along a
path `σ̄ = c S̄`, with `S̄` continuous and positive on `[0, T]`, at which (A4) and the derivative
conditions hold, the quasi-steady states have uniform constants on an interval containing the
path with a margin `δ > 0`. -/
private lemma exists_qssRegion (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hanti : StrictAntiOn h (Ici 0)) (hu : 0 < u) {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T)
    {Sbar : ℝ → ℝ}
    (hcont : ContinuousOn Sbar (Icc 0 T)) (hpos : ∀ τ ∈ Icc 0 T, 0 < Sbar τ)
    (hA4 : ∀ τ ∈ Icc 0 T, g (γ / (c * Sbar τ)) ∈ interior (h '' Ici 0))
    (hg' : ∀ τ ∈ Icc 0 T, 0 < deriv g (γ / (c * Sbar τ)))
    (hh' : ∀ τ ∈ Icc 0 T, deriv h (qssLevel g h γ (c * Sbar τ)) < 0) :
    ∃ σlo σhi δ ρ mg Mg mh Mh ML L0 : ℝ, 0 < δ ∧
      QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0 ∧
      ∀ τ ∈ Icc 0 T, c * Sbar τ ∈ Icc (σlo + δ) (σhi - δ) := by
  set σb : ℝ → ℝ := fun τ => c * Sbar τ with hσb
  have hσc : ContinuousOn σb (Icc 0 T) := continuousOn_const.mul hcont
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨τm, hτm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hT0⟩ hσc
  obtain ⟨τM, hτM, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hT0⟩ hσc
  set σm := σb τm
  set σM := σb τM
  have hmM : σm ≤ σM := isMinOn_iff.1 hmin τM hτM
  have hattain : ∀ σ ∈ Icc σm σM, ∃ τ ∈ Icc 0 T, σb τ = σ := by
    intro σ hσ
    have hsub : uIcc τm τM ⊆ Icc 0 T := uIcc_subset_Icc hτm hτM
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_uIcc (hσc.mono hsub) (Icc_subset_uIcc hσ)
    exact ⟨τ, hsub hτ, hτe⟩
  -- the good set is open
  have hdg : Continuous (deriv g) := hg.continuous_deriv_one
  have hdh : ContinuousOn (deriv h) (Ioi 0) :=
    (hh.mono Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  set U := {σ : ℝ | 0 < σ ∧ g (γ / σ) ∈ interior (h '' Ici 0) ∧ 0 < deriv g (γ / σ) ∧
    deriv h (qssLevel g h γ σ) < 0}
  have hUopen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro σ₀ ⟨h0, hA, hg0, hh0⟩
    have hdiv : ContinuousAt (fun σ : ℝ => γ / σ) σ₀ :=
      continuousAt_const.div continuousAt_id h0.ne'
    have hc1 : ContinuousAt (fun σ => g (γ / σ)) σ₀ :=
      ContinuousAt.comp (g := g) (f := fun σ => γ / σ) hg.continuous.continuousAt hdiv
    have hc2 : ContinuousAt (fun σ => deriv g (γ / σ)) σ₀ :=
      ContinuousAt.comp (g := deriv g) (f := fun σ => γ / σ) hdg.continuousAt hdiv
    have hcJ : ContinuousAt (qssLevel g h γ) σ₀ :=
      ContinuousAt.comp (g := Function.invFunOn h (Ici 0)) (f := fun σ => g (γ / σ))
        (continuousAt_invFunOn hanti hA) hc1
    have hJ0 : 0 < qssLevel g h γ σ₀ := (invFunOn_spec hanti hA).1
    have hc3 : ContinuousAt (fun σ => deriv h (qssLevel g h γ σ)) σ₀ :=
      (hdh.continuousAt (Ioi_mem_nhds hJ0)).comp hcJ
    filter_upwards [Ioi_mem_nhds h0, hc1.preimage_mem_nhds (isOpen_interior.mem_nhds hA),
      hc2.eventually (lt_mem_nhds hg0), hc3.eventually (gt_mem_nhds hh0)] with σ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hIccU : Icc σm σM ⊆ U := by
    intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := hattain σ hσ
    exact ⟨mul_pos hc (hpos τ hτ), hA4 τ hτ, hg' τ hτ, hh' τ hτ⟩
  obtain ⟨δ, hδ, hδU⟩ := isCompact_Icc.exists_cthickening_subset_open hUopen hIccU
  set σlo := σm - δ
  set σhi := σM + δ
  have hKU : Icc σlo σhi ⊆ U := by
    intro x hx
    apply hδU
    refine Metric.mem_cthickening_of_dist_le x (max σm (min x σM)) δ _
      ⟨le_max_left _ _, max_le hmM (min_le_right _ _)⟩ ?_
    rw [Real.dist_eq]
    rcases le_total x σm with h1 | h1
    · rw [max_eq_left (le_trans (min_le_left _ _) h1), abs_of_nonpos (by linarith)]
      linarith [hx.1]
    · rcases le_total x σM with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero]; exact hδ.le
      · rw [min_eq_right h2, max_eq_right hmM, abs_of_nonneg (by linarith)]
        linarith [hx.2]
  have hlo : 0 < σlo := (hKU ⟨le_rfl, by linarith⟩).1
  have hKpos : ∀ σ ∈ Icc σlo σhi, 0 < σ := fun σ hσ => (hKU hσ).1
  -- the quasi-steady level on `K`
  have hJspec : ∀ σ ∈ Icc σlo σhi, 0 < qssLevel g h γ σ ∧ h (qssLevel g h γ σ) = g (γ / σ) :=
    fun σ hσ => invFunOn_spec hanti (hKU hσ).2.1
  have hJcont : ContinuousOn (qssLevel g h γ) (Icc σlo σhi) := by
    intro σ hσ
    have hdiv : ContinuousAt (fun σ : ℝ => γ / σ) σ :=
      continuousAt_const.div continuousAt_id (hKpos σ hσ).ne'
    exact (ContinuousAt.comp (g := Function.invFunOn h (Ici 0)) (f := fun σ => g (γ / σ))
      (continuousAt_invFunOn hanti (hKU hσ).2.1)
      (ContinuousAt.comp (g := g) (f := fun σ => γ / σ) hg.continuous.continuousAt
        hdiv)).continuousWithinAt
  have hKne : (Icc σlo σhi).Nonempty := ⟨σlo, le_rfl, by linarith⟩
  set JK := qssLevel g h γ '' Icc σlo σhi
  have hJK : IsCompact JK := isCompact_Icc.image_of_continuousOn hJcont
  have hJKpos : JK ⊆ Ioi 0 := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact (hJspec σ hσ).1
  obtain ⟨σ₁, hσ₁, hJmin⟩ := isCompact_Icc.exists_isMinOn hKne hJcont
  obtain ⟨σ₂, hσ₂, hJmax⟩ := isCompact_Icc.exists_isMaxOn hKne hJcont
  set Jlo := qssLevel g h γ σ₁
  set Jhi := qssLevel g h γ σ₂
  have hJlo : 0 < Jlo := (hJspec σ₁ hσ₁).1
  have hJhi : 0 < Jhi := (hJspec σ₂ hσ₂).1
  have hJbounds : ∀ σ ∈ Icc σlo σhi, Jlo ≤ qssLevel g h γ σ ∧ qssLevel g h γ σ ≤ Jhi :=
    fun σ hσ => ⟨isMinOn_iff.1 hJmin σ hσ, isMaxOn_iff.1 hJmax σ hσ⟩
  -- bound on `log (J / u)`
  have hLcont : ContinuousOn (fun σ => log (qssLevel g h γ σ / u)) (Icc σlo σhi) := by
    intro σ hσ
    exact ((hJcont σ hσ).div_const u).log (div_pos (hJspec σ hσ).1 hu).ne'
  obtain ⟨L0, hL0⟩ := isCompact_Icc.exists_bound_of_continuousOn hLcont
  -- bounds on `g'`
  set GK := (fun σ : ℝ => γ / σ) '' Icc σlo σhi
  have hGK : IsCompact GK := isCompact_Icc.image_of_continuousOn
    (continuousOn_const.div continuousOn_id fun σ hσ => (hKpos σ hσ).ne')
  obtain ⟨mg, hmg, ρg, hρg, -, hgm⟩ := exists_pos_on_cthickening hGK isOpen_univ (subset_univ _)
    hdg.continuousOn (by rintro _ ⟨σ, hσ, rfl⟩; exact (hKU hσ).2.2.1)
  obtain ⟨Mg, hMg⟩ := (hGK.cthickening (r := ρg)).exists_bound_of_continuousOn hdg.continuousOn
  -- bounds on `h'`
  obtain ⟨mh', hmh', ρh, hρh, hρhsub, hhm⟩ := exists_pos_on_cthickening (f := fun x => -deriv h x)
    hJK isOpen_Ioi hJKpos hdh.neg (by rintro _ ⟨σ, hσ, rfl⟩; simpa using (hKU hσ).2.2.2)
  obtain ⟨Mh', hMh'⟩ := (hJK.cthickening (r := ρh)).exists_bound_of_continuousOn
    (hdh.mono hρhsub)
  set ρ := min (1 / 2) (min ρg (ρh / (2 * Jhi)))
  have hρpos : 0 < ρ := lt_min (by norm_num) (lt_min hρg (by positivity))
  have hρle : ρ ≤ 1 / 2 := min_le_left _ _
  have hρg' : ρ ≤ ρg := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρh' : ρ ≤ ρh / (2 * Jhi) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hGsub : ∀ σ ∈ Icc σlo σhi, γ / σ ∈ Metric.cthickening ρg GK := fun σ hσ =>
    Metric.self_subset_cthickening _ ⟨σ, hσ, rfl⟩
  have hJsub : ∀ σ ∈ Icc σlo σhi, qssLevel g h γ σ ∈ Metric.cthickening ρh JK := fun σ hσ =>
    Metric.self_subset_cthickening _ ⟨σ, hσ, rfl⟩
  have he1 : exp (1 / 2 : ℝ) ≤ 2 := by
    have := add_one_le_exp (-(1 / 2 : ℝ))
    have hm : exp (1 / 2 : ℝ) * exp (-(1 / 2)) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (1 / 2 : ℝ), exp_pos (-(1 / 2 : ℝ))]
  have he2 : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
  refine ⟨σlo, σhi, δ, ρ, mg, Mg, mh' * Jlo / 2, Mh' * Jhi * 2,
    (1 / mh') * Mg * (|γ| / σlo ^ 2) / Jlo, L0, hδ, ⟨hlo, by linarith, hρpos, hρle, hmg,
    by positivity,
    fun σ hσ => (hKU hσ).2.1, fun σ hσ => (hJspec σ hσ).1, fun σ hσ => (hJspec σ hσ).2,
    ?_, fun σ hσ => by simpa [Real.norm_eq_abs] using hL0 σ hσ,
    fun σ hσ => by simpa [Real.norm_eq_abs] using hMg _ (hGsub σ hσ), ?_, ?_⟩, ?_⟩
  · -- the logarithmic derivative of the quasi-steady level
    intro σ hσ
    have hσ0 := hKpos σ hσ
    obtain ⟨hJ0, -⟩ := hJspec σ hσ
    have hdh0 : deriv h (qssLevel g h γ σ) < 0 := (hKU hσ).2.2.2
    have hd := hasDerivAt_qssLevel hg hh hanti hσ0 (hKU hσ).2.1 hdh0.ne
    refine ⟨_, (hd.div_const u).log (div_pos hJ0 hu).ne', ?_⟩
    have hmhJ : mh' ≤ |deriv h (qssLevel g h γ σ)| := by
      have := hhm _ (hJsub σ hσ)
      rw [abs_of_neg hdh0]
      exact this
    have hgσ : |deriv g (γ / σ)| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg _ (hGsub σ hσ)
    have hσ2 : |γ / σ ^ 2| ≤ |γ| / σlo ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < σ ^ 2)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (pow_le_pow_left₀ hlo.le hσ.1 2)
    have hJlo' : Jlo ≤ qssLevel g h γ σ := (hJbounds σ hσ).1
    rw [show (deriv h (qssLevel g h γ σ))⁻¹ * (deriv g (γ / σ) * -(γ / σ ^ 2)) / u /
        (qssLevel g h γ σ / u) = (deriv h (qssLevel g h γ σ))⁻¹ * (deriv g (γ / σ) *
          -(γ / σ ^ 2)) / qssLevel g h γ σ by field_simp]
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos hJ0]
    have h1 : |deriv h (qssLevel g h γ σ)|⁻¹ ≤ 1 / mh' := by
      rw [one_div]; exact inv_anti₀ hmh' hmhJ
    have h2 : |deriv h (qssLevel g h γ σ)|⁻¹ * (|deriv g (γ / σ)| * |γ / σ ^ 2|) ≤
        1 / mh' * (Mg * (|γ| / σlo ^ 2)) :=
      mul_le_mul h1 (mul_le_mul hgσ hσ2 (abs_nonneg _) ((abs_nonneg _).trans hgσ))
        (by positivity) (by positivity)
    calc |deriv h (qssLevel g h γ σ)|⁻¹ * (|deriv g (γ / σ)| * |γ / σ ^ 2|) /
          qssLevel g h γ σ ≤ 1 / mh' * (Mg * (|γ| / σlo ^ 2)) / qssLevel g h γ σ :=
          div_le_div_of_nonneg_right h2 hJ0.le
      _ ≤ 1 / mh' * (Mg * (|γ| / σlo ^ 2)) / Jlo :=
          div_le_div_of_nonneg_left (by
            have : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg _ (hGsub σ hσ))
            positivity) hJlo hJlo'
      _ = 1 / mh' * Mg * (|γ| / σlo ^ 2) / Jlo := by ring
  · -- the bounds on `g`
    intro σ hσ b hb
    refine mvt_bounds (fun y _ => ((hg.differentiable one_ne_zero) y).hasDerivAt) ?_ ?_ hb
    · intro y hy
      refine hgm y (Metric.mem_cthickening_of_dist_le y (γ / σ) ρg GK ⟨σ, hσ, rfl⟩ ?_)
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hy.1, hy.2]
    · intro y hy
      have := hMg y (Metric.mem_cthickening_of_dist_le y (γ / σ) ρg GK ⟨σ, hσ, rfl⟩ (by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [hy.1, hy.2]))
      simpa [Real.norm_eq_abs] using this
  · -- the bounds on `h`
    intro σ hσ a ha
    obtain ⟨hJ0, -⟩ := hJspec σ hσ
    set J := qssLevel g h γ σ
    have hJb := hJbounds σ hσ
    -- `J e^y` stays in the neighbourhood of `J(K)` for `|y| ≤ ρ`
    have hnear : ∀ y ∈ Icc (0 - ρ) (0 + ρ), J * exp y ∈ Metric.cthickening ρh JK := by
      intro y hy
      have hy' : |y| ≤ ρ := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      refine Metric.mem_cthickening_of_dist_le _ J ρh JK ⟨σ, hσ, rfl⟩ ?_
      rw [Real.dist_eq, show J * exp y - J = J * (exp y - 1) by ring, abs_mul,
        abs_of_pos hJ0]
      have h1 := Real.abs_exp_sub_one_le (hy'.trans (hρle.trans (by norm_num)))
      have h2 : 2 * |y| * J ≤ 2 * ρ * Jhi := by
        have := mul_le_mul hy' hJb.2 hJ0.le hρpos.le
        nlinarith
      have h3 : 2 * ρ * Jhi ≤ ρh := by
        have := mul_le_mul_of_nonneg_left hρh' (by positivity : (0 : ℝ) ≤ 2 * Jhi)
        rw [mul_div_cancel₀ _ (by positivity : (2 * Jhi) ≠ 0)] at this
        linarith
      nlinarith [abs_nonneg (exp y - 1)]
    have hdf : ∀ y ∈ Icc (0 - ρ) (0 + ρ), HasDerivAt (fun r => -h (J * exp r))
        (-(deriv h (J * exp y) * (J * exp y))) y := by
      intro y hy
      have hpos' : 0 < J * exp y := by positivity
      have hdh' : HasDerivAt h (deriv h (J * exp y)) (J * exp y) :=
        ((hh.contDiffAt (Ici_mem_nhds hpos')).differentiableAt one_ne_zero).hasDerivAt
      have hexp : HasDerivAt (fun r => J * exp r) (J * exp y) y := by
        simpa using (hasDerivAt_exp y).const_mul J
      exact (hdh'.comp y hexp).neg
    have key := mvt_bounds (f := fun r => -h (J * exp r)) (x := 0) (ρ := ρ)
      (m := mh' * Jlo / 2) (M := Mh' * Jhi * 2)
      (fun y hy => by rw [(hdf y hy).deriv]; exact hdf y hy) ?_ ?_ ha
    · simp only [zero_add, exp_zero, mul_one] at key
      constructor
      · linarith [key.1]
      · rw [show h J - h (J * exp a) = -h (J * exp a) - -h J by ring]
        exact key.2
    · intro y hy
      rw [(hdf y hy).deriv]
      have h1 : mh' ≤ -deriv h (J * exp y) := hhm _ (hnear y hy)
      have hy' : |y| ≤ 1 / 2 := (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans hρle
      have h2 : Jlo / 2 ≤ J * exp y := by
        have : exp (-(1 / 2)) ≤ exp y := exp_le_exp.2 (by linarith [neg_abs_le y])
        nlinarith [hJb.1]
      nlinarith
    · intro y hy
      rw [(hdf y hy).deriv, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < J * exp y)]
      have h1 : |deriv h (J * exp y)| ≤ Mh' := by
        simpa [Real.norm_eq_abs] using hMh' _ (hnear y hy)
      have hy' : |y| ≤ 1 / 2 := (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans hρle
      have h2 : J * exp y ≤ Jhi * 2 := by
        have : exp y ≤ exp (1 / 2) := exp_le_exp.2 (by linarith [le_abs_self y])
        nlinarith [hJb.2, exp_pos y]
      have hMh0 : 0 ≤ Mh' := (abs_nonneg _).trans h1
      calc |deriv h (J * exp y)| * (J * exp y) ≤ Mh' * (Jhi * 2) :=
            mul_le_mul h1 h2 (by positivity) hMh0
        _ = Mh' * Jhi * 2 := by ring
  · intro τ hτ
    have h1 : σm ≤ σb τ := isMinOn_iff.1 hmin τ hτ
    have h2 : σb τ ≤ σM := isMaxOn_iff.1 hmax τ hτ
    exact ⟨by simp only [σlo]; linarith, by simp only [σhi]; linarith⟩

/-! ### The local Lyapunov function -/

/-- `V(σ, p, β) = Φ(p) + σ / (2 α) b² + η a b` in the coordinates `(p, β) = (log I, β)`, with
`Φ` at level `g(γ / σ)` and base point `L = log (J(σ) / u)`, `a = p - L` and `b = β - γ / σ`. -/
private noncomputable def lyapV (g h : ℝ → ℝ) (γ α u η σ p β : ℝ) : ℝ :=
  lyapPhi h u (g (γ / σ)) (log (qssLevel g h γ σ / u)) p + σ / (2 * α) * (β - γ / σ) ^ 2 +
    η * (p - log (qssLevel g h γ σ / u)) * (β - γ / σ)

/-- For `g` `C¹`, `h` `C¹` on `[0, ∞)` and `u > 0`, the derivative of `V` along a curve
`(σ, p, β)`, at a time where `σ ≠ 0` and `L = log (J(σ) / u)` is differentiable at `σ`. -/
private lemma hasDerivWithinAt_lyapV (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hu : 0 < u) {η : ℝ} {σf pf βf : ℝ → ℝ} {σ' p' β' L' τ : ℝ} {s : Set ℝ}
    (hσ : HasDerivWithinAt σf σ' s τ) (hp : HasDerivWithinAt pf p' s τ)
    (hβ : HasDerivWithinAt βf β' s τ) (hσ0 : σf τ ≠ 0)
    (hL : HasDerivAt (fun σ => log (qssLevel g h γ σ / u)) L' (σf τ)) :
    HasDerivWithinAt (fun τ => lyapV g h γ α u η (σf τ) (pf τ) (βf τ))
      (deriv g (γ / σf τ) * (-(γ * σ') / σf τ ^ 2) *
          (pf τ - log (qssLevel g h γ (σf τ) / u)) +
        g (γ / σf τ) * (p' - L' * σ') - h (u * exp (pf τ)) * p' +
        h (u * exp (log (qssLevel g h γ (σf τ) / u))) * (L' * σ') +
        (σ' / (2 * α) * (βf τ - γ / σf τ) ^ 2 +
          σf τ / (2 * α) * (2 * (βf τ - γ / σf τ) * (β' + γ * σ' / σf τ ^ 2))) +
        η * ((p' - L' * σ') * (βf τ - γ / σf τ) +
          (pf τ - log (qssLevel g h γ (σf τ) / u)) * (β' + γ * σ' / σf τ ^ 2))) s τ := by
  have hdiv : HasDerivWithinAt (fun τ => γ / σf τ) (-(γ * σ') / σf τ ^ 2) s τ := by
    have := (hasDerivWithinAt_const τ s γ).div hσ hσ0
    convert this using 1
    ring
  have hgd : HasDerivWithinAt (fun τ => g (γ / σf τ))
      (deriv g (γ / σf τ) * (-(γ * σ') / σf τ ^ 2)) s τ :=
    ((hg.differentiable one_ne_zero) _).hasDerivAt.comp_hasDerivWithinAt τ hdiv
  have hLσ : HasDerivWithinAt (fun τ => log (qssLevel g h γ (σf τ) / u)) (L' * σ') s τ :=
    hL.comp_hasDerivWithinAt τ hσ
  have ha : HasDerivWithinAt (fun τ => pf τ - log (qssLevel g h γ (σf τ) / u))
      (p' - L' * σ') s τ := hp.sub hLσ
  have hb : HasDerivWithinAt (fun τ => βf τ - γ / σf τ) (β' + γ * σ' / σf τ ^ 2) s τ := by
    convert hβ.sub hdiv using 1
    ring
  have hF1 : HasDerivWithinAt (fun τ => primH h u (pf τ)) (h (u * exp (pf τ)) * p') s τ :=
    (hasDerivAt_primH hh hu.le (pf τ)).comp_hasDerivWithinAt τ hp
  have hF2 : HasDerivWithinAt (fun τ => primH h u (log (qssLevel g h γ (σf τ) / u)))
      (h (u * exp (log (qssLevel g h γ (σf τ) / u))) * (L' * σ')) s τ :=
    (hasDerivAt_primH hh hu.le _).comp_hasDerivWithinAt τ hLσ
  have hq : HasDerivWithinAt (fun τ => σf τ / (2 * α) * (βf τ - γ / σf τ) ^ 2)
      (σ' / (2 * α) * (βf τ - γ / σf τ) ^ 2 +
        σf τ / (2 * α) * (2 * (βf τ - γ / σf τ) * (β' + γ * σ' / σf τ ^ 2))) s τ := by
    have := (hσ.div_const (2 * α)).mul (hb.pow 2)
    convert this using 1
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    ring
  have hc : HasDerivWithinAt (fun τ => η * (pf τ - log (qssLevel g h γ (σf τ) / u)) *
      (βf τ - γ / σf τ)) (η * ((p' - L' * σ') * (βf τ - γ / σf τ) +
        (pf τ - log (qssLevel g h γ (σf τ) / u)) * (β' + γ * σ' / σf τ ^ 2))) s τ := by
    have := (ha.const_mul η).mul hb
    convert this using 1
    ring
  exact (((hgd.mul ha).sub hF1).add hF2).add hq |>.add hc

/-- If `ψ(0) = 0`, `ψ' = φ`, and `m r² ≤ r φ(r)`, `|φ(r)| ≤ M |r|` for `|r| ≤ ρ`, then
`m a² / 2 ≤ ψ(a) ≤ M a² / 2` for `|a| ≤ ρ`. -/
private lemma quadratic_bounds_of_deriv {ψ φ : ℝ → ℝ} {ρ m M : ℝ}
    (hd : ∀ r, HasDerivAt ψ (φ r) r) (h0 : ψ 0 = 0)
    (hφ : ∀ r, |r| ≤ ρ → m * r ^ 2 ≤ r * φ r ∧ |φ r| ≤ M * |r|) {a : ℝ} (ha : |a| ≤ ρ) :
    m / 2 * a ^ 2 ≤ ψ a ∧ ψ a ≤ M / 2 * a ^ 2 := by
  have hG : ∀ r, HasDerivAt (fun r => ψ r - m / 2 * r ^ 2) (φ r - m * r) r := by
    intro r
    have := (hd r).sub ((hasDerivAt_pow 2 r).const_mul (m / 2))
    convert this using 1
    simp; ring
  have hH : ∀ r, HasDerivAt (fun r => M / 2 * r ^ 2 - ψ r) (M * r - φ r) r := by
    intro r
    have := ((hasDerivAt_pow 2 r).const_mul (M / 2)).sub (hd r)
    convert this using 1
    simp; ring
  have hGc : Continuous fun r => ψ r - m / 2 * r ^ 2 :=
    continuous_iff_continuousAt.2 fun r => (hG r).continuousAt
  have hHc : Continuous fun r => M / 2 * r ^ 2 - ψ r :=
    continuous_iff_continuousAt.2 fun r => (hH r).continuousAt
  rcases le_total 0 a with ha0 | ha0
  · have hmono : ∀ r ∈ interior (Icc 0 a), |r| ≤ ρ ∧ 0 < r := by
      intro r hr
      rw [interior_Icc] at hr
      exact ⟨by rw [abs_of_pos hr.1]; linarith [hr.2, le_abs_self a], hr.1⟩
    have h1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hGc.continuousOn
      (fun r _ => (hG r).differentiableAt.differentiableWithinAt) (fun r hr => by
        rw [(hG r).deriv]
        obtain ⟨hr1, hr2⟩ := hmono r hr
        have := (hφ r hr1).1
        have : m * r ≤ φ r := by nlinarith
        linarith) (left_mem_Icc.2 ha0) (right_mem_Icc.2 ha0) ha0
    have h2 := monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hHc.continuousOn
      (fun r _ => (hH r).differentiableAt.differentiableWithinAt) (fun r hr => by
        rw [(hH r).deriv]
        obtain ⟨hr1, hr2⟩ := hmono r hr
        have := (hφ r hr1).2
        rw [abs_of_pos hr2] at this
        linarith [le_abs_self (φ r)]) (left_mem_Icc.2 ha0) (right_mem_Icc.2 ha0) ha0
    simp only [h0] at h1 h2
    constructor <;> linarith
  · have hmono : ∀ r ∈ interior (Icc a 0), |r| ≤ ρ ∧ r < 0 := by
      intro r hr
      rw [interior_Icc] at hr
      exact ⟨by rw [abs_of_neg hr.2]; linarith [hr.1, neg_abs_le a], hr.2⟩
    have h1 := antitoneOn_of_deriv_nonpos (convex_Icc a 0) hGc.continuousOn
      (fun r _ => (hG r).differentiableAt.differentiableWithinAt) (fun r hr => by
        rw [(hG r).deriv]
        obtain ⟨hr1, hr2⟩ := hmono r hr
        have := (hφ r hr1).1
        have : φ r ≤ m * r := by nlinarith
        linarith) (left_mem_Icc.2 ha0) (right_mem_Icc.2 ha0) ha0
    have h2 := antitoneOn_of_deriv_nonpos (convex_Icc a 0) hHc.continuousOn
      (fun r _ => (hH r).differentiableAt.differentiableWithinAt) (fun r hr => by
        rw [(hH r).deriv]
        obtain ⟨hr1, hr2⟩ := hmono r hr
        have := (hφ r hr1).2
        rw [abs_of_neg hr2] at this
        linarith [neg_abs_le (φ r)]) (left_mem_Icc.2 ha0) (right_mem_Icc.2 ha0) ha0
    simp only [h0] at h1 h2
    constructor <;> linarith

/-- The algebraic core of the frozen orbital derivative: for `σ ∈ [σlo, σhi]` with `σlo > 0`,
`α, mg, mh > 0`, `η ≥ 0` with `η (σhi + α Mg² / (2 mh)) ≤ σlo mg / 2`, `mg b² ≤ b Δg`,
`|Δg| ≤ Mg |b|` and `mh a² ≤ a Δh`, we have
`-σ b Δg + η σ b² - α η a (Δg + Δh) ≤ -min (σlo mg / 2) (α η mh / 2) (a² + b²)`. -/
private lemma frozen_le {σ σlo σhi α η mg Mg mh a b Δg Δh : ℝ} (hσ : σ ∈ Icc σlo σhi)
    (hlo : 0 < σlo) (hα : 0 < α) (hmg : 0 < mg) (hmh : 0 < mh) (hη : 0 ≤ η)
    (hηle : η * (σhi + α * Mg ^ 2 / (2 * mh)) ≤ σlo * mg / 2)
    (hg1 : mg * b ^ 2 ≤ b * Δg) (hg2 : |Δg| ≤ Mg * |b|) (hh1 : mh * a ^ 2 ≤ a * Δh) :
    -(σ * b * Δg) + η * σ * b ^ 2 - α * η * a * (Δg + Δh) ≤
      -(min (σlo * mg / 2) (α * η * mh / 2)) * (a ^ 2 + b ^ 2) := by
  have hσ0 : 0 < σ := lt_of_lt_of_le hlo hσ.1
  -- `a Δg ≥ -Mg |a| |b|`
  have h1 : -(Mg * |a| * |b|) ≤ a * Δg := by
    have : |a * Δg| ≤ Mg * |a| * |b| := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left hg2 (abs_nonneg a)
      linarith
    linarith [neg_abs_le (a * Δg)]
  -- AM-GM: `Mg |a| |b| ≤ (mh / 2) a² + (Mg² / (2 mh)) b²`
  have h2 : Mg * |a| * |b| ≤ mh / 2 * a ^ 2 + Mg ^ 2 / (2 * mh) * b ^ 2 := by
    have hsq : 0 ≤ (mh * |a| - Mg * |b|) ^ 2 := sq_nonneg _
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
    have : Mg * |a| * |b| * (2 * mh) ≤ mh ^ 2 * a ^ 2 + Mg ^ 2 * b ^ 2 := by nlinarith
    have hk : mh / 2 * a ^ 2 + Mg ^ 2 / (2 * mh) * b ^ 2 =
        (mh ^ 2 * a ^ 2 + Mg ^ 2 * b ^ 2) / (2 * mh) := by field_simp
    rw [hk, le_div_iff₀ (by positivity)]
    exact this
  -- the `b²` coefficient
  have h3 : η * σ + α * η * (Mg ^ 2 / (2 * mh)) ≤ σ * mg / 2 := by
    have : η * σ ≤ η * σhi := mul_le_mul_of_nonneg_left hσ.2 hη
    have hσmg : σlo * mg / 2 ≤ σ * mg / 2 := by nlinarith [hσ.1]
    have : η * (σhi + α * Mg ^ 2 / (2 * mh)) = η * σhi + α * η * (Mg ^ 2 / (2 * mh)) := by ring
    linarith
  set κ₀ := min (σlo * mg / 2) (α * η * mh / 2)
  have hκ1 : κ₀ ≤ σlo * mg / 2 := min_le_left _ _
  have hκ2 : κ₀ ≤ α * η * mh / 2 := min_le_right _ _
  have hαη : 0 ≤ α * η := mul_nonneg hα.le hη
  have hA : -(σ * b * Δg) ≤ -(σ * mg * b ^ 2) := by nlinarith
  have hB : -(α * η * a * Δh) ≤ -(α * η * mh * a ^ 2) := by nlinarith
  have hC : -(α * η * a * Δg) ≤ α * η * (mh / 2 * a ^ 2 + Mg ^ 2 / (2 * mh) * b ^ 2) := by
    have := mul_le_mul_of_nonneg_left (h1.trans' (by linarith : -(Mg * |a| * |b|) ≤
      -(Mg * |a| * |b|))) hαη
    nlinarith
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hσlo_le : σlo * mg / 2 * b ^ 2 ≤ σ * mg / 2 * b ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [hσ.1]) hb2
  nlinarith [mul_le_mul_of_nonneg_right h3 hb2, mul_le_mul_of_nonneg_right hκ1 hb2,
    mul_le_mul_of_nonneg_right hκ2 ha2]

/-- For `h` `C¹` on `[0, ∞)`, `u, α > 0`, `σ ∈ [σlo, σhi]`, `|a| ≤ ρ` and
`0 ≤ η ≤ min (mh / 2) (σlo / (2 α))`, `V` at `(L + a, γ / σ + b)` lies between
`min (mh / 2) (σlo / (2 α)) / 2 (a² + b²)` and `(Mh / 2 + σhi / (2 α) + η) (a² + b²)`. -/
private lemma lyapV_bounds (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu : 0 < u) (hα : 0 < α)
    {σlo σhi ρ mg Mg mh Mh ML L0 η : ℝ} (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0)
    (hη0 : 0 ≤ η) (hη : η ≤ min (mh / 2) (σlo / (2 * α))) {σ : ℝ} (hσ : σ ∈ Icc σlo σhi)
    {a b : ℝ} (ha : |a| ≤ ρ) :
    min (mh / 2) (σlo / (2 * α)) / 2 * (a ^ 2 + b ^ 2) ≤
      lyapV g h γ α u η σ (log (qssLevel g h γ σ / u) + a) (γ / σ + b) ∧
    lyapV g h γ α u η σ (log (qssLevel g h γ σ / u) + a) (γ / σ + b) ≤
      (Mh / 2 + σhi / (2 * α) + η) * (a ^ 2 + b ^ 2) := by
  have hJ := R.levelPos σ hσ
  have hJe := R.levelEq σ hσ
  have hσ0 : 0 < σ := lt_of_lt_of_le R.pos hσ.1
  set J := qssLevel g h γ σ with hJdef
  set L := log (J / u) with hLdef
  have hderiv : ∀ r, HasDerivAt (fun r => g (γ / σ) * r - primH h u (L + r) + primH h u L)
      (h J - h (J * exp r)) r := by
    intro r
    have h1 : HasDerivAt (fun r => primH h u (L + r)) (h (u * exp (L + r))) r :=
      HasDerivAt.comp_const_add L r (hasDerivAt_primH hh hu.le (L + r))
    have h2 : HasDerivAt (fun r => g (γ / σ) * r - primH h u (L + r) + primH h u L)
        (g (γ / σ) * 1 - h (u * exp (L + r))) r :=
      (((hasDerivAt_id' r).const_mul (g (γ / σ))).sub h1).add_const (primH h u L)
    convert h2 using 1
    have : u * exp (L + r) = J * exp r := by
      rw [exp_add, hLdef, exp_log (div_pos hJ hu)]
      field_simp
    rw [this, hJe]
    ring
  have hΦ := quadratic_bounds_of_deriv hderiv (by simp) (fun r hr => R.hBound σ hσ r hr) ha
  have hV : lyapV g h γ α u η σ (L + a) (γ / σ + b) =
      (g (γ / σ) * a - primH h u (L + a) + primH h u L) + σ / (2 * α) * b ^ 2 + η * a * b := by
    simp only [lyapV, lyapPhi]
    ring
  rw [hV]
  -- `Mh ≥ 0`
  have hMh : 0 ≤ Mh := by
    obtain ⟨h1a, h1b⟩ := R.hBound σ hσ ρ (by rw [abs_of_pos R.ρpos])
    rw [abs_of_pos R.ρpos] at h1b
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1b) R.ρpos.le
    have hρ2 : 0 < ρ ^ 2 := by have := R.ρpos; positivity
    nlinarith [R.mhpos]
  have hab : |η * a * b| ≤ η / 2 * (a ^ 2 + b ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hη0]
    have : 2 * (|a| * |b|) ≤ a ^ 2 + b ^ 2 := by
      nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    nlinarith
  have hm0 : min (mh / 2) (σlo / (2 * α)) ≤ mh / 2 := min_le_left _ _
  have hm1 : min (mh / 2) (σlo / (2 * α)) ≤ σlo / (2 * α) := min_le_right _ _
  have hσb : σlo / (2 * α) ≤ σ / (2 * α) := div_le_div_of_nonneg_right hσ.1 (by positivity)
  have hσb' : σ / (2 * α) ≤ σhi / (2 * α) := div_le_div_of_nonneg_right hσ.2 (by positivity)
  have ha2 := sq_nonneg a
  have hb2 := sq_nonneg b
  constructor
  · have h1 : min (mh / 2) (σlo / (2 * α)) * a ^ 2 ≤ mh / 2 * a ^ 2 :=
      mul_le_mul_of_nonneg_right hm0 ha2
    have h2 : min (mh / 2) (σlo / (2 * α)) * b ^ 2 ≤ σ / (2 * α) * b ^ 2 :=
      mul_le_mul_of_nonneg_right (hm1.trans hσb) hb2
    have h3 : η / 2 * (a ^ 2 + b ^ 2) ≤ min (mh / 2) (σlo / (2 * α)) / 2 * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [neg_abs_le (η * a * b)]
  · have h1 : σ / (2 * α) * b ^ 2 ≤ σhi / (2 * α) * b ^ 2 := mul_le_mul_of_nonneg_right hσb' hb2
    have h0 : 0 ≤ σhi / (2 * α) := div_nonneg (by linarith [R.pos, R.le]) (by positivity)
    nlinarith [le_abs_self (η * a * b), mul_nonneg hMh hb2, mul_nonneg h0 ha2,
      mul_nonneg hη0 (add_nonneg ha2 hb2)]

/-- The algebraic identity behind `V' = D / ε + A σ'`, for `σ, ε, α ≠ 0`. -/
private lemma lyapV_deriv_identity {gd gs Δg Δh σ σ' a b ε α η γ L' : ℝ} (hσ : σ ≠ 0)
    (hε : ε ≠ 0) (hα : α ≠ 0) :
    gd * (-(γ * σ') / σ ^ 2) * a + gs * (σ * b / ε - L' * σ') - (gs - Δh) * (σ * b / ε) +
        gs * (L' * σ') +
        (σ' / (2 * α) * b ^ 2 + σ / (2 * α) * (2 * b *
          (-α * (gs + Δg - (gs - Δh)) / ε + γ * σ' / σ ^ 2))) +
        η * ((σ * b / ε - L' * σ') * b + a *
          (-α * (gs + Δg - (gs - Δh)) / ε + γ * σ' / σ ^ 2)) =
      (-(σ * b * Δg) + η * σ * b ^ 2 - α * η * a * (Δg + Δh)) / ε +
        (gd * (-(γ / σ ^ 2)) * a + b ^ 2 / (2 * α) + γ * b / (α * σ) - η * L' * b +
          η * γ * a / σ ^ 2) * σ' := by
  field_simp
  ring

/-- The bound `|A| ≤ M_A (|a| + |b|)` on the `σ'`-coefficient `A` of `V'`, for `0 < σlo ≤ σ`,
`α > 0`, `η ≥ 0`, `|g'(γ / σ)| ≤ Mg`, `|L'| ≤ ML` and `|b| ≤ ρ`. -/
private lemma abs_lyapV_slope_le {gd σ σlo α η γ L' a b ρ Mg ML : ℝ} (hσlo : 0 < σlo)
    (hσ : σlo ≤ σ) (hα : 0 < α) (hη : 0 ≤ η) (hgd : |gd| ≤ Mg) (hL' : |L'| ≤ ML)
    (hb : |b| ≤ ρ) :
    |gd * (-(γ / σ ^ 2)) * a + b ^ 2 / (2 * α) + γ * b / (α * σ) - η * L' * b +
        η * γ * a / σ ^ 2| ≤
      (Mg * (|γ| / σlo ^ 2) + ρ / (2 * α) + |γ| / (α * σlo) + η * ML + η * (|γ| / σlo ^ 2)) *
        (|a| + |b|) := by
  have hσ0 : 0 < σ := lt_of_lt_of_le hσlo hσ
  have habs_a := abs_nonneg a
  have habs_b := abs_nonneg b
  have hMg : 0 ≤ Mg := (abs_nonneg _).trans hgd
  have hML : 0 ≤ ML := (abs_nonneg _).trans hL'
  have hρ : 0 ≤ ρ := habs_b.trans hb
  have hσ2 : |γ| / σ ^ 2 ≤ |γ| / σlo ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ hσlo.le hσ 2)
  have e1 : |gd * (-(γ / σ ^ 2)) * a| ≤ Mg * (|γ| / σlo ^ 2) * |a| := by
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < σ ^ 2)]
    have h0 : 0 ≤ |γ| / σ ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul hgd hσ2 h0 hMg) habs_a
  have e2 : |b ^ 2 / (2 * α)| ≤ ρ / (2 * α) * |b| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * α), abs_pow, sq,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb habs_b) (by positivity)
  have e3 : |γ * b / (α * σ)| ≤ |γ| / (α * σlo) * |b| := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < α * σ), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hσ hα.le)
  have e4 : |η * L' * b| ≤ η * ML * |b| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL' hη) habs_b
  have e5 : |η * γ * a / σ ^ 2| ≤ η * (|γ| / σlo ^ 2) * |a| := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hη,
      abs_of_pos (by positivity : (0 : ℝ) < σ ^ 2)]
    calc η * |γ| * |a| / σ ^ 2 = η * (|γ| / σ ^ 2) * |a| := by ring
      _ ≤ η * (|γ| / σlo ^ 2) * |a| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ2 hη) habs_a
  have htri : |gd * (-(γ / σ ^ 2)) * a + b ^ 2 / (2 * α) + γ * b / (α * σ) - η * L' * b +
      η * γ * a / σ ^ 2| ≤ |gd * (-(γ / σ ^ 2)) * a| + |b ^ 2 / (2 * α)| +
        |γ * b / (α * σ)| + |η * L' * b| + |η * γ * a / σ ^ 2| := by
    calc _ ≤ |gd * (-(γ / σ ^ 2)) * a + b ^ 2 / (2 * α) + γ * b / (α * σ) -
            η * L' * b| + |η * γ * a / σ ^ 2| := abs_add_le _ _
      _ ≤ |gd * (-(γ / σ ^ 2)) * a + b ^ 2 / (2 * α) + γ * b / (α * σ)| +
            |η * L' * b| + |η * γ * a / σ ^ 2| := by gcongr; exact abs_sub _ _
      _ ≤ |gd * (-(γ / σ ^ 2)) * a + b ^ 2 / (2 * α)| + |γ * b / (α * σ)| +
            |η * L' * b| + |η * γ * a / σ ^ 2| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  have c1 : 0 ≤ Mg * (|γ| / σlo ^ 2) := by positivity
  have c2 : 0 ≤ ρ / (2 * α) := by positivity
  have c3 : 0 ≤ |γ| / (α * σlo) := by positivity
  have c4 : 0 ≤ η * ML := mul_nonneg hη hML
  have c5 : 0 ≤ η * (|γ| / σlo ^ 2) := by positivity
  have k1 := mul_nonneg (add_nonneg (add_nonneg c2 c3) c4) habs_a
  have k2 := mul_nonneg (add_nonneg c1 c5) habs_b
  linarith

/-- For `g` `C¹`, `h` `C¹` on `[0, ∞)`, `u, α, c, ε > 0` and `η ≥ 0` as in `frozen_le`: along a
solution of the full model, at a time `τ ∈ [0, T]` with `S, I > 0`, `σ = c S ∈ [σlo, σhi]` and
`|a|, |b| ≤ ρ`, the function `V` has a derivative `V' ≤ -(κ₀ / ε) (a² + b²) + M_V (|a| + |b|)`
within `[0, T]`, with `κ₀ = min (σlo mg / 2) (α η mh / 2)` and the explicit constant `M_V`. -/
private lemma lyapV_deriv_le (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu : 0 < u)
    (hα : 0 < α) {c : ℝ} (hc : 0 < c) {σlo σhi ρ mg Mg mh Mh ML L0 η : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) (hη0 : 0 ≤ η)
    (hηle : η * (σhi + α * Mg ^ 2 / (2 * mh)) ≤ σlo * mg / 2)
    {ε T : ℝ} (hε : 0 < ε) {S I β : ℝ → ℝ} (hsol : IsFullSolution g h c γ α u ε T S I β)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) (hS : 0 < S τ) (hI : 0 < I τ) (hK : c * S τ ∈ Icc σlo σhi)
    (ha : |log (I τ) - log (qssLevel g h γ (c * S τ) / u)| ≤ ρ)
    (hb : |β τ - γ / (c * S τ)| ≤ ρ) :
    ∃ V', HasDerivWithinAt (fun τ => lyapV g h γ α u η (c * S τ) (log (I τ)) (β τ)) V'
        (Icc 0 T) τ ∧
      V' ≤ -(min (σlo * mg / 2) (α * η * mh / 2) / ε) *
          ((log (I τ) - log (qssLevel g h γ (c * S τ) / u)) ^ 2 + (β τ - γ / (c * S τ)) ^ 2) +
        (Mg * (|γ| / σlo ^ 2) + ρ / (2 * α) + |γ| / (α * σlo) + η * ML + η * (|γ| / σlo ^ 2)) *
          (c * σhi * (|γ| / σlo + ρ) * exp (L0 + ρ)) *
          (|log (I τ) - log (qssLevel g h γ (c * S τ) / u)| + |β τ - γ / (c * S τ)|) := by
  obtain ⟨L', hL', hL'b⟩ := R.logDeriv _ hK
  have hσ0 : 0 < c * S τ := mul_pos hc hS
  have hJ := R.levelPos _ hK
  have hJe := R.levelEq _ hK
  have hσd : HasDerivWithinAt (fun τ => c * S τ) (c * -(c * β τ * S τ * I τ)) (Icc 0 T) τ :=
    (hsol.hasDerivWithinAt_susceptible τ hτ).const_mul c
  have hpd : HasDerivWithinAt (fun τ => log (I τ)) ((c * S τ * β τ - γ) / ε) (Icc 0 T) τ := by
    have := (hsol.hasDerivWithinAt_infected τ hτ).log hI.ne'
    convert this using 1
    field_simp
  have hβd := hsol.hasDerivWithinAt_contactRate τ hτ
  have hd := hasDerivWithinAt_lyapV (α := α) (η := η) hg hh hu hσd hpd hβd hσ0.ne' hL'
  refine ⟨_, hd, ?_⟩
  set σ := c * S τ with hσdef
  set J := qssLevel g h γ σ with hJdef
  set a := log (I τ) - log (J / u) with hadef
  set b := β τ - γ / σ with hbdef
  have hβe : β τ = γ / σ + b := by rw [hbdef]; ring
  have huexpL : u * exp (log (J / u)) = J := by
    rw [exp_log (div_pos hJ hu)]; field_simp
  have huI : u * exp (log (I τ)) = J * exp a := by
    rw [hadef, exp_sub, exp_log hI, exp_log (div_pos hJ hu)]; field_simp
  have huI' : u * I τ = J * exp a := by rw [← huI, exp_log hI]
  rw [huexpL, huI, huI', hJe]
  -- the decomposition `V' = D / ε + A σ'`
  set Δg := g (γ / σ + b) - g (γ / σ) with hΔg
  set Δh := h J - h (J * exp a) with hΔh
  have hgβ : g (β τ) = g (γ / σ) + Δg := by rw [hβe, hΔg]; ring
  have hhJ : h (J * exp a) = g (γ / σ) - Δh := by rw [hΔh, hJe]; ring
  set A := deriv g (γ / σ) * (-(γ / σ ^ 2)) * a + b ^ 2 / (2 * α) + γ * b / (α * σ) -
    η * L' * b + η * γ * a / σ ^ 2 with hA
  set σ' := c * -(c * β τ * S τ * I τ) with hσ'
  have hp' : (c * S τ * β τ - γ) / ε = σ * b / ε := by
    rw [hbdef, hσdef]; field_simp
  rw [hp', hgβ, hhJ]
  rw [lyapV_deriv_identity hσ0.ne' hε.ne' hα.ne', ← hA]
  -- the frozen part
  have hfz := frozen_le hK R.pos hα R.mgpos R.mhpos hη0 hηle (R.gBound σ hK b hb).1
    (R.gBound σ hK b hb).2 (R.hBound σ hK a ha).1
  have hD : (-(σ * b * Δg) + η * σ * b ^ 2 - α * η * a * (Δg + Δh)) / ε ≤
      -(min (σlo * mg / 2) (α * η * mh / 2) / ε) * (a ^ 2 + b ^ 2) := by
    rw [div_le_iff₀ hε]
    have : -(min (σlo * mg / 2) (α * η * mh / 2) / ε) * (a ^ 2 + b ^ 2) * ε =
        -(min (σlo * mg / 2) (α * η * mh / 2)) * (a ^ 2 + b ^ 2) := by field_simp
    rw [this]
    exact hfz
  -- the slow part
  have hσlo := R.pos
  have hσ0' : 0 < σ := hσ0
  have hσge : σlo ≤ σ := hK.1
  have hσle : σ ≤ σhi := hK.2
  have habs_a := abs_nonneg a
  have habs_b := abs_nonneg b
  have hgd := R.gDeriv σ hK
  have hA_le : |A| ≤ (Mg * (|γ| / σlo ^ 2) + ρ / (2 * α) + |γ| / (α * σlo) + η * ML +
      η * (|γ| / σlo ^ 2)) * (|a| + |b|) := by
    rw [hA]
    exact abs_lyapV_slope_le hσlo hσge hα hη0 hgd hL'b hb
  have hσ'_le : |σ'| ≤ c * σhi * (|γ| / σlo + ρ) * exp (L0 + ρ) := by
    have hIe : I τ ≤ exp (L0 + ρ) := by
      have hIeq : I τ = exp (log (J / u) + a) := by
        rw [hadef, add_sub_cancel, exp_log hI]
      rw [hIeq]
      apply exp_le_exp.2
      have h1 := (le_abs_self (log (J / u))).trans (R.logBound σ hK)
      have h2 := (le_abs_self a).trans ha
      linarith
    have hβb : |β τ| ≤ |γ| / σlo + ρ := by
      rw [hβe]
      calc |γ / σ + b| ≤ |γ / σ| + |b| := abs_add_le _ _
        _ ≤ |γ| / σlo + ρ := by
          gcongr
          rw [abs_div, abs_of_pos hσ0']
          exact div_le_div_of_nonneg_left (abs_nonneg _) hσlo hσge
    rw [hσ', abs_mul, abs_neg, abs_of_pos hc]
    have : |c * β τ * S τ * I τ| = σ * |β τ| * I τ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hS, abs_of_pos hI, hσdef]
      ring
    rw [this]
    have h0 : 0 ≤ |β τ| := abs_nonneg _
    have h3 : σ * |β τ| * I τ ≤ σhi * (|γ| / σlo + ρ) * exp (L0 + ρ) :=
      mul_le_mul (mul_le_mul hσle hβb h0 (by linarith)) hIe hI.le
        (mul_nonneg (by linarith [R.pos, R.le]) (by have := R.ρpos; positivity))
    calc c * (σ * |β τ| * I τ) ≤ c * (σhi * (|γ| / σlo + ρ) * exp (L0 + ρ)) :=
          mul_le_mul_of_nonneg_left h3 hc.le
      _ = c * σhi * (|γ| / σlo + ρ) * exp (L0 + ρ) := by ring
  have hAσ : A * σ' ≤ (Mg * (|γ| / σlo ^ 2) + ρ / (2 * α) + |γ| / (α * σlo) + η * ML +
      η * (|γ| / σlo ^ 2)) * (c * σhi * (|γ| / σlo + ρ) * exp (L0 + ρ)) * (|a| + |b|) := by
    calc A * σ' ≤ |A| * |σ'| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ((Mg * (|γ| / σlo ^ 2) + ρ / (2 * α) + |γ| / (α * σlo) + η * ML +
          η * (|γ| / σlo ^ 2)) * (|a| + |b|)) * (c * σhi * (|γ| / σlo + ρ) * exp (L0 + ρ)) :=
          mul_le_mul hA_le hσ'_le (abs_nonneg _) ((abs_nonneg _).trans hA_le)
      _ = _ := by ring
  linarith

/-! ### Comparison estimates -/

/-- Grönwall's inequality with a decay rate: if `Y` has a derivative `d` within `[t₁, t₂]` at
every `t ∈ [t₁, t₂]`, with `d ≤ -λ Y(t) + G` for `t < t₂`, where `λ > 0` and `G ≥ 0`, then
`Y(t) ≤ |Y(t₁)| e^{-λ (t - t₁)} + G / λ` on `[t₁, t₂]`. -/
private lemma le_of_deriv_le_decay {Y : ℝ → ℝ} {t₁ t₂ lam G : ℝ} (hlam : 0 < lam) (hG : 0 ≤ G)
    (hY : ∀ t ∈ Icc t₁ t₂, ∃ d, HasDerivWithinAt Y d (Icc t₁ t₂) t ∧
      (t < t₂ → d ≤ -lam * Y t + G)) :
    ∀ t ∈ Icc t₁ t₂, Y t ≤ |Y t₁| * exp (-lam * (t - t₁)) + G / lam := by
  choose! Y' hY' hb using hY
  intro t ht
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := Y) (f' := Y') (δ := |Y t₁|)
    (K := -lam) (ε := G) (fun x hx => (hY' x hx).continuousWithinAt)
    (fun x hx _r hr => ((hY' x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)).liminf_right_slope_le hr)
    (le_abs_self _) (fun x hx => hb x (Ico_subset_Icc_self hx) hx.2) t ht
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.2 hlam.ne')] at key
  have h1 : G / -lam * (exp (-lam * (t - t₁)) - 1) = G / lam * (1 - exp (-lam * (t - t₁))) := by
    rw [div_neg]; ring
  have h2 : G / lam * (1 - exp (-lam * (t - t₁))) ≤ G / lam :=
    mul_le_of_le_one_right (div_nonneg hG hlam.le) (by linarith [exp_pos (-lam * (t - t₁))])
  linarith

/-- If `f` has the derivative `f'` within `[t₁, t₂]` on `[t₁, t₂]` and
`|f'| ≤ K |f| + A e^{-λ (t - t₁)} + G` on `[t₁, t₂)`, with `K, A, G ≥ 0` and `λ > 0`, then
`|f(t)| ≤ (|f(t₁)| + A / λ + G (t - t₁)) e^{K (t - t₁)}` on `[t₁, t₂]`. -/
private lemma abs_le_of_decaying_forcing {f f' : ℝ → ℝ} {t₁ t₂ K A G lam : ℝ} (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hG : 0 ≤ G) (hlam : 0 < lam)
    (hf : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt f (f' t) (Icc t₁ t₂) t)
    (hbound : ∀ t ∈ Ico t₁ t₂, |f' t| ≤ K * |f t| + A * exp (-lam * (t - t₁)) + G) :
    ∀ t ∈ Icc t₁ t₂, |f t| ≤ (|f t₁| + A / lam + G * (t - t₁)) * exp (K * (t - t₁)) := by
  intro t ht
  have hs : 0 ≤ t - t₁ := by linarith [ht.1]
  have hE : 0 < (1 + (t - t₁)) * exp (K * (t - t₁)) := by positivity
  refine le_of_forall_pos_le_add fun δ' hδ' => ?_
  set δ := δ' / ((1 + (t - t₁)) * exp (K * (t - t₁))) with hδdef
  have hδ : 0 < δ := div_pos hδ' hE
  set P : ℝ → ℝ := fun r => (|f t₁| + A / lam + δ + (G + δ) * (r - t₁)) * exp (K * (r - t₁))
  set Q : ℝ → ℝ := fun r => A / lam * exp (-lam * (r - t₁))
  have hP : ∀ x, HasDerivAt P ((G + δ) * exp (K * (x - t₁)) + K * P x) x := by
    intro x
    have h1 := (((hasDerivAt_id' x).sub_const t₁).const_mul (G + δ)).const_add
      (|f t₁| + A / lam + δ)
    have h2 := (((hasDerivAt_id' x).sub_const t₁).const_mul K).exp
    convert h1.mul h2 using 1
    simp only [P]
    ring
  have hQ : ∀ x, HasDerivAt Q (-(A * exp (-lam * (x - t₁)))) x := by
    intro x
    have := (((hasDerivAt_id' x).sub_const t₁).const_mul (-lam)).exp.const_mul (A / lam)
    convert this using 1
    field_simp
  -- `|B| ≤ P` where `B = P - Q`
  have hQle : ∀ x ∈ Icc t₁ t₂, Q x ≤ A / lam := fun x hx => by
    have : exp (-lam * (x - t₁)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hx.1])
    exact mul_le_of_le_one_right (div_nonneg hA hlam.le) this
  have hQnn : ∀ x, 0 ≤ Q x := fun x => by positivity
  have hPge : ∀ x ∈ Icc t₁ t₂, A / lam ≤ P x := fun x hx => by
    have h1 : 1 ≤ exp (K * (x - t₁)) := one_le_exp (by nlinarith [hx.1])
    have h2 : A / lam ≤ |f t₁| + A / lam + δ + (G + δ) * (x - t₁) := by
      have := abs_nonneg (f t₁); nlinarith [hx.1]
    calc A / lam ≤ |f t₁| + A / lam + δ + (G + δ) * (x - t₁) := h2
      _ ≤ _ := le_mul_of_one_le_right (by linarith [div_nonneg hA hlam.le]) h1
  have hcmp : ∀ g g' : ℝ → ℝ, (∀ t ∈ Icc t₁ t₂, HasDerivWithinAt g (g' t) (Icc t₁ t₂) t) →
      (∀ x, |g x| = |f x|) → (∀ x ∈ Ico t₁ t₂, g' x ≤ |f' x|) →
      ∀ x ∈ Icc t₁ t₂, g x ≤ P x - Q x := by
    intro g g' hg habs hg'
    refine image_le_of_deriv_right_lt_deriv_boundary' (a := t₁) (b := t₂) (f := g) (f' := g')
      (fun x hx => (hg x hx).continuousWithinAt)
      (fun x hx => (hg x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx))
      (B' := fun x => (G + δ) * exp (K * (x - t₁)) + K * P x + A * exp (-lam * (x - t₁)))
      ?_ (fun x _ => ((hP x).sub (hQ x)).continuousAt.continuousWithinAt)
      (fun x _ => by
        have := ((hP x).sub (hQ x)).hasDerivWithinAt (s := Ici x)
        convert this using 1
        ring) ?_
    · simp only [P, Q, sub_self, mul_zero, exp_zero, mul_one, add_zero]
      have := habs t₁
      linarith [le_abs_self (g t₁)]
    · intro x hx hxB
      have hx' := Ico_subset_Icc_self hx
      have h1 : |f x| ≤ P x := by
        rw [← habs x, hxB, abs_le]
        constructor
        · linarith [hQle x hx', hPge x hx', div_nonneg hA hlam.le]
        · linarith [hQnn x]
      have h2 := (hg' x hx).trans (hbound x hx)
      have h3 : 1 ≤ exp (K * (x - t₁)) := one_le_exp (by nlinarith [hx.1])
      have h4 : K * |f x| ≤ K * P x := mul_le_mul_of_nonneg_left h1 hK
      nlinarith
  have hup := hcmp f f' hf (fun _ => rfl) (fun x _ => le_abs_self _) t ht
  have hlo := hcmp (fun x => -f x) (fun x => -f' x) (fun t ht => (hf t ht).neg)
    (fun x => abs_neg _) (fun x _ => neg_le_abs _) t ht
  have hfin : |f t| ≤ P t := by
    rw [abs_le]
    constructor <;> linarith [hQnn t]
  have hPt : P t = (|f t₁| + A / lam + G * (t - t₁)) * exp (K * (t - t₁)) +
      δ * ((1 + (t - t₁)) * exp (K * (t - t₁))) := by
    simp only [P]; ring
  have hδe : δ * ((1 + (t - t₁)) * exp (K * (t - t₁))) = δ' := by
    rw [hδdef]; field_simp
  linarith

/-- The logarithm of the quasi-steady level is `ML`-Lipschitz on the region. -/
private lemma abs_log_qssLevel_sub_le {σlo σhi ρ mg Mg mh Mh ML L0 : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) {σ₁ σ₂ : ℝ} (h₁ : σ₁ ∈ Icc σlo σhi)
    (h₂ : σ₂ ∈ Icc σlo σhi) :
    |log (qssLevel g h γ σ₁ / u) - log (qssLevel g h γ σ₂ / u)| ≤ ML * |σ₁ - σ₂| := by
  have hd : ∀ σ ∈ Icc σlo σhi, HasDerivWithinAt (fun σ => log (qssLevel g h γ σ / u))
      (deriv (fun σ => log (qssLevel g h γ σ / u)) σ) (Icc σlo σhi) σ := by
    intro σ hσ
    obtain ⟨L', hL', -⟩ := R.logDeriv σ hσ
    rw [hL'.deriv]
    exact hL'.hasDerivWithinAt
  have hb : ∀ σ ∈ Icc σlo σhi, ‖deriv (fun σ => log (qssLevel g h γ σ / u)) σ‖ ≤ ML := by
    intro σ hσ
    obtain ⟨L', hL', hb⟩ := R.logDeriv σ hσ
    rw [hL'.deriv, Real.norm_eq_abs]
    exact hb
  have := (convex_Icc σlo σhi).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h₂ h₁
  simpa [Real.norm_eq_abs] using this

/-- The slow error: for `u, c > 0`, `S, S̄, I > 0`, `σ = c S` and `σ̄ = c S̄` in `[σlo, σhi]` and
`|a| ≤ ρ`, the rates `σ' = -c² β S I` and `σ̄' = -c² β_e S̄ I_e` satisfy
`|σ' - σ̄'| ≤ K₁ |σ - σ̄| + K₂ (|a| + |b|)`, with `K₁ = c e^{L0 + ρ} |γ| ML` and
`K₂ = c e^{L0 + ρ} (|γ| + σhi)`. -/
private lemma abs_slow_deriv_sub_le (hu : 0 < u) {c : ℝ} (hc : 0 < c)
    {σlo σhi ρ mg Mg mh Mh ML L0 : ℝ} (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0)
    {S Sb I β : ℝ} (hS : 0 < S) (hSb : 0 < Sb) (hI : 0 < I) (hK : c * S ∈ Icc σlo σhi)
    (hKb : c * Sb ∈ Icc σlo σhi) (ha : |log I - log (qssLevel g h γ (c * S) / u)| ≤ ρ) :
    |c * -(c * β * S * I) - c * -(c * (γ / (c * Sb)) * Sb * endemicInfected g h (c * Sb) γ u)| ≤
      c * exp (L0 + ρ) * |γ| * ML * |c * S - c * Sb| +
        c * exp (L0 + ρ) * (|γ| + σhi) * (|log I - log (qssLevel g h γ (c * S) / u)| +
          |β - γ / (c * S)|) := by
  set σ := c * S with hσ
  set σb := c * Sb with hσb
  set L := log (qssLevel g h γ σ / u) with hL
  set Lb := log (qssLevel g h γ σb / u) with hLb
  set a := log I - L with ha_def
  set b := β - γ / σ with hb_def
  have hσ0 : 0 < σ := mul_pos hc hS
  have hσb0 : 0 < σb := mul_pos hc hSb
  have hJb := R.levelPos σb hKb
  -- rewrite both rates through `e^L`
  have h1 : c * -(c * β * S * I) = -(c * ((γ + σ * b) * exp (L + a))) := by
    have hIe : I = exp (L + a) := by rw [ha_def, add_sub_cancel, exp_log hI]
    rw [← hIe, hb_def, hσ]
    field_simp
    ring
  have h2 : c * -(c * (γ / σb) * Sb * endemicInfected g h σb γ u) = -(c * (γ * exp Lb)) := by
    have : exp Lb = qssLevel g h γ σb / u := by rw [hLb, exp_log (div_pos hJb hu)]
    rw [this, hσb]
    simp only [endemicInfected, qssLevel]
    field_simp
  rw [h1, h2]
  have hL0 : |L| ≤ L0 := R.logBound σ hK
  have hLb0 : |Lb| ≤ L0 := R.logBound σb hKb
  have hLa : L + a ≤ L0 + ρ := by linarith [le_abs_self L, le_abs_self a]
  have hLb' : Lb ≤ L0 + ρ := by linarith [le_abs_self Lb, R.ρpos]
  have hexp : |exp (L + a) - exp Lb| ≤ exp (L0 + ρ) * |L + a - Lb| := by
    have := (convex_Iic (L0 + ρ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := exp)
      (f' := exp) (fun z _ => (hasDerivAt_exp z).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos z)]; exact exp_le_exp.2 hz)
      hLb' hLa
    simpa [Real.norm_eq_abs] using this
  have hLip := abs_log_qssLevel_sub_le R hK hKb
  have hexpa : exp (L + a) ≤ exp (L0 + ρ) := exp_le_exp.2 hLa
  have hEpos : 0 < exp (L0 + ρ) := exp_pos _
  have hbσ : |σ * b| ≤ σhi * |b| := by
    rw [abs_mul, abs_of_pos hσ0]
    exact mul_le_mul_of_nonneg_right hK.2 (abs_nonneg b)
  have key : -(c * ((γ + σ * b) * exp (L + a))) - -(c * (γ * exp Lb)) =
      -(c * (γ * (exp (L + a) - exp Lb) + σ * b * exp (L + a))) := by ring
  rw [key, abs_neg, abs_mul, abs_of_pos hc]
  have e1 : |γ * (exp (L + a) - exp Lb)| ≤ |γ| * (exp (L0 + ρ) * (ML * |σ - σb| + |a|)) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (hexp.trans ?_) (abs_nonneg γ)
    refine mul_le_mul_of_nonneg_left ?_ hEpos.le
    calc |L + a - Lb| = |(L - Lb) + a| := by ring_nf
      _ ≤ |L - Lb| + |a| := abs_add_le _ _
      _ ≤ ML * |σ - σb| + |a| := by linarith
  have e2 : |σ * b * exp (L + a)| ≤ σhi * |b| * exp (L0 + ρ) := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul hbσ hexpa (exp_pos _).le (by
      have := R.pos; have := R.le; exact mul_nonneg (by linarith) (abs_nonneg b))
  have htri := abs_add_le (γ * (exp (L + a) - exp Lb)) (σ * b * exp (L + a))
  have hσhi : 0 ≤ σhi := by linarith [R.pos, R.le]
  have k1 : 0 ≤ |γ| * |b| := by positivity
  have k2 : 0 ≤ σhi * |a| := mul_nonneg hσhi (abs_nonneg a)
  have hfin : |γ * (exp (L + a) - exp Lb) + σ * b * exp (L + a)| ≤
      exp (L0 + ρ) * |γ| * ML * |σ - σb| + exp (L0 + ρ) * (|γ| + σhi) * (|a| + |b|) := by
    have : |γ| * (exp (L0 + ρ) * (ML * |σ - σb| + |a|)) + σhi * |b| * exp (L0 + ρ) ≤
        exp (L0 + ρ) * |γ| * ML * |σ - σb| + exp (L0 + ρ) * (|γ| + σhi) * (|a| + |b|) := by
      have := mul_nonneg hEpos.le (add_nonneg k1 k2)
      nlinarith
    linarith
  calc c * |γ * (exp (L + a) - exp Lb) + σ * b * exp (L + a)| ≤
        c * (exp (L0 + ρ) * |γ| * ML * |σ - σb| + exp (L0 + ρ) * (|γ| + σhi) * (|a| + |b|)) :=
        mul_le_mul_of_nonneg_left hfin hc.le
    _ = _ := by ring

/-- For `X, Y ≥ 0`, from `a² + b² ≤ X e^{-λ s} + Y` to
`|a| + |b| ≤ √(2X) e^{-λ s / 2} + √(2Y)`. -/
private lemma abs_add_abs_le_of_sq {a b X Y lam s : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : a ^ 2 + b ^ 2 ≤ X * exp (-lam * s) + Y) :
    |a| + |b| ≤ √(2 * X) * exp (-(lam / 2) * s) + √(2 * Y) := by
  have h1 : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have he : exp (-(lam / 2) * s) ^ 2 = exp (-lam * s) := by
    rw [← exp_nat_mul]; ring_nf
  have h2 : 2 * (a ^ 2 + b ^ 2) ≤ (√(2 * X) * exp (-(lam / 2) * s) + √(2 * Y)) ^ 2 := by
    have hx := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * X)
    have hy := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Y)
    have hxy : 0 ≤ √(2 * X) * exp (-(lam / 2) * s) * √(2 * Y) := by positivity
    have : (√(2 * X) * exp (-(lam / 2) * s) + √(2 * Y)) ^ 2 =
        2 * X * exp (-lam * s) + 2 * Y + 2 * (√(2 * X) * exp (-(lam / 2) * s) * √(2 * Y)) := by
      rw [add_sq, mul_pow, hx, hy, he]; ring
    rw [this]
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (h1.trans h2)

/-- The upper constant of the bounds on `h` is positive. -/
private lemma QssRegion.Mh_pos {σlo σhi ρ mg Mg mh Mh ML L0 : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) : 0 < Mh := by
  obtain ⟨h1a, h1b⟩ := R.hBound σlo ⟨le_rfl, R.le⟩ ρ (by rw [abs_of_pos R.ρpos])
  rw [abs_of_pos R.ρpos] at h1b
  have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1b) R.ρpos.le
  have hρ2 : 0 < ρ ^ 2 := by have := R.ρpos; positivity
  nlinarith [R.mhpos]

/-! ### After the initial layer -/

/-- For `g`, `h`, `u`, `α`, `c` and `ε` as in `lyapV_deriv_le`, `η > 0` as in `frozen_le` and
`lyapV_bounds`, `κ₀`, `c₁`, `c₂` and `M_V` the constants of `lyapV_bounds` and `lyapV_deriv_le`,
and `λ = κ₀ / (2 ε c₂)`: if a solution of the full model with
`S, I > 0` on `[0, T]` has `σ = c S ∈ [σlo, σhi]` and `|a|, |b| ≤ ρ` on `[τ₁, t]`, where
`0 ≤ τ₁` and `t ≤ T`, then every `s ∈ [τ₁, t]` has
`a² + b² ≤ (|V(τ₁)| e^{-λ (s - τ₁)} + ε M_V² / (κ₀ λ)) / c₁`. The first term decays at the rate
`λ`, which is of order `1 / ε`, and the second term is `O(ε²)`. -/
private lemma phase2_lyap (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu : 0 < u)
    (hα : 0 < α) {c : ℝ} (hc : 0 < c) {σlo σhi ρ mg Mg mh Mh ML L0 η : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) (hη0 : 0 < η)
    (hη1 : η ≤ min (mh / 2) (σlo / (2 * α)))
    (hη2 : η * (σhi + α * Mg ^ 2 / (2 * mh)) ≤ σlo * mg / 2)
    {κ₀ c₁ c₂ MV lam : ℝ} (hκ₀ : κ₀ = min (σlo * mg / 2) (α * η * mh / 2))
    (hc₁ : c₁ = min (mh / 2) (σlo / (2 * α)) / 2) (hc₂ : c₂ = Mh / 2 + σhi / (2 * α) + η)
    (hMV : MV = (Mg * (|γ| / σlo ^ 2) + ρ / (2 * α) + |γ| / (α * σlo) + η * ML +
      η * (|γ| / σlo ^ 2)) * (c * σhi * (|γ| / σlo + ρ) * exp (L0 + ρ)))
    {T ε : ℝ} (hε : 0 < ε) (hlam : lam = κ₀ / (2 * ε * c₂))
    {S I β : ℝ → ℝ} (hsol : IsFullSolution g h c γ α u ε T S I β)
    (hpos : ∀ τ ∈ Icc 0 T, 0 < S τ ∧ 0 < I τ) {τ₁ t : ℝ} (hτ₁ : 0 ≤ τ₁) (ht : t ≤ T)
    (hW : ∀ s ∈ Icc τ₁ t, c * S s ∈ Icc σlo σhi ∧
      |log (I s) - log (qssLevel g h γ (c * S s) / u)| ≤ ρ ∧ |β s - γ / (c * S s)| ≤ ρ) :
    ∀ s ∈ Icc τ₁ t,
      (log (I s) - log (qssLevel g h γ (c * S s) / u)) ^ 2 + (β s - γ / (c * S s)) ^ 2 ≤
        (|lyapV g h γ α u η (c * S τ₁) (log (I τ₁)) (β τ₁)| * exp (-lam * (s - τ₁)) +
          ε * MV ^ 2 / κ₀ / lam) / c₁ := by
  have hsub : Icc τ₁ t ⊆ Icc 0 T := Icc_subset_Icc hτ₁ ht
  have hκ₀pos : 0 < κ₀ := by
    rw [hκ₀]
    exact lt_min (by have := R.pos; have := R.mgpos; positivity)
      (by have := R.mhpos; positivity)
  have hc₁pos : 0 < c₁ := by
    rw [hc₁]; exact half_pos (lt_min (half_pos R.mhpos) (by have := R.pos; positivity))
  have hc₂pos : 0 < c₂ := by
    rw [hc₂]
    have := R.Mh_pos
    have : 0 ≤ σhi / (2 * α) := div_nonneg (by linarith [R.pos, R.le]) (by positivity)
    linarith
  have hlampos : 0 < lam := by rw [hlam]; positivity
  set G := ε * MV ^ 2 / κ₀ with hG
  have hGnn : 0 ≤ G := by positivity
  set V₁ := lyapV g h γ α u η (c * S τ₁) (log (I τ₁)) (β τ₁) with hV₁
  have hVeq : ∀ s, lyapV g h γ α u η (c * S s) (log (I s)) (β s) =
      lyapV g h γ α u η (c * S s) (log (qssLevel g h γ (c * S s) / u) +
        (log (I s) - log (qssLevel g h γ (c * S s) / u)))
        (γ / (c * S s) + (β s - γ / (c * S s))) := by
    intro s
    rw [add_sub_cancel, add_sub_cancel]
  have hVb : ∀ s ∈ Icc τ₁ t, lyapV g h γ α u η (c * S s) (log (I s)) (β s) ≤
      |V₁| * exp (-lam * (s - τ₁)) + G / lam := by
    refine le_of_deriv_le_decay (Y := fun s => lyapV g h γ α u η (c * S s) (log (I s)) (β s))
      hlampos hGnn ?_
    intro s hs
    have hs0 := hsub hs
    obtain ⟨hS, hI⟩ := hpos s hs0
    obtain ⟨hK, ha, hb⟩ := hW s hs
    obtain ⟨V', hV', hV'le⟩ := lyapV_deriv_le hg hh hu hα hc R hη0.le hη2 hε hsol hs0 hS hI
      hK ha hb
    refine ⟨V', hV'.mono hsub, fun _ => ?_⟩
    rw [← hκ₀, ← hMV] at hV'le
    set a := log (I s) - log (qssLevel g h γ (c * S s) / u)
    set b := β s - γ / (c * S s)
    have hup := (lyapV_bounds hh hu hα R hη0.le hη1 hK (a := a) (b := b) ha).2
    rw [← hVeq s, ← hc₂] at hup
    have hs2 : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    have hamgm : MV * (|a| + |b|) ≤ κ₀ / (4 * ε) * (|a| + |b|) ^ 2 + G := by
      have key : κ₀ / (4 * ε) * (|a| + |b|) ^ 2 + G - MV * (|a| + |b|) =
          (κ₀ * (|a| + |b|) - 2 * ε * MV) ^ 2 / (4 * ε * κ₀) := by
        rw [hG]; field_simp; ring
      have : 0 ≤ (κ₀ * (|a| + |b|) - 2 * ε * MV) ^ 2 / (4 * ε * κ₀) := by positivity
      linarith
    have h1 : κ₀ / (4 * ε) * (|a| + |b|) ^ 2 ≤ κ₀ / (2 * ε) * (a ^ 2 + b ^ 2) := by
      have := mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ κ₀ / (4 * ε))
      calc κ₀ / (4 * ε) * (|a| + |b|) ^ 2 ≤ κ₀ / (4 * ε) * (2 * (a ^ 2 + b ^ 2)) := this
        _ = κ₀ / (2 * ε) * (a ^ 2 + b ^ 2) := by field_simp; ring
    have h2 : lam * lyapV g h γ α u η (c * S s) (log (I s)) (β s) ≤
        κ₀ / (2 * ε) * (a ^ 2 + b ^ 2) := by
      have := mul_le_mul_of_nonneg_left hup hlampos.le
      calc lam * lyapV g h γ α u η (c * S s) (log (I s)) (β s) ≤
            lam * (c₂ * (a ^ 2 + b ^ 2)) := this
        _ = κ₀ / (2 * ε) * (a ^ 2 + b ^ 2) := by rw [hlam]; field_simp
    have h3 : -(κ₀ / ε) * (a ^ 2 + b ^ 2) = -(2 * (κ₀ / (2 * ε) * (a ^ 2 + b ^ 2))) := by
      field_simp
    linarith
  intro s hs
  have hlow := (lyapV_bounds hh hu hα R hη0.le hη1 (hW s hs).1
    (a := log (I s) - log (qssLevel g h γ (c * S s) / u)) (b := β s - γ / (c * S s))
    (hW s hs).2.1).1
  rw [← hVeq s, ← hc₁] at hlow
  rw [le_div_iff₀ hc₁pos]
  linarith [hVb s hs]

/-- For `u, c > 0`, `A₀, G₀ ≥ 0` and `λ > 0`, a solution `S̄` of the reduced slow equation
`S̄' = -c (γ / (c S̄)) S̄ I_e(c S̄)` on `[0, T]` (derivatives within `[0, T]`, `I_e` the endemic
infective level) and a solution of the full model with `S, I > 0` on `[0, T]`: if on `[τ₁, t]`,
where `0 ≤ τ₁` and `t ≤ T`, both `σ = c S` and `σ̄ = c S̄` lie in `[σlo, σhi]`, `|a| ≤ ρ` and
`|a| + |b| ≤ A₀ e^{-(λ / 2) (s - τ₁)} + G₀`, then every `s ∈ [τ₁, t]` has
`|σ - σ̄| ≤ (|σ(τ₁) - σ̄(τ₁)| + K₂ A₀ / (λ / 2) + K₂ G₀ (s - τ₁)) e^{K₁ (s - τ₁)}`, with `K₁` and
`K₂` as in `abs_slow_deriv_sub_le`. -/
private lemma phase2_slow (hu : 0 < u) {c : ℝ} (hc : 0 < c) {σlo σhi ρ mg Mg mh Mh ML L0 : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) {K₁ K₂ A₀ G₀ lam : ℝ}
    (hK₁ : K₁ = c * exp (L0 + ρ) * |γ| * ML) (hK₂ : K₂ = c * exp (L0 + ρ) * (|γ| + σhi))
    (hA₀ : 0 ≤ A₀) (hG₀ : 0 ≤ G₀) (hlam : 0 < lam)
    {T : ℝ} {Sbar : ℝ → ℝ}
    (hSbar : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Sbar
      (-(c * (γ / (c * Sbar τ)) * Sbar τ * endemicInfected g h (c * Sbar τ) γ u)) (Icc 0 T) τ)
    {ε : ℝ} {S I β : ℝ → ℝ} (hsol : IsFullSolution g h c γ α u ε T S I β)
    (hpos : ∀ τ ∈ Icc 0 T, 0 < S τ ∧ 0 < I τ) {τ₁ t : ℝ} (hτ₁ : 0 ≤ τ₁) (ht : t ≤ T)
    (hW : ∀ s ∈ Icc τ₁ t, c * S s ∈ Icc σlo σhi ∧ c * Sbar s ∈ Icc σlo σhi ∧
      |log (I s) - log (qssLevel g h γ (c * S s) / u)| ≤ ρ ∧
      |log (I s) - log (qssLevel g h γ (c * S s) / u)| + |β s - γ / (c * S s)| ≤
        A₀ * exp (-(lam / 2) * (s - τ₁)) + G₀) :
    ∀ s ∈ Icc τ₁ t, |c * S s - c * Sbar s| ≤ (|c * S τ₁ - c * Sbar τ₁| +
        K₂ * A₀ / (lam / 2) + K₂ * G₀ * (s - τ₁)) * exp (K₁ * (s - τ₁)) := by
  have hsub : Icc τ₁ t ⊆ Icc 0 T := Icc_subset_Icc hτ₁ ht
  have hML : 0 ≤ ML := by
    obtain ⟨L', -, hL'⟩ := R.logDeriv σlo ⟨le_rfl, R.le⟩
    exact (abs_nonneg _).trans hL'
  have hK₁nn : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂nn : 0 ≤ K₂ := by
    rw [hK₂]; have : 0 ≤ σhi := by linarith [R.pos, R.le]
    positivity
  have hd : ∀ s ∈ Icc τ₁ t, HasDerivWithinAt (fun s => c * S s - c * Sbar s)
      (c * -(c * β s * S s * I s) -
        c * -(c * (γ / (c * Sbar s)) * Sbar s * endemicInfected g h (c * Sbar s) γ u))
      (Icc τ₁ t) s := fun s hs =>
    (((hsol.hasDerivWithinAt_susceptible s (hsub hs)).const_mul c).sub
      ((hSbar s (hsub hs)).const_mul c)).mono hsub
  have hb : ∀ s ∈ Ico τ₁ t, |c * -(c * β s * S s * I s) -
      c * -(c * (γ / (c * Sbar s)) * Sbar s * endemicInfected g h (c * Sbar s) γ u)| ≤
      K₁ * |c * S s - c * Sbar s| + K₂ * A₀ * exp (-(lam / 2) * (s - τ₁)) + K₂ * G₀ := by
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    obtain ⟨hS, hI⟩ := hpos s (hsub hs')
    obtain ⟨hK, hKb, ha, hlin⟩ := hW s hs'
    have hSb : 0 < Sbar s := by
      have : 0 < c * Sbar s := lt_of_lt_of_le R.pos hKb.1
      exact pos_of_mul_pos_right this hc.le
    have h1 := abs_slow_deriv_sub_le (β := β s) hu hc R hS hSb hI hK hKb ha
    rw [← hK₁, ← hK₂] at h1
    have h2 := mul_le_mul_of_nonneg_left hlin hK₂nn
    linarith
  have := abs_le_of_decaying_forcing (f := fun s => c * S s - c * Sbar s) hK₁nn
    (mul_nonneg hK₂nn hA₀) (mul_nonneg hK₂nn hG₀) (half_pos hlam) hd hb
  exact this

/-- After the initial layer, in the setting of `phase2_lyap` and `phase2_slow`, along a reduced
slow flow `σ̄ = c S̄` that stays at distance at least `δ > 0` inside `[σlo, σhi]`: if at
`τ₁ ∈ [0, T]` a solution of the full model with `S, I > 0` on `[0, T]` has slow error below `δ`
and `|a|, |b| < ρ`, and two smallness conditions on `V(τ₁)`, `ε` and the slow error at `τ₁` hold,
then on `[τ₁, T]` it stays in the region, with the bounds of `phase2_lyap` and `phase2_slow`. -/
private lemma phase2 (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu : 0 < u)
    (hα : 0 < α) {c : ℝ} (hc : 0 < c) {σlo σhi ρ mg Mg mh Mh ML L0 η : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) (hη0 : 0 < η)
    (hη1 : η ≤ min (mh / 2) (σlo / (2 * α)))
    (hη2 : η * (σhi + α * Mg ^ 2 / (2 * mh)) ≤ σlo * mg / 2)
    {κ₀ c₁ c₂ MV K₁ K₂ lam : ℝ} (hκ₀ : κ₀ = min (σlo * mg / 2) (α * η * mh / 2))
    (hc₁ : c₁ = min (mh / 2) (σlo / (2 * α)) / 2) (hc₂ : c₂ = Mh / 2 + σhi / (2 * α) + η)
    (hMV : MV = (Mg * (|γ| / σlo ^ 2) + ρ / (2 * α) + |γ| / (α * σlo) + η * ML +
      η * (|γ| / σlo ^ 2)) * (c * σhi * (|γ| / σlo + ρ) * exp (L0 + ρ)))
    (hK₁ : K₁ = c * exp (L0 + ρ) * |γ| * ML) (hK₂ : K₂ = c * exp (L0 + ρ) * (|γ| + σhi))
    {T : ℝ} {Sbar : ℝ → ℝ}
    (hSbar : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Sbar
      (-(c * (γ / (c * Sbar τ)) * Sbar τ * endemicInfected g h (c * Sbar τ) γ u)) (Icc 0 T) τ)
    {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ τ ∈ Icc 0 T, c * Sbar τ ∈ Icc (σlo + δ) (σhi - δ))
    {ε : ℝ} (hε : 0 < ε) (hlam : lam = κ₀ / (2 * ε * c₂))
    {S I β : ℝ → ℝ} (hsol : IsFullSolution g h c γ α u ε T S I β)
    (hpos : ∀ τ ∈ Icc 0 T, 0 < S τ ∧ 0 < I τ) {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Icc 0 T)
    (h1f : |c * S τ₁ - c * Sbar τ₁| < δ)
    (h1a : |log (I τ₁) - log (qssLevel g h γ (c * S τ₁) / u)| < ρ)
    (h1b : |β τ₁ - γ / (c * S τ₁)| < ρ)
    (hsmallV : (|lyapV g h γ α u η (c * S τ₁) (log (I τ₁)) (β τ₁)| +
      ε * MV ^ 2 / κ₀ / lam) / c₁ ≤ ρ ^ 2 / 4)
    (hsmallf : (|c * S τ₁ - c * Sbar τ₁| +
      K₂ * √(2 * (|lyapV g h γ α u η (c * S τ₁) (log (I τ₁)) (β τ₁)| / c₁)) / (lam / 2) +
      K₂ * √(2 * (ε * MV ^ 2 / κ₀ / lam / c₁)) * T) * exp (K₁ * T) ≤ δ / 2) :
    ∀ s ∈ Icc τ₁ T, c * S s ∈ Icc σlo σhi ∧
      (log (I s) - log (qssLevel g h γ (c * S s) / u)) ^ 2 + (β s - γ / (c * S s)) ^ 2 ≤
        (|lyapV g h γ α u η (c * S τ₁) (log (I τ₁)) (β τ₁)| * exp (-lam * (s - τ₁)) +
          ε * MV ^ 2 / κ₀ / lam) / c₁ ∧
      |c * S s - c * Sbar s| ≤ (|c * S τ₁ - c * Sbar τ₁| +
        K₂ * √(2 * (|lyapV g h γ α u η (c * S τ₁) (log (I τ₁)) (β τ₁)| / c₁)) / (lam / 2) +
        K₂ * √(2 * (ε * MV ^ 2 / κ₀ / lam / c₁)) * (s - τ₁)) * exp (K₁ * (s - τ₁)) := by
  have hκ₀pos : 0 < κ₀ := by
    rw [hκ₀]
    exact lt_min (by have := R.pos; have := R.mgpos; positivity)
      (by have := R.mhpos; positivity)
  have hc₁pos : 0 < c₁ := by
    rw [hc₁]; exact half_pos (lt_min (half_pos R.mhpos) (by have := R.pos; positivity))
  have hc₂pos : 0 < c₂ := by
    rw [hc₂]
    have := R.Mh_pos
    have : 0 ≤ σhi / (2 * α) := div_nonneg (by linarith [R.pos, R.le]) (by positivity)
    linarith
  have hlampos : 0 < lam := by rw [hlam]; positivity
  have hML : 0 ≤ ML := by
    obtain ⟨L', -, hL'⟩ := R.logDeriv σlo ⟨le_rfl, R.le⟩
    exact (abs_nonneg _).trans hL'
  have hK₁nn : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂nn : 0 ≤ K₂ := by
    rw [hK₂]; have : 0 ≤ σhi := by linarith [R.pos, R.le]
    positivity
  set V₁ := lyapV g h γ α u η (c * S τ₁) (log (I τ₁)) (β τ₁) with hV₁
  set G := ε * MV ^ 2 / κ₀ with hG
  have hGnn : 0 ≤ G := by positivity
  set A₀ := √(2 * (|V₁| / c₁)) with hA₀
  set G₀ := √(2 * (G / lam / c₁)) with hG₀
  -- the strong bounds, given the weak conditions
  have hstrong : ∀ t ∈ Icc τ₁ T, (∀ s ∈ Icc τ₁ t, |c * S s - c * Sbar s| < δ ∧
      |log (I s) - log (qssLevel g h γ (c * S s) / u)| < ρ ∧ |β s - γ / (c * S s)| < ρ) →
      ∀ s ∈ Icc τ₁ t, c * S s ∈ Icc σlo σhi ∧
        (log (I s) - log (qssLevel g h γ (c * S s) / u)) ^ 2 + (β s - γ / (c * S s)) ^ 2 ≤
          (|V₁| * exp (-lam * (s - τ₁)) + G / lam) / c₁ ∧
        |c * S s - c * Sbar s| ≤ (|c * S τ₁ - c * Sbar τ₁| + K₂ * A₀ / (lam / 2) +
          K₂ * G₀ * (s - τ₁)) * exp (K₁ * (s - τ₁)) := by
    intro t ht hW
    have hsub : Icc τ₁ t ⊆ Icc 0 T := Icc_subset_Icc hτ₁.1 ht.2
    have hK : ∀ s ∈ Icc τ₁ t, c * S s ∈ Icc σlo σhi := by
      intro s hs
      have hm := hmargin s (hsub hs)
      have hw := (hW s hs).1
      rw [abs_lt] at hw
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hKb : ∀ s ∈ Icc τ₁ t, c * Sbar s ∈ Icc σlo σhi := by
      intro s hs
      have hm := hmargin s (hsub hs)
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hsq := phase2_lyap hg hh hu hα hc R hη0 hη1 hη2 hκ₀ hc₁ hc₂ hMV hε hlam hsol hpos
      hτ₁.1 ht.2 fun s hs => ⟨hK s hs, (hW s hs).2.1.le, (hW s hs).2.2.le⟩
    have hlin : ∀ s ∈ Icc τ₁ t, |log (I s) - log (qssLevel g h γ (c * S s) / u)| +
        |β s - γ / (c * S s)| ≤ A₀ * exp (-(lam / 2) * (s - τ₁)) + G₀ := by
      intro s hs
      refine abs_add_abs_le_of_sq (X := |V₁| / c₁) (Y := G / lam / c₁) (by positivity)
        (by positivity) ?_
      calc _ ≤ (|V₁| * exp (-lam * (s - τ₁)) + G / lam) / c₁ := hsq s hs
        _ = |V₁| / c₁ * exp (-lam * (s - τ₁)) + G / lam / c₁ := by ring
    have hslow := phase2_slow hu hc R hK₁ hK₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      hlampos hSbar hsol hpos hτ₁.1 ht.2
      fun s hs => ⟨hK s hs, hKb s hs, (hW s hs).2.1.le, hlin s hs⟩
    exact fun s hs => ⟨hK s hs, hsq s hs, hslow s hs⟩
  -- the strong bounds improve the weak conditions
  have himp : ∀ s ∈ Icc τ₁ T,
      (log (I s) - log (qssLevel g h γ (c * S s) / u)) ^ 2 + (β s - γ / (c * S s)) ^ 2 ≤
        (|V₁| * exp (-lam * (s - τ₁)) + G / lam) / c₁ →
      |c * S s - c * Sbar s| ≤ (|c * S τ₁ - c * Sbar τ₁| + K₂ * A₀ / (lam / 2) +
          K₂ * G₀ * (s - τ₁)) * exp (K₁ * (s - τ₁)) →
      |c * S s - c * Sbar s| ≤ δ / 2 ∧
        |log (I s) - log (qssLevel g h γ (c * S s) / u)| ≤ ρ / 2 ∧
        |β s - γ / (c * S s)| ≤ ρ / 2 := by
    intro s hs hsq hF
    have hs0 : 0 ≤ s - τ₁ := by linarith [hs.1]
    have hsT : s - τ₁ ≤ T := by linarith [hs.2, hτ₁.1]
    have hsq' : (log (I s) - log (qssLevel g h γ (c * S s) / u)) ^ 2 +
        (β s - γ / (c * S s)) ^ 2 ≤ (ρ / 2) ^ 2 := by
      have he : exp (-lam * (s - τ₁)) ≤ 1 :=
        exp_le_one_iff.2 (by have := mul_nonneg hlampos.le hs0; linarith)
      have : (|V₁| * exp (-lam * (s - τ₁)) + G / lam) / c₁ ≤ (|V₁| + G / lam) / c₁ := by
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) he
      have h4 : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have hA0 : 0 ≤ A₀ := Real.sqrt_nonneg _
      have hG0 : 0 ≤ G₀ := Real.sqrt_nonneg _
      have hsum : 0 ≤ |c * S τ₁ - c * Sbar τ₁| + K₂ * A₀ / (lam / 2) + K₂ * G₀ * T := by
        have : 0 ≤ K₂ * A₀ / (lam / 2) := by positivity
        have : 0 ≤ K₂ * G₀ * T := mul_nonneg (mul_nonneg hK₂nn hG0) (by linarith)
        linarith [abs_nonneg (c * S τ₁ - c * Sbar τ₁)]
      calc |c * S s - c * Sbar s| ≤ _ := hF
        _ ≤ (|c * S τ₁ - c * Sbar τ₁| + K₂ * A₀ / (lam / 2) + K₂ * G₀ * T) *
            exp (K₁ * T) := by
          apply mul_le_mul _ (exp_le_exp.2 (mul_le_mul_of_nonneg_left hsT hK₁nn))
            (exp_pos _).le hsum
          have := mul_le_mul_of_nonneg_left hsT (mul_nonneg hK₂nn hG0)
          linarith
        _ ≤ δ / 2 := hsmallf
    · have : |log (I s) - log (qssLevel g h γ (c * S s) / u)| ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [sq_abs]
        have := sq_nonneg (β s - γ / (c * S s))
        linarith
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by linarith [R.ρpos]) two_ne_zero).1 this
    · have : |β s - γ / (c * S s)| ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [sq_abs]
        have := sq_nonneg (log (I s) - log (qssLevel g h γ (c * S s) / u))
        linarith
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by linarith [R.ρpos]) two_ne_zero).1 this
  -- continuity
  have hcF : ∀ s ∈ Icc 0 T, ContinuousWithinAt (fun s => c * S s - c * Sbar s) (Icc 0 T) s :=
    fun s hs => (continuousWithinAt_const.mul
      (hsol.hasDerivWithinAt_susceptible s hs).continuousWithinAt).sub
      (continuousWithinAt_const.mul (hSbar s hs).continuousWithinAt)
  have hcA : ∀ s ∈ Icc 0 T, c * S s ∈ Icc σlo σhi → ContinuousWithinAt
      (fun s => log (I s) - log (qssLevel g h γ (c * S s) / u)) (Icc 0 T) s := by
    intro s hs hK
    obtain ⟨L', hL', -⟩ := R.logDeriv _ hK
    have hcS : ContinuousWithinAt (fun s => c * S s) (Icc 0 T) s :=
      continuousWithinAt_const.mul (hsol.hasDerivWithinAt_susceptible s hs).continuousWithinAt
    exact ((hsol.hasDerivWithinAt_infected s hs).continuousWithinAt.log (hpos s hs).2.ne').sub
      (ContinuousAt.comp_continuousWithinAt (f := fun s => c * S s)
        (g := fun σ => log (qssLevel g h γ σ / u)) hL'.continuousAt hcS)
  have hcB : ∀ s ∈ Icc 0 T, ContinuousWithinAt (fun s => β s - γ / (c * S s)) (Icc 0 T) s :=
    fun s hs => (hsol.hasDerivWithinAt_contactRate s hs).continuousWithinAt.sub
      (continuousWithinAt_const.div (continuousWithinAt_const.mul
        (hsol.hasDerivWithinAt_susceptible s hs).continuousWithinAt)
        (mul_pos hc (hpos s hs).1).ne')
  -- the bootstrap
  have hall : ∀ s ∈ Icc τ₁ T, |c * S s - c * Sbar s| < δ ∧
      |log (I s) - log (qssLevel g h γ (c * S s) / u)| < ρ ∧ |β s - γ / (c * S s)| < ρ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s', hs', hns'⟩ := hcon
    set bad := {s | s ∈ Icc τ₁ T ∧ ¬ (|c * S s - c * Sbar s| < δ ∧
      |log (I s) - log (qssLevel g h γ (c * S s) / u)| < ρ ∧ |β s - γ / (c * S s)| < ρ)}
      with hbad
    have hne : bad.Nonempty := ⟨s', hs', by
      intro hW; exact absurd (hns' hW.1 hW.2.1) (not_le.2 hW.2.2)⟩
    have hbdd : BddBelow bad := ⟨τ₁, fun s hs => hs.1.1⟩
    set t₀ := sInf bad with ht₀
    have ht₀lo : τ₁ ≤ t₀ := le_csInf hne fun s hs => hs.1.1
    have ht₀hi : t₀ ≤ T := (csInf_le hbdd hne.some_mem).trans hne.some_mem.1.2
    have ht₀0 : t₀ ∈ Icc 0 T := ⟨hτ₁.1.trans ht₀lo, ht₀hi⟩
    have hbefore : ∀ s ∈ Ico τ₁ t₀, |c * S s - c * Sbar s| < δ ∧
        |log (I s) - log (qssLevel g h γ (c * S s) / u)| < ρ ∧ |β s - γ / (c * S s)| < ρ := by
      intro s hs
      by_contra hns
      have := csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans ht₀hi⟩, hns⟩
      linarith [hs.2]
    -- the weak conditions hold at `t₀`
    have hWt₀ : |c * S t₀ - c * Sbar t₀| < δ ∧
        |log (I t₀) - log (qssLevel g h γ (c * S t₀) / u)| < ρ ∧
        |β t₀ - γ / (c * S t₀)| < ρ := by
      rcases eq_or_lt_of_le ht₀lo with heq | hlt
      · rw [← heq]; exact ⟨h1f, h1a, h1b⟩
      · have himp' : ∀ s ∈ Ico τ₁ t₀, |c * S s - c * Sbar s| ≤ δ / 2 ∧
            |log (I s) - log (qssLevel g h γ (c * S s) / u)| ≤ ρ / 2 ∧
            |β s - γ / (c * S s)| ≤ ρ / 2 := by
          intro s hs
          have hsT : s ∈ Icc τ₁ T := ⟨hs.1, hs.2.le.trans ht₀hi⟩
          obtain ⟨-, hsq, hF⟩ := hstrong s hsT
            (fun r hr => hbefore r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩) s ⟨hs.1, le_rfl⟩
          exact himp s hsT hsq hF
        have hcl : t₀ ∈ closure (Ico τ₁ t₀) := by
          rw [closure_Ico hlt.ne]; exact right_mem_Icc.2 hlt.le
        have hIco : Ico τ₁ t₀ ⊆ Icc 0 T := fun s hs => ⟨hτ₁.1.trans hs.1, hs.2.le.trans ht₀hi⟩
        have hF0 : |c * S t₀ - c * Sbar t₀| ≤ δ / 2 :=
          ContinuousWithinAt.closure_le hcl ((hcF t₀ ht₀0).mono hIco).abs
            continuousWithinAt_const fun s hs => (himp' s hs).1
        have hK0 : c * S t₀ ∈ Icc σlo σhi := by
          have hm := hmargin t₀ ht₀0
          rw [abs_le] at hF0
          exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
        have hA0 : |log (I t₀) - log (qssLevel g h γ (c * S t₀) / u)| ≤ ρ / 2 :=
          ContinuousWithinAt.closure_le hcl ((hcA t₀ ht₀0 hK0).mono hIco).abs
            continuousWithinAt_const fun s hs => (himp' s hs).2.1
        have hB0 : |β t₀ - γ / (c * S t₀)| ≤ ρ / 2 :=
          ContinuousWithinAt.closure_le hcl ((hcB t₀ ht₀0).mono hIco).abs
            continuousWithinAt_const fun s hs => (himp' s hs).2.2
        exact ⟨by linarith, by linarith [R.ρpos], by linarith [R.ρpos]⟩
    -- they hold near `t₀`, against the choice of `t₀`
    have hK0 : c * S t₀ ∈ Icc σlo σhi := by
      have hm := hmargin t₀ ht₀0
      have hw := hWt₀.1
      rw [abs_lt] at hw
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hnear : ∀ᶠ s in 𝓝[Icc 0 T] t₀, |c * S s - c * Sbar s| < δ ∧
        |log (I s) - log (qssLevel g h γ (c * S s) / u)| < ρ ∧ |β s - γ / (c * S s)| < ρ := by
      have h1 := Filter.Tendsto.eventually (hcF t₀ ht₀0).abs (gt_mem_nhds hWt₀.1)
      have h2 := Filter.Tendsto.eventually (hcA t₀ ht₀0 hK0).abs (gt_mem_nhds hWt₀.2.1)
      have h3 := Filter.Tendsto.eventually (hcB t₀ ht₀0).abs (gt_mem_nhds hWt₀.2.2)
      filter_upwards [h1, h2, h3] with s h1 h2 h3 using ⟨h1, h2, h3⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
    have hcontra : t₀ + r / 2 ≤ t₀ := by
      apply le_csInf hne
      intro s hs
      by_contra hlt
      push Not at hlt
      have hst₀ : t₀ ≤ s := csInf_le hbdd hs
      have hdist : s ∈ Metric.ball t₀ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      exact hs.2 (hball ⟨hdist, ⟨hτ₁.1.trans hs.1.1, hs.1.2⟩⟩)
    linarith
  exact hstrong T ⟨hτ₁.2, le_rfl⟩ hall

/-- The core of `phase2_simple`: the bounds for one solution, with the constants fixed. -/
private lemma phase2_core (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu : 0 < u)
    (hα : 0 < α) {c : ℝ} (hc : 0 < c) {σlo σhi ρ mg Mg mh Mh ML L0 : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) {T : ℝ} {Sbar : ℝ → ℝ}
    (hSbar : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Sbar
      (-(c * (γ / (c * Sbar τ)) * Sbar τ * endemicInfected g h (c * Sbar τ) γ u)) (Icc 0 T) τ)
    {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ τ ∈ Icc 0 T, c * Sbar τ ∈ Icc (σlo + δ) (σhi - δ))
    {η κ₀ c₁ c₂ MV K₁ K₂ r₁ k CA CG CS E₁ ε : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ min (mh / 2) (σlo / (2 * α)))
    (hη2 : η * (σhi + α * Mg ^ 2 / (2 * mh)) ≤ σlo * mg / 2)
    (hκ₀ : κ₀ = min (σlo * mg / 2) (α * η * mh / 2))
    (hc₁ : c₁ = min (mh / 2) (σlo / (2 * α)) / 2) (hc₂ : c₂ = Mh / 2 + σhi / (2 * α) + η)
    (hMV : MV = (Mg * (|γ| / σlo ^ 2) + ρ / (2 * α) + |γ| / (α * σlo) + η * ML +
      η * (|γ| / σlo ^ 2)) * (c * σhi * (|γ| / σlo + ρ) * exp (L0 + ρ)))
    (hK₁ : K₁ = c * exp (L0 + ρ) * |γ| * ML) (hK₂ : K₂ = c * exp (L0 + ρ) * (|γ| + σhi))
    (hκ₀pos : 0 < κ₀) (hc₁pos : 0 < c₁) (hc₂pos : 0 < c₂) (hK₁nn : 0 ≤ K₁) (hK₂nn : 0 ≤ K₂)
    (hr₁ρ : r₁ ≤ ρ / 4) (hr₁V : 2 * c₂ * r₁ ^ 2 / c₁ ≤ ρ ^ 2 / 8)
    (hk : k = κ₀ / (4 * c₂)) (hCA : CA = √(4 * c₂ * r₁ ^ 2 / c₁))
    (hCG : CG = √(4 * c₂ * MV ^ 2 / (κ₀ ^ 2 * c₁)))
    (hCS : CS = (E₁ + 4 * K₂ * CA * c₂ / κ₀ + K₂ * CG * |T|) * exp (K₁ * |T|))
    (hE₁ : 0 ≤ E₁) (hCS0 : E₁ ≤ CS) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεCS : ε * CS ≤ δ / 2)
    (hεV : ε ≤ ρ ^ 2 * c₁ * κ₀ ^ 2 / (16 * c₂ * (MV ^ 2 + 1)))
    {t : ℝ} (htT : t ≤ T) {S I β : ℝ → ℝ} (hsol : IsFullSolution g h c γ α u ε t S I β)
    (hpos : ∀ τ ∈ Icc 0 t, 0 < S τ ∧ 0 < I τ) {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Icc 0 t)
    (h1f : |c * S τ₁ - c * Sbar τ₁| ≤ ε * E₁)
    (h1a : |log (I τ₁) - log (qssLevel g h γ (c * S τ₁) / u)| ≤ r₁)
    (h1b : |β τ₁ - γ / (c * S τ₁)| ≤ r₁) :
    ∀ τ ∈ Icc τ₁ t, c * S τ ∈ Icc σlo σhi ∧ |c * S τ - c * Sbar τ| ≤ CS * ε ∧
      |log (I τ) - log (qssLevel g h γ (c * S τ) / u)| + |β τ - γ / (c * S τ)| ≤
        CA * exp (-(k * (τ - τ₁) / ε)) + CG * ε := by
  have hρ := R.ρpos
  have ht0 : 0 ≤ t := hτ₁.1.trans hτ₁.2
  have hT : 0 ≤ T := ht0.trans htT
  have hTabs : |T| = T := abs_of_nonneg hT
  have hsubT : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hSbar' : ∀ τ ∈ Icc 0 t, HasDerivWithinAt Sbar
      (-(c * (γ / (c * Sbar τ)) * Sbar τ * endemicInfected g h (c * Sbar τ) γ u)) (Icc 0 t) τ :=
    fun τ hτ => (hSbar τ (hsubT hτ)).mono hsubT
  have hmargin' : ∀ τ ∈ Icc 0 t, c * Sbar τ ∈ Icc (σlo + δ) (σhi - δ) :=
    fun τ hτ => hmargin τ (hsubT hτ)
  have hCA0 : 0 ≤ CA := by rw [hCA]; exact Real.sqrt_nonneg _
  have hCG0 : 0 ≤ CG := by rw [hCG]; exact Real.sqrt_nonneg _
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = κ₀ / (2 * ε * c₂) := ⟨_, rfl⟩
  have hlampos : 0 < lam := by rw [hlam]; positivity
  -- data at `τ₁`
  have he₁ : |c * S τ₁ - c * Sbar τ₁| < δ := by
    have := mul_le_mul_of_nonneg_left hCS0 hε0.le
    linarith
  have hK₁' : c * S τ₁ ∈ Icc σlo σhi := by
    have hm := hmargin' τ₁ hτ₁
    rw [abs_lt] at he₁
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hVb := lyapV_bounds (α := α) hh hu hα R hη0.le hη1 hK₁'
    (a := log (I τ₁) - log (qssLevel g h γ (c * S τ₁) / u)) (b := β τ₁ - γ / (c * S τ₁))
    (h1a.trans (hr₁ρ.trans (by linarith)))
  rw [add_sub_cancel, add_sub_cancel, ← hc₁, ← hc₂] at hVb
  obtain ⟨V₁, hV₁⟩ : ∃ V₁, V₁ = lyapV g h γ α u η (c * S τ₁) (log (I τ₁)) (β τ₁) := ⟨_, rfl⟩
  rw [← hV₁] at hVb
  have ha2 : (log (I τ₁) - log (qssLevel g h γ (c * S τ₁) / u)) ^ 2 ≤ r₁ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1a 2
  have hb2 : (β τ₁ - γ / (c * S τ₁)) ^ 2 ≤ r₁ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1b 2
  have hV₁nn : 0 ≤ V₁ := le_trans (by positivity) hVb.1
  have hV₁le : |V₁| ≤ 2 * c₂ * r₁ ^ 2 := by
    rw [abs_of_nonneg hV₁nn]
    have := mul_le_mul_of_nonneg_left (add_le_add ha2 hb2) hc₂pos.le
    linarith [hVb.2]
  have hGl : ε * MV ^ 2 / κ₀ / lam = 2 * c₂ * MV ^ 2 * ε ^ 2 / κ₀ ^ 2 := by
    rw [hlam]; field_simp
  have hGsmall : 2 * c₂ * MV ^ 2 * ε ^ 2 / κ₀ ^ 2 / c₁ ≤ ρ ^ 2 / 8 := by
    have hε2 : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left hε0.le hε1
    have h1 : 2 * c₂ * MV ^ 2 * ε ^ 2 / κ₀ ^ 2 / c₁ ≤
        2 * c₂ * MV ^ 2 * (ρ ^ 2 * c₁ * κ₀ ^ 2 / (16 * c₂ * (MV ^ 2 + 1))) / κ₀ ^ 2 / c₁ := by
      gcongr
      exact hε2.trans hεV
    have h2 : 2 * c₂ * MV ^ 2 * (ρ ^ 2 * c₁ * κ₀ ^ 2 / (16 * c₂ * (MV ^ 2 + 1))) / κ₀ ^ 2 /
        c₁ = ρ ^ 2 / 8 * (MV ^ 2 / (MV ^ 2 + 1)) := by
      field_simp
      ring
    have h3 : MV ^ 2 / (MV ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    rw [h2] at h1
    have := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ ρ ^ 2 / 8) h3
    linarith
  have hsmallV : (|V₁| + ε * MV ^ 2 / κ₀ / lam) / c₁ ≤ ρ ^ 2 / 4 := by
    rw [hGl, add_div]
    have : |V₁| / c₁ ≤ 2 * c₂ * r₁ ^ 2 / c₁ := div_le_div_of_nonneg_right hV₁le hc₁pos.le
    linarith
  have hsqrtG : √(2 * (ε * MV ^ 2 / κ₀ / lam / c₁)) = ε * CG := by
    rw [hGl, hCG]
    have : 2 * (2 * c₂ * MV ^ 2 * ε ^ 2 / κ₀ ^ 2 / c₁) =
        ε ^ 2 * (4 * c₂ * MV ^ 2 / (κ₀ ^ 2 * c₁)) := by
      field_simp; ring
    rw [this, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hε0.le]
  have hsqrtV : √(2 * (|V₁| / c₁)) ≤ CA := by
    rw [hCA]
    apply Real.sqrt_le_sqrt
    rw [show 4 * c₂ * r₁ ^ 2 / c₁ = 2 * (2 * c₂ * r₁ ^ 2 / c₁) by ring]
    gcongr
  have hinvlam : 1 / (lam / 2) = 4 * ε * c₂ / κ₀ := by rw [hlam]; field_simp; ring
  -- the bound behind both smallness conditions
  have hkey : ∀ s ∈ Icc τ₁ t, (|c * S τ₁ - c * Sbar τ₁| +
      K₂ * √(2 * (|V₁| / c₁)) / (lam / 2) +
      K₂ * √(2 * (ε * MV ^ 2 / κ₀ / lam / c₁)) * (s - τ₁)) * exp (K₁ * (s - τ₁)) ≤
        ε * CS := by
    intro s hs
    have hs0 : 0 ≤ s - τ₁ := by linarith [hs.1]
    have hsT : s - τ₁ ≤ |T| := by rw [hTabs]; linarith [hs.2, hτ₁.1]
    rw [hsqrtG]
    have h1 : K₂ * √(2 * (|V₁| / c₁)) / (lam / 2) ≤ ε * (4 * K₂ * CA * c₂ / κ₀) := by
      rw [div_eq_mul_one_div, hinvlam]
      have := mul_le_mul_of_nonneg_left hsqrtV hK₂nn
      calc K₂ * √(2 * (|V₁| / c₁)) * (4 * ε * c₂ / κ₀) ≤ K₂ * CA * (4 * ε * c₂ / κ₀) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = ε * (4 * K₂ * CA * c₂ / κ₀) := by ring
    have h2 : K₂ * (ε * CG) * (s - τ₁) ≤ ε * (K₂ * CG * |T|) := by
      have := mul_le_mul_of_nonneg_left hsT (by positivity : (0 : ℝ) ≤ K₂ * (ε * CG))
      linarith
    have h3 : exp (K₁ * (s - τ₁)) ≤ exp (K₁ * |T|) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left hsT hK₁nn)
    have hsum : |c * S τ₁ - c * Sbar τ₁| + K₂ * √(2 * (|V₁| / c₁)) / (lam / 2) +
        K₂ * (ε * CG) * (s - τ₁) ≤ ε * (E₁ + 4 * K₂ * CA * c₂ / κ₀ + K₂ * CG * |T|) := by
      have e : ε * (E₁ + 4 * K₂ * CA * c₂ / κ₀ + K₂ * CG * |T|) =
          ε * E₁ + ε * (4 * K₂ * CA * c₂ / κ₀) + ε * (K₂ * CG * |T|) := by ring
      rw [e]
      linarith
    have hsum0 : 0 ≤ |c * S τ₁ - c * Sbar τ₁| + K₂ * √(2 * (|V₁| / c₁)) / (lam / 2) +
        K₂ * (ε * CG) * (s - τ₁) := by
      have : 0 ≤ K₂ * √(2 * (|V₁| / c₁)) / (lam / 2) := by positivity
      have : 0 ≤ K₂ * (ε * CG) * (s - τ₁) := by positivity
      linarith [abs_nonneg (c * S τ₁ - c * Sbar τ₁)]
    calc _ ≤ ε * (E₁ + 4 * K₂ * CA * c₂ / κ₀ + K₂ * CG * |T|) * exp (K₁ * |T|) :=
          mul_le_mul hsum h3 (exp_pos _).le (by positivity)
      _ = ε * CS := by rw [hCS]; ring
  have hsmallf : (|c * S τ₁ - c * Sbar τ₁| + K₂ * √(2 * (|V₁| / c₁)) / (lam / 2) +
      K₂ * √(2 * (ε * MV ^ 2 / κ₀ / lam / c₁)) * t) * exp (K₁ * t) ≤ δ / 2 := by
    rw [hsqrtG]
    have h1 : K₂ * √(2 * (|V₁| / c₁)) / (lam / 2) ≤ ε * (4 * K₂ * CA * c₂ / κ₀) := by
      rw [div_eq_mul_one_div, hinvlam]
      have := mul_le_mul_of_nonneg_left hsqrtV hK₂nn
      calc K₂ * √(2 * (|V₁| / c₁)) * (4 * ε * c₂ / κ₀) ≤ K₂ * CA * (4 * ε * c₂ / κ₀) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = ε * (4 * K₂ * CA * c₂ / κ₀) := by ring
    have hsum : |c * S τ₁ - c * Sbar τ₁| + K₂ * √(2 * (|V₁| / c₁)) / (lam / 2) +
        K₂ * (ε * CG) * t ≤ ε * (E₁ + 4 * K₂ * CA * c₂ / κ₀ + K₂ * CG * |T|) := by
      rw [hTabs]
      have e : ε * (E₁ + 4 * K₂ * CA * c₂ / κ₀ + K₂ * CG * T) =
          ε * E₁ + ε * (4 * K₂ * CA * c₂ / κ₀) + K₂ * (ε * CG) * T := by ring
      rw [e]
      have : K₂ * (ε * CG) * t ≤ K₂ * (ε * CG) * T :=
        mul_le_mul_of_nonneg_left htT (by positivity)
      linarith
    have hsum0 : 0 ≤ |c * S τ₁ - c * Sbar τ₁| + K₂ * √(2 * (|V₁| / c₁)) / (lam / 2) +
        K₂ * (ε * CG) * t := by
      have : 0 ≤ K₂ * √(2 * (|V₁| / c₁)) / (lam / 2) := by positivity
      have : 0 ≤ K₂ * (ε * CG) * t := by positivity
      linarith [abs_nonneg (c * S τ₁ - c * Sbar τ₁)]
    calc _ ≤ ε * (E₁ + 4 * K₂ * CA * c₂ / κ₀ + K₂ * CG * |T|) * exp (K₁ * |T|) :=
          mul_le_mul hsum (exp_le_exp.2 (by rw [hTabs]; exact mul_le_mul_of_nonneg_left htT hK₁nn))
            (exp_pos _).le (by positivity)
      _ = ε * CS := by rw [hCS]; ring
      _ ≤ δ / 2 := hεCS
  have hρ' : ρ / 4 < ρ := by linarith
  have key := phase2 hg hh hu hα hc R hη0 hη1 hη2 hκ₀ hc₁ hc₂ hMV hK₁ hK₂ hSbar' hδ hmargin' hε0
    hlam hsol hpos hτ₁ he₁ (lt_of_le_of_lt h1a (hr₁ρ.trans_lt hρ'))
    (lt_of_le_of_lt h1b (hr₁ρ.trans_lt hρ')) (by rw [← hV₁]; exact hsmallV)
    (by rw [← hV₁]; exact hsmallf)
  intro τ hτ
  obtain ⟨hK, hsq, hF⟩ := key τ hτ
  rw [← hV₁] at hsq hF
  refine ⟨hK, ?_, ?_⟩
  · calc |c * S τ - c * Sbar τ| ≤ _ := hF
      _ ≤ ε * CS := hkey τ hτ
      _ = CS * ε := mul_comm _ _
  · have hlin := abs_add_abs_le_of_sq (X := |V₁| / c₁) (Y := ε * MV ^ 2 / κ₀ / lam / c₁)
      (by positivity) (by positivity) (by
        calc _ ≤ (|V₁| * exp (-lam * (τ - τ₁)) + ε * MV ^ 2 / κ₀ / lam) / c₁ := hsq
          _ = |V₁| / c₁ * exp (-lam * (τ - τ₁)) + ε * MV ^ 2 / κ₀ / lam / c₁ := by ring)
    have hexp : -(lam / 2) * (τ - τ₁) = -(k * (τ - τ₁) / ε) := by
      rw [hlam, hk]; field_simp; ring
    rw [hexp, hsqrtG] at hlin
    have := mul_le_mul_of_nonneg_right hsqrtV (exp_pos (-(k * (τ - τ₁) / ε))).le
    linarith

/-- After the initial layer, with explicit constants: for `g` `C¹`, `h` `C¹` on `[0, ∞)`,
`u, α, c > 0` and a reduced slow flow `σ̄ = c S̄` that stays at distance at least `δ > 0` inside
`[σlo, σhi]`, there are `r₁ > 0`, `k > 0` and
`C_A ≥ 0` such that for every `E₁ ≥ 0` there are `ε₂ > 0` and `C_S, C_G ≥ 0` with: for
`ε ∈ (0, ε₂)` and `t ≤ T`, if a solution of the full model on `[0, t]` with `S, I > 0` has slow
error at most `ε E₁` and deviations `|a|, |b| ≤ r₁` at `τ₁ ∈ [0, t]`, then on `[τ₁, t]` it stays in
the region, with slow error at most `C_S ε` and `|a| + |b| ≤ C_A e^{-k (τ - τ₁) / ε} + C_G ε`. -/
private lemma phase2_simple (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu : 0 < u)
    (hα : 0 < α) {c : ℝ} (hc : 0 < c) {σlo σhi ρ mg Mg mh Mh ML L0 : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) {T : ℝ} {Sbar : ℝ → ℝ}
    (hSbar : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Sbar
      (-(c * (γ / (c * Sbar τ)) * Sbar τ * endemicInfected g h (c * Sbar τ) γ u)) (Icc 0 T) τ)
    {δ : ℝ} (hδ : 0 < δ) (hmargin : ∀ τ ∈ Icc 0 T, c * Sbar τ ∈ Icc (σlo + δ) (σhi - δ)) :
    ∃ r₁ > 0, ∃ k > 0, ∃ CA ≥ 0, ∀ E₁ : ℝ, 0 ≤ E₁ → ∃ ε₂ > 0, ∃ CS ≥ 0, ∃ CG ≥ 0,
      ∀ ε ∈ Ioo 0 ε₂, ∀ t ≤ T, ∀ S I β : ℝ → ℝ, IsFullSolution g h c γ α u ε t S I β →
      (∀ τ ∈ Icc 0 t, 0 < S τ ∧ 0 < I τ) → ∀ τ₁ ∈ Icc 0 t,
      |c * S τ₁ - c * Sbar τ₁| ≤ ε * E₁ →
      |log (I τ₁) - log (qssLevel g h γ (c * S τ₁) / u)| ≤ r₁ →
      |β τ₁ - γ / (c * S τ₁)| ≤ r₁ →
      ∀ τ ∈ Icc τ₁ t, c * S τ ∈ Icc σlo σhi ∧ |c * S τ - c * Sbar τ| ≤ CS * ε ∧
        |log (I τ) - log (qssLevel g h γ (c * S τ) / u)| + |β τ - γ / (c * S τ)| ≤
          CA * exp (-(k * (τ - τ₁) / ε)) + CG * ε := by
  have hσlo := R.pos
  have hσhi : 0 < σhi := lt_of_lt_of_le R.pos R.le
  have hmh := R.mhpos
  have hmg := R.mgpos
  have hρ := R.ρpos
  have hden : 0 < σhi + α * Mg ^ 2 / (2 * mh) := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η, η = min (min (mh / 2) (σlo / (2 * α)))
      (σlo * mg / (2 * (σhi + α * Mg ^ 2 / (2 * mh)))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηdef]; exact lt_min (lt_min (half_pos hmh) (by positivity)) (by positivity)
  have hη1 : η ≤ min (mh / 2) (σlo / (2 * α)) := by rw [hηdef]; exact min_le_left _ _
  have hη2 : η * (σhi + α * Mg ^ 2 / (2 * mh)) ≤ σlo * mg / 2 := by
    calc η * (σhi + α * Mg ^ 2 / (2 * mh)) ≤
          σlo * mg / (2 * (σhi + α * Mg ^ 2 / (2 * mh))) * (σhi + α * Mg ^ 2 / (2 * mh)) :=
          mul_le_mul_of_nonneg_right (by rw [hηdef]; exact min_le_right _ _) hden.le
      _ = σlo * mg / 2 := by field_simp
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = min (σlo * mg / 2) (α * η * mh / 2) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = min (mh / 2) (σlo / (2 * α)) / 2 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = Mh / 2 + σhi / (2 * α) + η := ⟨_, rfl⟩
  obtain ⟨MV, hMV⟩ : ∃ MV, MV = (Mg * (|γ| / σlo ^ 2) + ρ / (2 * α) + |γ| / (α * σlo) +
      η * ML + η * (|γ| / σlo ^ 2)) * (c * σhi * (|γ| / σlo + ρ) * exp (L0 + ρ)) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = c * exp (L0 + ρ) * |γ| * ML := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = c * exp (L0 + ρ) * (|γ| + σhi) := ⟨_, rfl⟩
  have hκ₀pos : 0 < κ₀ := by rw [hκ₀]; exact lt_min (by positivity) (by positivity)
  have hc₁pos : 0 < c₁ := by
    rw [hc₁]; exact half_pos (lt_min (half_pos hmh) (by positivity))
  have hc₂pos : 0 < c₂ := by
    rw [hc₂]
    have := R.Mh_pos
    have : 0 ≤ σhi / (2 * α) := by positivity
    linarith
  have hML : 0 ≤ ML := by
    obtain ⟨L', -, hL'⟩ := R.logDeriv σlo ⟨le_rfl, R.le⟩
    exact (abs_nonneg _).trans hL'
  have hK₁nn : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂nn : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = ρ * c₁ / (4 * (c₁ + c₂)) := ⟨_, rfl⟩
  have hr₁pos : 0 < r₁ := by rw [hr₁]; positivity
  have hr₁ρ : r₁ ≤ ρ / 4 := by
    rw [hr₁, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hr₁V : 2 * c₂ * r₁ ^ 2 / c₁ ≤ ρ ^ 2 / 8 := by
    have h1 : 2 * c₂ * r₁ ^ 2 / c₁ = ρ ^ 2 / 8 * (c₁ * c₂ / (c₁ + c₂) ^ 2) := by
      rw [hr₁]; field_simp; ring
    have h3 : c₁ * c₂ / (c₁ + c₂) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) h3
  obtain ⟨k, hk⟩ : ∃ k, k = κ₀ / (4 * c₂) := ⟨_, rfl⟩
  obtain ⟨CA, hCA⟩ : ∃ CA, CA = √(4 * c₂ * r₁ ^ 2 / c₁) := ⟨_, rfl⟩
  have hCA0 : 0 ≤ CA := by rw [hCA]; exact Real.sqrt_nonneg _
  refine ⟨r₁, hr₁pos, k, by rw [hk]; positivity, CA, hCA0, ?_⟩
  intro E₁ hE₁
  obtain ⟨CG, hCG⟩ : ∃ CG, CG = √(4 * c₂ * MV ^ 2 / (κ₀ ^ 2 * c₁)) := ⟨_, rfl⟩
  have hCG0 : 0 ≤ CG := by rw [hCG]; exact Real.sqrt_nonneg _
  obtain ⟨CS, hCS⟩ : ∃ CS, CS = (E₁ + 4 * K₂ * CA * c₂ / κ₀ + K₂ * CG * |T|) *
      exp (K₁ * |T|) := ⟨_, rfl⟩
  have hCS0 : E₁ ≤ CS := by
    have h1 : 1 ≤ exp (K₁ * |T|) := one_le_exp (by positivity)
    have h2 : 0 ≤ 4 * K₂ * CA * c₂ / κ₀ + K₂ * CG * |T| := by positivity
    rw [hCS]
    calc E₁ ≤ E₁ + 4 * K₂ * CA * c₂ / κ₀ + K₂ * CG * |T| := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1
  have hCSnn : 0 ≤ CS := hE₁.trans hCS0
  refine ⟨min (min 1 (δ / (2 * (CS + 1)))) (ρ ^ 2 * c₁ * κ₀ ^ 2 / (16 * c₂ * (MV ^ 2 + 1))),
    lt_min (lt_min one_pos (by positivity)) (by positivity), CS, hCSnn, CG, hCG0, ?_⟩
  intro ε hε t htT S I β hsol hpos τ₁ hτ₁ h1f h1a h1b
  have hε0 := hε.1
  have hε1 : ε ≤ 1 := hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεδ : ε ≤ δ / (2 * (CS + 1)) :=
    hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεV : ε ≤ ρ ^ 2 * c₁ * κ₀ ^ 2 / (16 * c₂ * (MV ^ 2 + 1)) :=
    hε.2.le.trans (min_le_right _ _)
  have hεCS : ε * CS ≤ δ / 2 := by
    have := mul_le_mul_of_nonneg_right hεδ hCSnn
    calc ε * CS ≤ δ / (2 * (CS + 1)) * CS := this
      _ ≤ δ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
  exact phase2_core hg hh hu hα hc R hSbar hδ hmargin hη0 hη1 hη2 hκ₀ hc₁ hc₂ hMV hK₁ hK₂
    hκ₀pos hc₁pos hc₂pos hK₁nn hK₂nn hr₁ρ hr₁V hk hCA hCG hCS hE₁ hCS0 hε0 hε1 hεCS hεV htT hsol
    hpos hτ₁ h1f h1a h1b

/-! ### The initial layer -/

/-- The fast field with `cs` as a state variable:
`(σ, p, β) ↦ (0, σ β - γ, -α (g(β) - h(u e^p)))`. -/
private noncomputable def fastField (g h : ℝ → ℝ) (γ α u : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, y.1 * y.2.2 - γ, -α * (g y.2.2 - h (u * exp y.2.1)))

private lemma contDiff_fastField (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hu : 0 < u) : ContDiff ℝ 1 (fastField g h γ α u) := by
  unfold fastField
  have h1 : ContDiff ℝ 1 fun y : ℝ × ℝ × ℝ => g y.2.2 :=
    hg.comp (contDiff_snd.comp contDiff_snd)
  have h2 : ContDiff ℝ 1 fun y : ℝ × ℝ × ℝ => h (u * exp y.2.1) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact (hh.contDiffAt (Ici_mem_nhds (by positivity : 0 < u * exp y.2.1))).comp y
      (contDiff_const.mul (contDiff_exp.comp (contDiff_fst.comp contDiff_snd))).contDiffAt
  exact contDiff_const.prodMk (((contDiff_fst.mul (contDiff_snd.comp contDiff_snd)).sub
    contDiff_const).prodMk (contDiff_const.mul (h1.sub h2)))

private lemma gronwallBound_zero_mul (K ε M x : ℝ) :
    gronwallBound 0 K (ε * M) x = ε * gronwallBound 0 K M x := by
  by_cases hK : K = 0
  · subst hK; simp only [gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 hK]; ring

/-- A derivative within `[0, T]` at `ε t < T` gives the derivative of `s ↦ F(ε s)` within
`[t, ∞)`. -/
private lemma hasDerivWithinAt_comp_mul {F : ℝ → ℝ} {F' ε T t : ℝ} (hε : 0 < ε)
    (h0 : 0 ≤ ε * t) (hT : ε * t < T) (hF : HasDerivWithinAt F F' (Icc 0 T) (ε * t)) :
    HasDerivWithinAt (fun s => F (ε * s)) (ε * F') (Ici t) t := by
  have h1 := hF.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨h0, hT⟩)
  have h2 : HasDerivWithinAt (fun s => ε * s) ε (Ici t) t := by
    simpa using ((hasDerivAt_id t).const_mul ε).hasDerivWithinAt
  have := h1.scomp t h2 fun s hs => mem_Ici.2 (mul_le_mul_of_nonneg_left (mem_Ici.1 hs) hε.le)
  simpa [smul_eq_mul, Function.comp_def] using this

/-- The initial layer: for `g` `C¹`, `h` `C¹` on `[0, ∞)`, `u > 0`, a solution `x` on `[0, ∞)`
of the reduced model frozen at `cs = σ₀` in the coordinates `(log I, β)`, and `s₁ ≥ 0`, there is
`C₁ ≥ 0` such that for `ε > 0` with `ε C₁ < 1`, on every fast window `[0, s₂] ⊆ [0, s₁]` with
`ε s₂ ≤ T`, a solution of the full model with `S, I > 0` on `[0, T]`, `c S(0) = σ₀` and
`(log I(0), β(0)) = x(0)` stays, at the fast time `s = τ / ε`, within `ε C₁` of `(σ₀, x(s))` in
each coordinate. -/
private lemma phase1 (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu : 0 < u)
    {c σ₀ : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ∀ s, 0 ≤ s → HasDerivAt x (logField g h σ₀ γ α u (x s)) s) {s₁ : ℝ} (hs₁ : 0 ≤ s₁) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ε T : ℝ, 0 < ε → ε * C₁ < 1 →
      ∀ S I β : ℝ → ℝ, IsFullSolution g h c γ α u ε T S I β →
      (∀ τ ∈ Icc 0 T, 0 < S τ ∧ 0 < I τ) → c * S 0 = σ₀ → log (I 0) = (x 0).1 →
      β 0 = (x 0).2 → ∀ s₂ ∈ Icc 0 s₁, ε * s₂ ≤ T →
      ∀ s ∈ Icc 0 s₂, |c * S (ε * s) - σ₀| ≤ ε * C₁ ∧ |log (I (ε * s)) - (x s).1| ≤ ε * C₁ ∧
        |β (ε * s) - (x s).2| ≤ ε * C₁ := by
  set f : ℝ → ℝ × ℝ × ℝ := fun s => (σ₀, x s) with hfdef
  have hfc : ContinuousOn f (Icc 0 s₁) := fun s hs =>
    (continuousAt_const.prodMk (hx s hs.1).continuousAt).continuousWithinAt
  have hKf : IsCompact (f '' Icc 0 s₁) := isCompact_Icc.image_of_continuousOn hfc
  have hTube : IsCompact (Metric.cthickening 1 (f '' Icc 0 s₁)) := hKf.cthickening
  obtain ⟨K, hK⟩ := ((contDiff_fastField (γ := γ) (α := α) hg hh
    hu).locallyLipschitz.locallyLipschitzOn).exists_lipschitzOnWith_of_compact hTube
  obtain ⟨Mres, hMres⟩ := hTube.exists_bound_of_continuousOn
    (f := fun y : ℝ × ℝ × ℝ => c * (y.1 * y.2.2 * exp y.2.1)) (by fun_prop)
  have hball : ∀ s ∈ Icc 0 s₁, Metric.closedBall (f s) 1 ⊆ Metric.cthickening 1 (f '' Icc 0 s₁) :=
    fun s hs => Metric.closedBall_subset_cthickening (mem_image_of_mem f hs) 1
  have hMres0 : 0 ≤ Mres := (norm_nonneg _).trans (hMres (f 0)
    (Metric.self_subset_cthickening _ (mem_image_of_mem f ⟨le_rfl, hs₁⟩)))
  refine ⟨gronwallBound 0 K Mres s₁, ?_, ?_⟩
  · have := gronwallBound_mono le_rfl hMres0 K.2 hs₁
    rwa [gronwallBound_x0] at this
  intro ε T hε hsmall S I β hsol hpos hS0 hI0 hβ0 s₂ hs₂ hεT
  have hscale : ∀ s ∈ Icc 0 s₂, ε * s ∈ Icc 0 T := fun s hs =>
    ⟨mul_nonneg hε.le hs.1, (mul_le_mul_of_nonneg_left hs.2 hε.le).trans hεT⟩
  have hscale' : ∀ s ∈ Ico 0 s₂, ε * s < T := fun s hs =>
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hs.2 hε) hεT
  have hsub₂ : Icc 0 s₂ ⊆ Icc 0 s₁ := Icc_subset_Icc_right hs₂.2
  set gt : ℝ → ℝ × ℝ × ℝ := fun s => (c * S (ε * s), log (I (ε * s)), β (ε * s)) with hgtdef
  have hmaps : MapsTo (fun s => ε * s) (Icc 0 s₂) (Icc 0 T) := fun s hs => hscale s hs
  have hcm : ∀ s, ContinuousWithinAt (fun s => ε * s) (Icc 0 s₂) s := fun s =>
    (continuous_const.mul continuous_id).continuousWithinAt
  have hgc : ContinuousOn gt (Icc 0 s₂) := by
    intro s hs
    have hτ := hscale s hs
    have hS := (hsol.hasDerivWithinAt_susceptible _ hτ).continuousWithinAt.comp (hcm s) hmaps
    have hI := (hsol.hasDerivWithinAt_infected _ hτ).continuousWithinAt.comp (hcm s) hmaps
    have hβ := (hsol.hasDerivWithinAt_contactRate _ hτ).continuousWithinAt.comp (hcm s) hmaps
    exact (continuousWithinAt_const.mul hS).prodMk ((hI.log (hpos _ hτ).2.ne').prodMk hβ)
  -- the perturbed derivative
  set g' : ℝ → ℝ × ℝ × ℝ := fun s => (ε * (c * -(c * β (ε * s) * S (ε * s) * I (ε * s))),
    ε * ((c * S (ε * s) * β (ε * s) - γ) / ε),
    ε * (-α * (g (β (ε * s)) - h (u * I (ε * s))) / ε)) with hg'def
  have hgd : ∀ t ∈ Ico 0 s₂, HasDerivWithinAt gt (g' t) (Ici t) t := by
    intro t ht
    have hτ := hscale t (Ico_subset_Icc_self ht)
    have hτT := hscale' t ht
    have hlogd : HasDerivWithinAt (fun τ => log (I τ)) ((c * S (ε * t) * β (ε * t) - γ) / ε)
        (Icc 0 T) (ε * t) := by
      have := (hsol.hasDerivWithinAt_infected _ hτ).log (hpos _ hτ).2.ne'
      have hIne := (hpos _ hτ).2.ne'
      convert this using 1
      field_simp
    have h1 := hasDerivWithinAt_comp_mul hε hτ.1 hτT
      ((hsol.hasDerivWithinAt_susceptible _ hτ).const_mul c)
    have h2 := hasDerivWithinAt_comp_mul hε hτ.1 hτT hlogd
    have h3 := hasDerivWithinAt_comp_mul hε hτ.1 hτT (hsol.hasDerivWithinAt_contactRate _ hτ)
    exact h1.prodMk (h2.prodMk h3)
  have hres : ∀ t ∈ Ico 0 s₂, gt t ∈ Metric.closedBall (f t) 1 →
      dist (g' t) (fastField g h γ α u (gt t)) ≤ ε * Mres := by
    intro t ht hmem
    have hτ := hscale t (Ico_subset_Icc_self ht)
    have hI := (hpos _ hτ).2
    have hb := hMres (gt t) (hball t (hsub₂ (Ico_subset_Icc_self ht)) hmem)
    simp only [gt, Real.norm_eq_abs, exp_log hI] at hb
    simp only [g', gt, fastField, exp_log hI, Prod.dist_eq, Real.dist_eq]
    have e2 : ε * ((c * S (ε * t) * β (ε * t) - γ) / ε) - (c * S (ε * t) * β (ε * t) - γ) = 0 := by
      field_simp; ring
    have e3 : ε * (-α * (g (β (ε * t)) - h (u * I (ε * t))) / ε) -
        -α * (g (β (ε * t)) - h (u * I (ε * t))) = 0 := by
      field_simp; ring
    rw [e2, e3, abs_zero, max_self]
    have e1 : |ε * (c * -(c * β (ε * t) * S (ε * t) * I (ε * t))) - 0| =
        ε * |c * (c * S (ε * t) * β (ε * t) * I (ε * t))| := by
      rw [sub_zero, abs_mul, abs_of_pos hε]
      congr 1
      rw [show c * -(c * β (ε * t) * S (ε * t) * I (ε * t)) =
        -(c * (c * S (ε * t) * β (ε * t) * I (ε * t))) by ring, abs_neg]
    rw [e1, max_eq_left (by positivity)]
    exact mul_le_mul_of_nonneg_left hb hε.le
  have hsmall' : gronwallBound 0 K (ε * Mres) s₂ < 1 := by
    rw [gronwallBound_zero_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (gronwallBound_mono le_rfl hMres0 K.2 hs₂.2) hε.le) hsmall
  have key := MathlibExt.Analysis.ODE.TubeBootstrap.tube_bootstrap
    (v := fun _ => fastField g h γ α u)
    (f := f) (g := gt) (g' := g') (K := K) (ε := ε * Mres) (δ := 0) (margin := 1) hs₂.1
    (mul_nonneg hε.le hMres0) one_pos hsmall'
    (fun t ht => hK.mono (hball t (hsub₂ ht))) (hfc.mono hsub₂)
    (fun t ht => ((hasDerivAt_const t σ₀).prodMk (hx t ht.1)).hasDerivWithinAt)
    hgc (fun t ht hmem => ⟨hgd t ht, hres t ht hmem⟩)
    (by simp [f, gt, hS0, hI0, hβ0])
  intro s hs
  obtain ⟨-, hdist⟩ := key s hs
  have hmono : gronwallBound 0 K (ε * Mres) s ≤ ε * gronwallBound 0 K Mres s₁ := by
    rw [← gronwallBound_zero_mul]
    exact gronwallBound_mono le_rfl (mul_nonneg hε.le hMres0) K.2 (hs.2.trans hs₂.2)
  have hd := hdist.trans hmono
  simp only [f, gt, Prod.dist_eq, Real.dist_eq] at hd
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_sub_comm]; exact (le_max_left _ _).trans hd
  · rw [abs_sub_comm]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  · rw [abs_sub_comm]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans hd

/-! ### The Tikhonov estimates -/

/-- For `u > 0`, `I > 0`, `c S` and `c S̄` in `[σlo, σhi]`, `|a| + |b| ≤ X` and
`|c S - c S̄| ≤ Y`, the distance of `(I, β)` from the quasi-steady state at `cs = c S̄` is at most
`e^{L0 + X} (X + ML Y) + X + |γ| / σlo² Y`. -/
private lemma dist_qss_le {σlo σhi ρ mg Mg mh Mh ML L0 : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) (hu : 0 < u) {c S Sb I β X Y : ℝ}
    (hI : 0 < I) (hK : c * S ∈ Icc σlo σhi) (hKb : c * Sb ∈ Icc σlo σhi)
    (hX : |log I - log (qssLevel g h γ (c * S) / u)| + |β - γ / (c * S)| ≤ X)
    (hY : |c * S - c * Sb| ≤ Y) :
    dist (I, β) (endemicInfected g h (c * Sb) γ u, γ / (c * Sb)) ≤
      exp (L0 + X) * (X + ML * Y) + X + |γ| / σlo ^ 2 * Y := by
  have hσ : 0 < c * S := lt_of_lt_of_le R.pos hK.1
  have hσb : 0 < c * Sb := lt_of_lt_of_le R.pos hKb.1
  have hJb := R.levelPos _ hKb
  set L := log (qssLevel g h γ (c * S) / u)
  set Lb := log (qssLevel g h γ (c * Sb) / u)
  set a := log I - L
  set b := β - γ / (c * S)
  have ha : |a| ≤ X := le_trans (le_add_of_nonneg_right (abs_nonneg b)) hX
  have hb : |b| ≤ X := le_trans (le_add_of_nonneg_left (abs_nonneg a)) hX
  have hX0 : 0 ≤ X := (abs_nonneg a).trans ha
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans hY
  have hLip := abs_log_qssLevel_sub_le R hK hKb
  have hML : 0 ≤ ML := by
    obtain ⟨L', -, hL'⟩ := R.logDeriv σlo ⟨le_rfl, R.le⟩
    exact (abs_nonneg _).trans hL'
  have hI' : I = exp (L + a) := by simp only [a]; rw [add_sub_cancel, exp_log hI]
  have hIe : endemicInfected g h (c * Sb) γ u = exp Lb := by
    simp only [Lb, endemicInfected]; rw [exp_log (div_pos hJb hu)]; rfl
  have h1 : |I - endemicInfected g h (c * Sb) γ u| ≤ exp (L0 + X) * (X + ML * Y) := by
    rw [hI', hIe]
    have hLa : L + a ≤ L0 + X := by
      linarith [le_abs_self L, R.logBound _ hK, le_abs_self a]
    have hLb : Lb ≤ L0 + X := by linarith [le_abs_self Lb, R.logBound _ hKb]
    have hexp : |exp (L + a) - exp Lb| ≤ exp (L0 + X) * |L + a - Lb| := by
      have := (convex_Iic (L0 + X)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := exp)
        (f' := exp) (fun z _ => (hasDerivAt_exp z).hasDerivWithinAt)
        (fun z hz => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos z)]; exact exp_le_exp.2 hz)
        hLb hLa
      simpa [Real.norm_eq_abs] using this
    refine hexp.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    calc |L + a - Lb| = |a + (L - Lb)| := by ring_nf
      _ ≤ |a| + |L - Lb| := abs_add_le _ _
      _ ≤ X + ML * Y := add_le_add ha (hLip.trans (mul_le_mul_of_nonneg_left hY hML))
  have h2 : |β - γ / (c * Sb)| ≤ X + |γ| / σlo ^ 2 * Y := by
    have e : β - γ / (c * Sb) = b + (γ / (c * S) - γ / (c * Sb)) := by simp only [b]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add hb ?_)
    have e2 : γ / (c * S) - γ / (c * Sb) = γ * (c * Sb - c * S) / ((c * S) * (c * Sb)) := by
      rw [div_sub_div _ _ hσ.ne' hσb.ne']; ring
    rw [e2, abs_div, abs_mul, abs_of_pos (mul_pos hσ hσb), abs_sub_comm]
    have hden : σlo ^ 2 ≤ c * S * (c * Sb) := by
      rw [sq]; exact mul_le_mul hK.1 hKb.1 R.pos.le hσ.le
    calc |γ| * |c * S - c * Sb| / (c * S * (c * Sb)) ≤ |γ| * Y / (c * S * (c * Sb)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY (abs_nonneg _))
            (by positivity)
      _ ≤ |γ| * Y / σlo ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by have := R.pos; positivity) hden
      _ = |γ| / σlo ^ 2 * Y := by ring
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have h3 : 0 ≤ exp (L0 + X) * (X + ML * Y) := by positivity
  have h4 : 0 ≤ |γ| / σlo ^ 2 * Y := by have := R.pos; positivity
  exact max_le (by linarith) (by linarith)

/-- For `u, c > 0`, along a solution `S̄` of the reduced slow equation on `[0, T]` with
`σ̄ = c S̄ ∈ [σlo, σhi]`, `|σ̄(τ) - σ̄(0)| ≤ c |γ| e^{L0} τ`. -/
private lemma abs_cSbar_sub_le {σlo σhi ρ mg Mg mh Mh ML L0 : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) (hu : 0 < u) {c T : ℝ} (hc : 0 < c)
    {Sbar : ℝ → ℝ}
    (hSbar : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Sbar
      (-(c * (γ / (c * Sbar τ)) * Sbar τ * endemicInfected g h (c * Sbar τ) γ u)) (Icc 0 T) τ)
    (hK : ∀ τ ∈ Icc 0 T, c * Sbar τ ∈ Icc σlo σhi) :
    ∀ τ ∈ Icc 0 T, |c * Sbar τ - c * Sbar 0| ≤ c * |γ| * exp L0 * τ := by
  intro τ hτ
  have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => c * Sbar s)
      (c * -(c * (γ / (c * Sbar s)) * Sbar s * endemicInfected g h (c * Sbar s) γ u))
      (Icc 0 T) s := fun s hs => (hSbar s hs).const_mul c
  have hb : ∀ s ∈ Icc 0 T,
      ‖c * -(c * (γ / (c * Sbar s)) * Sbar s * endemicInfected g h (c * Sbar s) γ u)‖ ≤
        c * |γ| * exp L0 := by
    intro s hs
    have hσ : 0 < c * Sbar s := lt_of_lt_of_le R.pos (hK s hs).1
    have hJ := R.levelPos _ (hK s hs)
    have hIe : endemicInfected g h (c * Sbar s) γ u =
        exp (log (qssLevel g h γ (c * Sbar s) / u)) := by
      rw [exp_log (div_pos hJ hu)]; rfl
    have hS : Sbar s ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hσ; exact lt_irrefl _ hσ
    have e : c * -(c * (γ / (c * Sbar s)) * Sbar s * endemicInfected g h (c * Sbar s) γ u) =
        -(c * γ * endemicInfected g h (c * Sbar s) γ u) := by
      field_simp
    rw [e, norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc, hIe,
      abs_of_pos (exp_pos _)]
    have := (le_abs_self _).trans (R.logBound _ (hK s hs))
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 this) (by positivity)
  have := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ
  simpa [Real.norm_eq_abs, abs_of_nonneg hτ.1] using this

/-- In the initial layer `τ ≤ ε s₁`: from the bounds of `phase1` at `τ` and
`|c S̄(τ) - σ₀| ≤ M_s τ`, bounds on `|S - S̄|`, on the distance of `(I, β)` from the quasi-steady
state at `cs = c S̄`, and on `|S|`, `|log I|` and `|β|`. -/
private lemma layer_estimates {σlo σhi ρ mg Mg mh Mh ML L0 : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) (hu : 0 < u) {c σ₀ C₁ Bx Ms s₁ ε τ : ℝ}
    (hc : 0 < c) (hεC₁ : ε * C₁ < 1) (hMs : 0 ≤ Ms) (hτs₁ : τ ≤ ε * s₁) {x : ℝ × ℝ}
    (hBx : ‖x‖ ≤ Bx) {S Sb I β : ℝ}
    (hS : 0 < S) (hI : 0 < I) (hKb : c * Sb ∈ Icc σlo σhi) (hSb : |c * Sb - σ₀| ≤ Ms * τ)
    (h1 : |c * S - σ₀| ≤ ε * C₁) (h2 : |log I - x.1| ≤ ε * C₁) (h3 : |β - x.2| ≤ ε * C₁) :
    |S - Sb| ≤ (C₁ + Ms * s₁) / c * ε ∧
      dist (I, β) (endemicInfected g h (c * Sb) γ u, γ / (c * Sb)) ≤
        exp (Bx + 1) + exp L0 + (Bx + 1 + |γ| / σlo) ∧
      |S| ≤ (|σ₀| + 1) / c ∧ |log I| ≤ Bx + 1 ∧ |β| ≤ Bx + 1 := by
  have hx1 : |x.1| ≤ Bx := (norm_fst_le x).trans hBx
  have hx2 : |x.2| ≤ Bx := (norm_snd_le x).trans hBx
  have hσb : 0 < c * Sb := lt_of_lt_of_le R.pos hKb.1
  have hlogI : |log I| ≤ Bx + 1 := by
    have := abs_sub_abs_le_abs_sub (log I) x.1
    linarith
  have hβ : |β| ≤ Bx + 1 := by
    have := abs_sub_abs_le_abs_sub β x.2
    linarith
  refine ⟨?_, ?_, ?_, hlogI, hβ⟩
  · have e : S - Sb = ((c * S - σ₀) - (c * Sb - σ₀)) / c := by field_simp; ring
    rw [e, abs_div, abs_of_pos hc, div_le_iff₀ hc]
    have := abs_sub (c * S - σ₀) (c * Sb - σ₀)
    have h4 : Ms * τ ≤ Ms * (ε * s₁) := mul_le_mul_of_nonneg_left hτs₁ hMs
    have e2 : (C₁ + Ms * s₁) / c * ε * c = ε * C₁ + Ms * (ε * s₁) := by field_simp
    rw [e2]
    linarith
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hJb := R.levelPos _ hKb
    have hIe : endemicInfected g h (c * Sb) γ u =
        exp (log (qssLevel g h γ (c * Sb) / u)) := by
      rw [exp_log (div_pos hJb hu)]; rfl
    have hIe' : 0 < endemicInfected g h (c * Sb) γ u := by rw [hIe]; exact exp_pos _
    have hA : |I - endemicInfected g h (c * Sb) γ u| ≤ exp (Bx + 1) + exp L0 := by
      have hIle : I ≤ exp (Bx + 1) := by
        rw [← exp_log hI]; exact exp_le_exp.2 ((le_abs_self _).trans hlogI)
      have hIele : endemicInfected g h (c * Sb) γ u ≤ exp L0 := by
        rw [hIe]; exact exp_le_exp.2 ((le_abs_self _).trans (R.logBound _ hKb))
      rw [abs_le]; constructor <;> linarith
    have hB : |β - γ / (c * Sb)| ≤ Bx + 1 + |γ| / σlo := by
      have h5 : |γ / (c * Sb)| ≤ |γ| / σlo := by
        rw [abs_div, abs_of_pos hσb]
        exact div_le_div_of_nonneg_left (abs_nonneg _) R.pos hKb.1
      have := abs_sub β (γ / (c * Sb))
      linarith
    have h6 : 0 ≤ exp (Bx + 1) + exp L0 := by positivity
    have h7 : 0 ≤ Bx + 1 + |γ| / σlo := by
      have := R.pos; have : 0 ≤ Bx := (norm_nonneg _).trans hBx
      positivity
    exact max_le (by linarith) (by linarith)
  · rw [abs_of_pos hS, le_div_iff₀ hc]
    have := abs_sub_abs_le_abs_sub (c * S) σ₀
    rw [abs_of_pos (mul_pos hc hS)] at this
    nlinarith

/-- After the initial layer `τ ≥ τ₁`: from the bounds of `phase2_simple` at `τ`, bounds on
`|S - S̄|`, on the distance of `(I, β)` from the quasi-steady state at `cs = c S̄`, and on `|S|`,
`|log I|` and `|β|`. -/
private lemma outer_estimates {σlo σhi ρ mg Mg mh Mh ML L0 : ℝ}
    (R : QssRegion g h γ u σlo σhi ρ mg Mg mh Mh ML L0) (hu : 0 < u) {c k CA CG CS ε τ τ₁ : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hCA : 0 ≤ CA) (hCG : 0 ≤ CG)
    (hτ : τ₁ ≤ τ) {S Sb I β : ℝ} (hS : 0 < S) (hI : 0 < I) (hK : c * S ∈ Icc σlo σhi)
    (hKb : c * Sb ∈ Icc σlo σhi) (hF : |c * S - c * Sb| ≤ CS * ε)
    (hlin : |log I - log (qssLevel g h γ (c * S) / u)| + |β - γ / (c * S)| ≤
      CA * exp (-(k * (τ - τ₁) / ε)) + CG * ε) :
    |S - Sb| ≤ CS / c * ε ∧
      dist (I, β) (endemicInfected g h (c * Sb) γ u, γ / (c * Sb)) ≤
        (exp (L0 + (CA + CG)) + 1) * CA * exp (-(k * (τ - τ₁) / ε)) +
          ((exp (L0 + (CA + CG)) + 1) * CG +
            (exp (L0 + (CA + CG)) * ML + |γ| / σlo ^ 2) * CS) * ε ∧
      |S| ≤ σhi / c ∧ |log I| ≤ L0 + (CA + CG) ∧ |β| ≤ |γ| / σlo + (CA + CG) := by
  have hCS : 0 ≤ CS := by
    have := (abs_nonneg _).trans hF
    exact nonneg_of_mul_nonneg_left this hε
  have hML : 0 ≤ ML := by
    obtain ⟨L', -, hL'⟩ := R.logDeriv σlo ⟨le_rfl, R.le⟩
    exact (abs_nonneg _).trans hL'
  have he : exp (-(k * (τ - τ₁) / ε)) ≤ 1 := by
    rw [exp_le_one_iff, neg_nonpos]
    exact div_nonneg (mul_nonneg hk.le (by linarith)) hε.le
  have hX0 : CA * exp (-(k * (τ - τ₁) / ε)) + CG * ε ≤ CA + CG := by
    have h1 : CA * exp (-(k * (τ - τ₁) / ε)) ≤ CA := mul_le_of_le_one_right hCA he
    have h2 : CG * ε ≤ CG := mul_le_of_le_one_right hCG hε1
    linarith
  set X := CA * exp (-(k * (τ - τ₁) / ε)) + CG * ε with hXdef
  have hX : 0 ≤ X := by positivity
  have hσ : 0 < c * S := lt_of_lt_of_le R.pos hK.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : S - Sb = (c * S - c * Sb) / c := by field_simp
    rw [e, abs_div, abs_of_pos hc, div_le_iff₀ hc]
    have e2 : CS / c * ε * c = CS * ε := by field_simp
    rw [e2]; exact hF
  · have hd := dist_qss_le R hu hI hK hKb hlin hF
    have hE : exp (L0 + X) ≤ exp (L0 + (CA + CG)) := exp_le_exp.2 (by linarith)
    have h1 : exp (L0 + X) * (X + ML * (CS * ε)) ≤
        exp (L0 + (CA + CG)) * (X + ML * (CS * ε)) :=
      mul_le_mul_of_nonneg_right hE (by positivity)
    have e : (exp (L0 + (CA + CG)) + 1) * CA * exp (-(k * (τ - τ₁) / ε)) +
        ((exp (L0 + (CA + CG)) + 1) * CG + (exp (L0 + (CA + CG)) * ML + |γ| / σlo ^ 2) * CS) *
          ε = exp (L0 + (CA + CG)) * (X + ML * (CS * ε)) + X + |γ| / σlo ^ 2 * (CS * ε) := by
      rw [hXdef]; ring
    rw [e]
    linarith
  · rw [abs_of_pos hS, le_div_iff₀ hc]; linarith [hK.2]
  · have ha : |log I - log (qssLevel g h γ (c * S) / u)| ≤ X :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) hlin
    have hL := R.logBound _ hK
    have := abs_sub_abs_le_abs_sub (log I) (log (qssLevel g h γ (c * S) / u))
    linarith
  · have hb : |β - γ / (c * S)| ≤ X := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hlin
    have h5 : |γ / (c * S)| ≤ |γ| / σlo := by
      rw [abs_div, abs_of_pos hσ]
      exact div_le_div_of_nonneg_left (abs_nonneg _) R.pos hK.1
    have := abs_sub_abs_le_abs_sub β (γ / (c * S))
    linarith

private lemma abs_div_sub_div_le {γ σ₁ σ₂ m : ℝ} (hm : 0 < m) (h₁ : m ≤ σ₁) (h₂ : m ≤ σ₂) :
    |γ / σ₁ - γ / σ₂| ≤ |γ| / m ^ 2 * |σ₁ - σ₂| := by
  have hσ₁ : 0 < σ₁ := lt_of_lt_of_le hm h₁
  have hσ₂ : 0 < σ₂ := lt_of_lt_of_le hm h₂
  have e : γ / σ₁ - γ / σ₂ = γ * (σ₂ - σ₁) / (σ₁ * σ₂) := by
    rw [div_sub_div _ _ hσ₁.ne' hσ₂.ne']; ring
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos hσ₁ hσ₂), abs_sub_comm σ₂ σ₁]
  have hden : m ^ 2 ≤ σ₁ * σ₂ := by rw [sq]; exact mul_le_mul h₁ h₂ hm.le hσ₁.le
  calc |γ| * |σ₁ - σ₂| / (σ₁ * σ₂) ≤ |γ| * |σ₁ - σ₂| / m ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = |γ| / m ^ 2 * |σ₁ - σ₂| := by ring

/-- Under the hypotheses of `tikhonov_approximation`: the estimates of that theorem for the
solutions of the full model on `[0, t]`, `t ≤ T`, with constants uniform in `t`, together with a
uniform bound on `|S|`, `|log I|` and `|β|`. -/
private lemma tikhonov_bounds {c : ℝ} (hc : 0 < c) (hα : 0 < α) (hu : 0 < u)
    (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0)) (hmono : StrictMono g)
    (hanti : StrictAntiOn h (Ici 0)) {T : ℝ} (hT : 0 < T) {Sbar : ℝ → ℝ}
    (hSbar : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Sbar
      (-(c * (γ / (c * Sbar τ)) * Sbar τ * endemicInfected g h (c * Sbar τ) γ u)) (Icc 0 T) τ)
    (hpos : ∀ τ ∈ Icc 0 T, 0 < Sbar τ)
    (hA4 : ∀ τ ∈ Icc 0 T, g (γ / (c * Sbar τ)) ∈ interior (h '' Ici 0))
    (hg' : ∀ τ ∈ Icc 0 T, 0 < deriv g (γ / (c * Sbar τ)))
    (hh' : ∀ τ ∈ Icc 0 T, deriv h (u * endemicInfected g h (c * Sbar τ) γ u) < 0)
    {I₀ β₀ : ℝ} (hI₀ : 0 < I₀) :
    ∃ ε₀ > 0, ∃ C κ B : ℝ, 0 < κ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, ∀ S I β : ℝ → ℝ,
      IsFullSolution g h c γ α u ε t S I β → S 0 = Sbar 0 → I 0 = I₀ → β 0 = β₀ →
      ∀ τ ∈ Icc 0 t, |S τ - Sbar τ| ≤ C * ε ∧
        dist (I τ, β τ) (endemicInfected g h (c * Sbar τ) γ u, γ / (c * Sbar τ)) ≤
          C * (exp (-(κ * τ / ε)) + ε) ∧
        |S τ| ≤ B ∧ |log (I τ)| ≤ B ∧ |β τ| ≤ B := by
  have hcontS : ContinuousOn Sbar (Icc 0 T) := fun τ hτ => (hSbar τ hτ).continuousWithinAt
  have hh'' : ∀ τ ∈ Icc 0 T, deriv h (qssLevel g h γ (c * Sbar τ)) < 0 := by
    intro τ hτ
    have := hh' τ hτ
    simp only [endemicInfected] at this
    rwa [mul_div_cancel₀ _ hu.ne'] at this
  obtain ⟨σlo, σhi, δ, ρ, mg, Mg, mh, Mh, ML, L0, hδ, R, hmargin⟩ :=
    exists_qssRegion (u := u) hg hh hanti hu hc hT.le hcontS hpos hA4 hg' hh''
  have hKb : ∀ τ ∈ Icc 0 T, c * Sbar τ ∈ Icc σlo σhi := fun τ hτ =>
    ⟨by linarith [(hmargin τ hτ).1], by linarith [(hmargin τ hτ).2]⟩
  have hML : 0 ≤ ML := by
    obtain ⟨L', -, hL'⟩ := R.logDeriv σlo ⟨le_rfl, R.le⟩
    exact (abs_nonneg _).trans hL'
  obtain ⟨r₁, hr₁, k, hk, CA, hCA0, hP2⟩ := phase2_simple hg hh hu hα hc R hSbar hδ hmargin
  -- the frozen fast solution
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = c * Sbar 0 := ⟨_, rfl⟩
  have hσ₀K : σ₀ ∈ Icc σlo σhi := hσ₀ ▸ hKb 0 hT0
  have hσ₀m : σ₀ ∈ Icc (σlo + δ) (σhi - δ) := hσ₀ ▸ hmargin 0 hT0
  have hσ₀pos : 0 < σ₀ := lt_of_lt_of_le R.pos hσ₀K.1
  have hJ₀ := R.levelPos σ₀ hσ₀K
  have hJe₀ := R.levelEq σ₀ hσ₀K
  obtain ⟨x, hx0, hxc, hxd⟩ := exists_logSolution (cs := σ₀) (γ := γ) hg hh hmono hanti hσ₀pos
    hα hu hJ₀ hJe₀ (y₀ := (log I₀, β₀)) le_rfl
  have hlim := logSolution_tendsto hg hh hmono hanti hσ₀pos hα hu hJ₀ hJe₀ hxc hxd
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) (r₁ / 2) (half_pos hr₁)
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = max N 0 := ⟨_, rfl⟩
  have hs₁0 : 0 ≤ s₁ := hs₁ ▸ le_max_right _ _
  have hxs₁ := hN s₁ (hs₁ ▸ le_max_left _ _)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hxs₁
  have hxs₁a : |(x s₁).1 - log (qssLevel g h γ σ₀ / u)| < r₁ / 2 :=
    lt_of_le_of_lt (le_max_left _ _) hxs₁
  have hxs₁b : |(x s₁).2 - γ / σ₀| < r₁ / 2 := lt_of_le_of_lt (le_max_right _ _) hxs₁
  obtain ⟨C₁, hC₁, hP1⟩ := phase1 (γ := γ) (α := α) hg hh hu (c := c) (σ₀ := σ₀)
    (fun s hs => hxd s hs) hs₁0
  obtain ⟨Bx, hBx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun s (hs : s ∈ Icc 0 s₁) => (hxd s hs.1).continuousAt.continuousWithinAt :
      ContinuousOn x (Icc 0 s₁))
  have hBx0 : 0 ≤ Bx := (norm_nonneg _).trans (hBx 0 ⟨le_rfl, hs₁0⟩)
  -- the slope of the reduced flow
  obtain ⟨Ms, hMs⟩ : ∃ Ms, Ms = c * |γ| * exp L0 := ⟨_, rfl⟩
  have hMs0 : 0 ≤ Ms := by rw [hMs]; positivity
  have hσbd : ∀ τ ∈ Icc 0 T, |c * Sbar τ - σ₀| ≤ Ms * τ := by
    intro τ hτ
    rw [hσ₀, hMs]
    exact abs_cSbar_sub_le R hu hc hSbar hKb τ hτ
  obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = C₁ + Ms * s₁ := ⟨_, rfl⟩
  have hE₁0 : 0 ≤ E₁ := by rw [hE₁]; positivity
  obtain ⟨ε₂, hε₂, CS, hCS0, CG, hCG0, hP2'⟩ := hP2 E₁ hE₁0
  -- the constants
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = C₁ * (1 + ML + |γ| / σlo ^ 2) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; have := R.pos; positivity
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀, ε₀ = min (min ε₂ 1) (min (1 / (C₁ + 1))
      (min (δ / (C₁ + 1)) (r₁ / 2 / (Λ + 1)))) := ⟨_, rfl⟩
  have hε₀pos : 0 < ε₀ := by
    rw [hε₀]
    exact lt_min (lt_min hε₂ one_pos) (lt_min (by positivity) (lt_min (by positivity)
      (by positivity)))
  have hL0 : 0 ≤ L0 := (abs_nonneg _).trans (R.logBound σlo ⟨le_rfl, R.le⟩)
  have hσhi : 0 < σhi := lt_of_lt_of_le R.pos R.le
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = exp (Bx + 1) + exp L0 + (Bx + 1 + |γ| / σlo) := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, D₁ = exp (L0 + (CA + CG)) + 1 := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D₂, D₂ = (exp (L0 + (CA + CG)) * ML + |γ| / σlo ^ 2) * CS := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by rw [hM₁]; have := R.pos; positivity
  have hD₁0 : 0 ≤ D₁ := by rw [hD₁]; positivity
  have hD₂0 : 0 ≤ D₂ := by rw [hD₂]; have := R.pos; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = E₁ / c + CS / c + M₁ * exp (k * s₁) + D₁ * CA * exp (k * s₁) +
      (D₁ * CG + D₂) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (|σ₀| + 1) / c + σhi / c + (Bx + 1) + (L0 + (CA + CG)) +
      (|γ| / σlo + (CA + CG)) := ⟨_, rfl⟩
  have hp1 : 0 ≤ E₁ / c := by positivity
  have hp2 : 0 ≤ CS / c := by positivity
  have hp3 : 0 ≤ M₁ * exp (k * s₁) := by positivity
  have hp4 : 0 ≤ D₁ * CA * exp (k * s₁) := by positivity
  have hp5 : 0 ≤ D₁ * CG + D₂ := by positivity
  have hq1 : 0 ≤ (|σ₀| + 1) / c := by positivity
  have hq2 : 0 ≤ σhi / c := by positivity
  have hq3 : 0 ≤ Bx + 1 := by positivity
  have hq4 : 0 ≤ L0 + (CA + CG) := by positivity
  have hq5 : 0 ≤ |γ| / σlo + (CA + CG) := by have := R.pos; positivity
  have hCE : E₁ / c ≤ C := by rw [hC]; linarith
  have hCS' : CS / c ≤ C := by rw [hC]; linarith
  have hCM : M₁ * exp (k * s₁) ≤ C := by rw [hC]; linarith
  have hCD : D₁ * CA * exp (k * s₁) ≤ C := by rw [hC]; linarith
  have hCG' : D₁ * CG + D₂ ≤ C := by rw [hC]; linarith
  have hB1 : (|σ₀| + 1) / c ≤ B := by rw [hB]; linarith
  have hB2 : σhi / c ≤ B := by rw [hB]; linarith
  have hB3 : Bx + 1 ≤ B := by rw [hB]; linarith
  have hB4 : L0 + (CA + CG) ≤ B := by rw [hB]; linarith
  have hB5 : |γ| / σlo + (CA + CG) ≤ B := by rw [hB]; linarith
  refine ⟨ε₀, hε₀pos, C, k, B, hk, ?_⟩
  intro ε hε t ht S I β hsol hS0 hI0 hβ0 τ hτ
  have hε0 := hε.1
  have hm1 : ε₀ ≤ ε₂ := by
    rw [hε₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : ε₀ ≤ 1 := by
    rw [hε₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : ε₀ ≤ 1 / (C₁ + 1) := by
    rw [hε₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hm4 : ε₀ ≤ δ / (C₁ + 1) := by
    rw [hε₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm5 : ε₀ ≤ r₁ / 2 / (Λ + 1) := by
    rw [hε₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεε₂ : ε < ε₂ := lt_of_lt_of_le hε.2 hm1
  have hε1 : ε ≤ 1 := hε.2.le.trans hm2
  have hεa : ε ≤ 1 / (C₁ + 1) := hε.2.le.trans hm3
  have hεb : ε ≤ δ / (C₁ + 1) := hε.2.le.trans hm4
  have hεc : ε ≤ r₁ / 2 / (Λ + 1) := hε.2.le.trans hm5
  have hεC₁ : ε * C₁ < 1 := by
    have := mul_le_mul_of_nonneg_right hεa hC₁
    have h2 : 1 / (C₁ + 1) * C₁ < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
    linarith
  have hεC₁δ : ε * C₁ < δ := by
    have := mul_le_mul_of_nonneg_right hεb hC₁
    have h2 : δ / (C₁ + 1) * C₁ < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hεΛ : ε * Λ < r₁ / 2 := by
    have := mul_le_mul_of_nonneg_right hεc hΛ0
    have h2 : r₁ / 2 / (Λ + 1) * Λ < r₁ / 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
  have hSpos : 0 < S 0 := by rw [hS0]; exact hpos 0 hT0
  have hposSI := hsol.pos hSpos (by rw [hI0]; exact hI₀)
  have hS0' : c * S 0 = σ₀ := by rw [hS0, hσ₀]
  have hI0' : log (I 0) = (x 0).1 := by rw [hI0, hx0]
  have hβ0' : β 0 = (x 0).2 := by rw [hβ0, hx0]
  obtain ⟨hSτ, hIτ⟩ := hposSI τ hτ
  have hexp0 : 0 < exp (-(k * τ / ε)) := exp_pos _
  rcases le_or_gt τ (ε * s₁) with hτs | hτs
  · -- in the initial layer
    obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = min s₁ (t / ε) := ⟨_, rfl⟩
    have hs₂0 : 0 ≤ s₂ := by rw [hs₂]; exact le_min hs₁0 (div_nonneg (ht.1) hε0.le)
    have hs₂s₁ : s₂ ≤ s₁ := by rw [hs₂]; exact min_le_left _ _
    have hεs₂ : ε * s₂ ≤ t := by
      rw [hs₂]
      calc ε * min s₁ (t / ε) ≤ ε * (t / ε) := mul_le_mul_of_nonneg_left (min_le_right _ _) hε0.le
        _ = t := by field_simp
    have hs : τ / ε ∈ Icc 0 s₂ := by
      refine ⟨div_nonneg hτ.1 hε0.le, ?_⟩
      rw [hs₂]
      refine le_min ?_ ?_
      · rw [div_le_iff₀ hε0]; linarith
      · exact div_le_div_of_nonneg_right hτ.2 hε0.le
    have hετ : ε * (τ / ε) = τ := by field_simp
    obtain ⟨h1, h2, h3⟩ := hP1 ε t hε0 hεC₁ S I β hsol hposSI hS0' hI0' hβ0' s₂
      ⟨hs₂0, hs₂s₁⟩ hεs₂ (τ / ε) hs
    rw [hετ] at h1 h2 h3
    have hBxs := hBx (τ / ε) ⟨hs.1, hs.2.trans hs₂s₁⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := layer_estimates (Sb := Sbar τ) R hu hc hεC₁ hMs0 hτs hBxs hSτ
      hIτ (hKb τ hτT) (hσbd τ hτT) h1 h2 h3
    rw [← hE₁] at e1
    have hlayer : 1 ≤ exp (k * s₁) * exp (-(k * τ / ε)) := by
      rw [← exp_add]
      apply one_le_exp
      have : k * τ / ε ≤ k * s₁ := by
        rw [div_le_iff₀ hε0]
        have := mul_le_mul_of_nonneg_left hτs hk.le
        linarith
      linarith
    refine ⟨e1.trans (mul_le_mul_of_nonneg_right hCE hε0.le), ?_, e3.trans hB1,
      e4.trans hB3, e5.trans hB3⟩
    rw [← hM₁] at e2
    calc _ ≤ M₁ := e2
      _ ≤ M₁ * exp (k * s₁) * exp (-(k * τ / ε)) := by
        rw [mul_assoc]; exact le_mul_of_one_le_right hM₁0 hlayer
      _ ≤ M₁ * exp (k * s₁) * (exp (-(k * τ / ε)) + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) hp3
      _ ≤ C * (exp (-(k * τ / ε)) + ε) := mul_le_mul_of_nonneg_right hCM (by positivity)
  · -- after the initial layer
    have hτ₁0 : 0 ≤ ε * s₁ := mul_nonneg hε0.le hs₁0
    have hτ₁t : ε * s₁ ≤ t := hτs.le.trans hτ.2
    have hτ₁T : ε * s₁ ∈ Icc 0 T := ⟨hτ₁0, hτ₁t.trans ht.2⟩
    obtain ⟨h1, h2, h3⟩ := hP1 ε t hε0 hεC₁ S I β hsol hposSI hS0' hI0' hβ0' s₁
      ⟨hs₁0, le_rfl⟩ hτ₁t s₁ ⟨hs₁0, le_rfl⟩
    have hK1 : c * S (ε * s₁) ∈ Icc σlo σhi := by
      have := abs_le.1 (h1.trans hεC₁δ.le)
      exact ⟨by linarith [hσ₀m.1], by linarith [hσ₀m.2]⟩
    have hΛ' : ε * C₁ + ML * (ε * C₁) + |γ| / σlo ^ 2 * (ε * C₁) = ε * Λ := by
      rw [hΛ]; ring
    have hΛ'' : 0 ≤ |γ| / σlo ^ 2 * (ε * C₁) := by have := R.pos; positivity
    have hMLε : 0 ≤ ML * (ε * C₁) := by positivity
    have h1a : |log (I (ε * s₁)) - log (qssLevel g h γ (c * S (ε * s₁)) / u)| ≤ r₁ := by
      have e : log (I (ε * s₁)) - log (qssLevel g h γ (c * S (ε * s₁)) / u) =
          (log (I (ε * s₁)) - (x s₁).1) + ((x s₁).1 - log (qssLevel g h γ σ₀ / u)) +
            (log (qssLevel g h γ σ₀ / u) - log (qssLevel g h γ (c * S (ε * s₁)) / u)) := by
        ring
      have hL2 : |log (qssLevel g h γ σ₀ / u) - log (qssLevel g h γ (c * S (ε * s₁)) / u)| ≤
          ML * (ε * C₁) := by
        refine (abs_log_qssLevel_sub_le R hσ₀K hK1).trans (mul_le_mul_of_nonneg_left ?_ hML)
        rw [abs_sub_comm]; exact h1
      rw [e]
      have := abs_add_three (log (I (ε * s₁)) - (x s₁).1)
        ((x s₁).1 - log (qssLevel g h γ σ₀ / u))
        (log (qssLevel g h γ σ₀ / u) - log (qssLevel g h γ (c * S (ε * s₁)) / u))
      linarith [hxs₁a.le]
    have h1b : |β (ε * s₁) - γ / (c * S (ε * s₁))| ≤ r₁ := by
      have e : β (ε * s₁) - γ / (c * S (ε * s₁)) = (β (ε * s₁) - (x s₁).2) +
          ((x s₁).2 - γ / σ₀) + (γ / σ₀ - γ / (c * S (ε * s₁))) := by ring
      have hL2 : |γ / σ₀ - γ / (c * S (ε * s₁))| ≤ |γ| / σlo ^ 2 * (ε * C₁) := by
        refine (abs_div_sub_div_le R.pos hσ₀K.1 hK1.1).trans
          (mul_le_mul_of_nonneg_left ?_ (by have := R.pos; positivity))
        rw [abs_sub_comm]; exact h1
      rw [e]
      have := abs_add_three (β (ε * s₁) - (x s₁).2) ((x s₁).2 - γ / σ₀)
        (γ / σ₀ - γ / (c * S (ε * s₁)))
      linarith [hxs₁b.le]
    have h1f : |c * S (ε * s₁) - c * Sbar (ε * s₁)| ≤ ε * E₁ := by
      have e : c * S (ε * s₁) - c * Sbar (ε * s₁) =
          (c * S (ε * s₁) - σ₀) - (c * Sbar (ε * s₁) - σ₀) := by ring
      rw [e]
      have := abs_sub (c * S (ε * s₁) - σ₀) (c * Sbar (ε * s₁) - σ₀)
      have h4 := hσbd (ε * s₁) hτ₁T
      have e2 : ε * E₁ = ε * C₁ + Ms * (ε * s₁) := by rw [hE₁]; ring
      linarith
    obtain ⟨hK, hF, hlin⟩ := hP2' ε ⟨hε0, hεε₂⟩ t ht.2 S I β hsol hposSI (ε * s₁)
      ⟨hτ₁0, hτ₁t⟩ h1f h1a h1b τ ⟨hτs.le, hτ.2⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := outer_estimates R hu hc hk hε0 hε1 hCA0 hCG0 hτs.le hSτ hIτ
      hK (hKb τ hτT) hF hlin
    rw [← hD₁, ← hD₂] at e2
    have hexp : exp (-(k * (τ - ε * s₁) / ε)) = exp (k * s₁) * exp (-(k * τ / ε)) := by
      rw [← exp_add]; congr 1; field_simp; ring
    rw [hexp] at e2
    refine ⟨e1.trans (mul_le_mul_of_nonneg_right hCS' hε0.le), ?_, e3.trans hB2,
      e4.trans hB4, e5.trans hB5⟩
    have h6 := mul_le_mul_of_nonneg_right hCD hexp0.le
    have h7 := mul_le_mul_of_nonneg_right hCG' hε0.le
    calc _ ≤ D₁ * CA * (exp (k * s₁) * exp (-(k * τ / ε))) + (D₁ * CG + D₂) * ε := e2
      _ = D₁ * CA * exp (k * s₁) * exp (-(k * τ / ε)) + (D₁ * CG + D₂) * ε := by ring
      _ ≤ C * exp (-(k * τ / ε)) + C * ε := add_le_add h6 h7
      _ = C * (exp (-(k * τ / ε)) + ε) := by ring

/-! ### Existence for the full model -/

/-- The full model in the coordinates `(S, log I, β)`. -/
private noncomputable def fullLogField (g h : ℝ → ℝ) (c γ α u ε : ℝ) (y : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  (-(c * y.2.2 * y.1 * exp y.2.1), (c * y.1 * y.2.2 - γ) / ε,
    -α * (g y.2.2 - h (u * exp y.2.1)) / ε)

private lemma contDiff_fullLogField (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hu : 0 < u) {c ε : ℝ} : ContDiff ℝ 1 (fullLogField g h c γ α u ε) := by
  unfold fullLogField
  have h1 : ContDiff ℝ 1 fun y : ℝ × ℝ × ℝ => g y.2.2 :=
    hg.comp (contDiff_snd.comp contDiff_snd)
  have h2 : ContDiff ℝ 1 fun y : ℝ × ℝ × ℝ => h (u * exp y.2.1) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact (hh.contDiffAt (Ici_mem_nhds (by positivity : 0 < u * exp y.2.1))).comp y
      (contDiff_const.mul (contDiff_exp.comp (contDiff_fst.comp contDiff_snd))).contDiffAt
  have h3 : ContDiff ℝ 1 fun y : ℝ × ℝ × ℝ => c * y.2.2 * y.1 * exp y.2.1 :=
    ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).mul contDiff_fst).mul
      (contDiff_exp.comp (contDiff_fst.comp contDiff_snd))
  have h4 : ContDiff ℝ 1 fun y : ℝ × ℝ × ℝ => (c * y.1 * y.2.2 - γ) / ε :=
    (((contDiff_const.mul contDiff_fst).mul (contDiff_snd.comp contDiff_snd)).sub
      contDiff_const).div_const ε
  exact h3.neg.prodMk (h4.prodMk ((contDiff_const.mul (h1.sub h2)).div_const ε))

/-- A solution of the full model in the coordinates `(S, log I, β)` is a solution of the full
model. -/
private lemma isFullSolution_of_log {c ε t : ℝ} {y : ℝ → ℝ × ℝ × ℝ}
    (hy : ∀ τ ∈ Icc 0 t, HasDerivAt y (fullLogField g h c γ α u ε (y τ)) τ) :
    IsFullSolution g h c γ α u ε t (fun τ => (y τ).1) (fun τ => exp (y τ).2.1)
      (fun τ => (y τ).2.2) := by
  have h1 : ∀ τ ∈ Icc 0 t, HasDerivAt (fun τ => (y τ).1)
      (fullLogField g h c γ α u ε (y τ)).1 τ := fun τ hτ => by
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := y τ)).comp_hasDerivAt τ (hy τ hτ)
  have h2 : ∀ τ ∈ Icc 0 t, HasDerivAt (fun τ => (y τ).2.1)
      (fullLogField g h c γ α u ε (y τ)).2.1 τ := fun τ hτ => by
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := (y τ).2)).comp_hasDerivAt τ
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := y τ)).comp_hasDerivAt τ (hy τ hτ))
  have h3 : ∀ τ ∈ Icc 0 t, HasDerivAt (fun τ => (y τ).2.2)
      (fullLogField g h c γ α u ε (y τ)).2.2 τ := fun τ hτ => by
    exact (hasFDerivAt_snd (𝕜 := ℝ) (p := (y τ).2)).comp_hasDerivAt τ
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := y τ)).comp_hasDerivAt τ (hy τ hτ))
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · exact (h1 τ hτ).hasDerivWithinAt.congr_deriv (by simp only [fullLogField])
  · exact ((h2 τ hτ).exp).hasDerivWithinAt.congr_deriv (by simp only [fullLogField]; ring)
  · exact (h3 τ hτ).hasDerivWithinAt.congr_deriv (by simp only [fullLogField])

/-- For `g` `C¹`, `h` `C¹` on `[0, ∞)`, `u > 0`, `T ≥ 0` and `I₀ > 0`: if every solution of the
full model on `[0, t]`, `t ∈ [0, T]`, from `(S₀, I₀, β₀)` has `|S|, |log I|, |β| ≤ B`, then the
full model has a solution on `[0, T]` from `(S₀, I₀, β₀)`. -/
private lemma exists_isFullSolution (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hu : 0 < u) {c ε T : ℝ} (hT : 0 ≤ T) {S₀ I₀ β₀ B : ℝ} (hI₀ : 0 < I₀)
    (hbound : ∀ t ∈ Icc 0 T, ∀ S I β : ℝ → ℝ, IsFullSolution g h c γ α u ε t S I β →
      S 0 = S₀ → I 0 = I₀ → β 0 = β₀ → ∀ τ ∈ Icc 0 t,
        |S τ| ≤ B ∧ |log (I τ)| ≤ B ∧ |β τ| ≤ B) :
    ∃ S I β : ℝ → ℝ, IsFullSolution g h c γ α u ε T S I β ∧ S 0 = S₀ ∧ I 0 = I₀ ∧ β 0 = β₀ := by
  have hF := (contDiff_fullLogField (γ := γ) (α := α) hg hh hu (c := c)
    (ε := ε)).locallyLipschitz
  obtain ⟨Iv, y, hy0, -, hIv0, hIv, hy, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
      (fun p => fullLogField g h c γ α u ε p.2) 0 (S₀, log I₀, β₀) isOpen_univ trivial
      (hF.continuous.comp continuous_snd).continuousOn fun p _ => by
        obtain ⟨L, s, hs, hL⟩ := hF p.2
        exact ⟨L, univ ×ˢ s, prod_mem_nhds univ_mem hs,
          fun t y z hy hz => hL.dist_le_mul y hy.1.2 z hz.1.2⟩
  have hsol : ∀ t, Icc 0 t ⊆ Iv → IsFullSolution g h c γ α u ε t (fun τ => (y τ).1)
      (fun τ => exp (y τ).2.1) (fun τ => (y τ).2.2) := fun t ht =>
    isFullSolution_of_log fun τ hτ => (hy τ (ht hτ)).2
  have hinit : (y 0).1 = S₀ ∧ exp (y 0).2.1 = I₀ ∧ (y 0).2.2 = β₀ := by
    rw [hy0]; exact ⟨rfl, exp_log hI₀, rfl⟩
  have hTI : T ∈ Iv := by
    by_contra hTI
    obtain ⟨⟨d, hd, hexitd⟩, -⟩ :=
      hexit (Icc 0 T ×ˢ Metric.closedBall 0 B) (isCompact_Icc.prod (isCompact_closedBall _ _))
        (subset_univ _)
    have hm : max d 0 ∈ Iv := by
      rcases max_cases d 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact hd
      · exact hIv0
    have hmT : max d 0 ≤ T := by
      by_contra h
      exact hTI (hIv 0 hIv0 _ hm ⟨hT, (not_le.mp h).le⟩)
    have hsub : Icc 0 (max d 0) ⊆ Iv := hIv 0 hIv0 _ hm
    obtain ⟨b1, b2, b3⟩ := hbound (max d 0) ⟨le_max_right _ _, hmT⟩ _ _ _ (hsol _ hsub)
      hinit.1 hinit.2.1 hinit.2.2 (max d 0) ⟨le_max_right _ _, le_rfl⟩
    rw [log_exp] at b2
    refine hexitd _ hm (le_max_left _ _) ⟨⟨le_max_right _ _, hmT⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le b1 (max_le b2 b3)
  exact ⟨_, _, _, hsol T (hIv 0 hIv0 T hTI), hinit.1, hinit.2.1, hinit.2.2⟩

/-! ### The Tikhonov approximation -/

/-- **Tikhonov approximation of the adaptive-contact-rate SIR model on a finite window.** Let
`c, γ, α, u > 0`, let `g : ℝ → ℝ` be `C¹` and strictly increasing on `ℝ`, and let `h : ℝ → ℝ` be
`C¹` and strictly decreasing on `[0, ∞)`. Let `T > 0` and let `S̄` solve the reduced slow equation
`S̄' = -c β_e S̄ I_e` on `[0, T]` (derivatives within `[0, T]`), where at `cs = c S̄`,
`β_e = γ / cs` and `I_e = h⁻¹(g(γ / cs)) / u` (`endemicInfected`), and suppose that for every
`τ ∈ [0, T]`: `S̄(τ) > 0`, (A4) holds at `cs = c S̄(τ)` (`g(γ / cs)` lies in the interior of
`h '' [0, ∞)`), `g'(γ / cs) > 0` and `h'(u I_e) < 0`. Then for every `I₀ > 0` and `β₀` there are
`ε₀ > 0`, `C` and `κ > 0` such that for every `ε ∈ (0, ε₀)` the full model in slow time
(`IsFullSolution`: `S̃' = -c β S̃ I`, `ε I' = (c S̃ β - γ) I`, `ε β' = -α (g(β) - h(u I))`) has a
solution on `[0, T]` with initial state `(S̄(0), I₀, β₀)`, and every such solution satisfies, for
every `τ ∈ [0, T]`, `|S̃(τ) - S̄(τ)| ≤ C ε` and
`dist ((I(τ), β(τ)), (I_e, β_e)) ≤ C (e^{-κ τ / ε} + ε)` (maximum distance), with `(I_e, β_e)`
taken at `cs = c S̄(τ)`. This bounds only the distance from the quasi-steady state, and `ε₀`, `C`
and `κ` depend on `(I₀, β₀)`; it does not compare `(I, β)` with a solution of the reduced model
during the initial layer.

Source: Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2, Section III.C: a weaker form of
Proposition 2, for the slow-time model (8) and the reduced slow equation (9), which the source
derives from Khalil, Nonlinear Systems, 3rd ed., Theorem 11.1, and its Theorem 1. Proposition 2
states, with one `ε*` for all initial values `(I₀, β₀)`, that `S̃ - S̄ = O(ε)` and that `I` and
`β` are within `O(ε)` of the solution of the reduced model (6) taken at the fast time `τ / ε`,
uniformly on `[0, T]`, the initial layer included; this theorem does not state that comparison or
that uniformity. The derivative conditions are not stated in the source, and the existence of
solutions is standard; not stated in the cited source. -/
theorem tikhonov_approximation {c : ℝ} (hc : 0 < c) (hα : 0 < α) (hu : 0 < u)
    (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0)) (hmono : StrictMono g)
    (hanti : StrictAntiOn h (Ici 0)) {T : ℝ} (hT : 0 < T) {Sbar : ℝ → ℝ}
    (hSbar : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Sbar
      (-(c * (γ / (c * Sbar τ)) * Sbar τ * endemicInfected g h (c * Sbar τ) γ u)) (Icc 0 T) τ)
    (hpos : ∀ τ ∈ Icc 0 T, 0 < Sbar τ)
    (hA4 : ∀ τ ∈ Icc 0 T, g (γ / (c * Sbar τ)) ∈ interior (h '' Ici 0))
    (hg' : ∀ τ ∈ Icc 0 T, 0 < deriv g (γ / (c * Sbar τ)))
    (hh' : ∀ τ ∈ Icc 0 T, deriv h (u * endemicInfected g h (c * Sbar τ) γ u) < 0)
    {I₀ β₀ : ℝ} (hI₀ : 0 < I₀) :
    ∃ ε₀ > 0, ∃ C κ : ℝ, 0 < κ ∧ ∀ ε ∈ Ioo 0 ε₀,
      (∃ S I β : ℝ → ℝ, IsFullSolution g h c γ α u ε T S I β ∧ S 0 = Sbar 0 ∧ I 0 = I₀ ∧
        β 0 = β₀) ∧
      ∀ S I β : ℝ → ℝ, IsFullSolution g h c γ α u ε T S I β → S 0 = Sbar 0 → I 0 = I₀ →
        β 0 = β₀ → ∀ τ ∈ Icc 0 T, |S τ - Sbar τ| ≤ C * ε ∧
          dist (I τ, β τ) (endemicInfected g h (c * Sbar τ) γ u, γ / (c * Sbar τ)) ≤
            C * (exp (-(κ * τ / ε)) + ε) := by
  obtain ⟨ε₀, hε₀, C, κ, B, hκ, hbd⟩ := tikhonov_bounds hc hα hu hg hh hmono hanti hT hSbar hpos
    hA4 hg' hh' hI₀
  refine ⟨ε₀, hε₀, C, κ, hκ, fun ε hε => ⟨?_, fun S I β hsol hS0 hI0 hβ0 τ hτ =>
    ⟨(hbd ε hε T ⟨hT.le, le_rfl⟩ S I β hsol hS0 hI0 hβ0 τ hτ).1,
      (hbd ε hε T ⟨hT.le, le_rfl⟩ S I β hsol hS0 hI0 hβ0 τ hτ).2.1⟩⟩⟩
  exact exists_isFullSolution hg hh hu hT.le hI₀ fun t ht S I β hsol hS0 hI0 hβ0 τ hτ =>
    (hbd ε hε t ht S I β hsol hS0 hI0 hβ0 τ hτ).2.2

/-! ### The main theorem -/

/-- **Contact-rate regulation in the adaptive-contact-rate SIR model.**
Let `cs, γ, α, u > 0`, let `g : ℝ → ℝ` be `C¹` and strictly increasing on `ℝ`, and let `h : ℝ → ℝ`
be `C¹` and strictly decreasing on `[0, ∞)`. Consider the reduced model `I' = (cs β - γ) I`,
`β' = -α (g(β) - h(u I))` (`IsSolution`), with field `F = vectorField` on `Fin 2 → ℝ`; distances
between states `(I, β)` are maximum distances. Items 2, 4 and 5 below form the second conjunct
of the statement, under (A4), and item 3 the third.

1. (Disease-free states.) Suppose that `F` vanishes at some `(I, β)` with `I > 0`. Then at every
   `(0, βd)` where `F` vanishes, `F` has, within the half-space `I ≥ 0`, the Jacobian matrix
   `[[cs βd - γ, 0], [α u h'(0), -α g'(βd)]]` (`jacobian`, with `h'(0)` the derivative of `h`
   within `[0, ∞)`), and `cs βd - γ` is positive and is an eigenvalue of that matrix (a point of
   the spectrum of its complexification). For every `κ` with `0 < κ < cs βd - γ`, with
   `r = (cs βd - γ - κ) / cs`: every solution with `I(0) > 0` has `I(0) e^{κ T} ≤ I(T)` whenever
   it stays within `r` of `(0, βd)` on `[0, T]`, and is farther than `r` from `(0, βd)` at some
   time `t ≥ 0`; and for every `δ > 0` some solution starts within `δ` of `(0, βd)` and is
   farther than `r` from it at some time `t ≥ 0`.
2. (The endemic state.) Assume (A4): `g(γ / cs)` lies in the interior of `h '' [0, ∞)`. Let
   `I_e = h⁻¹(g(γ / cs)) / u` (`endemicInfected`, with `h⁻¹ = Function.invFunOn h (Ici 0)`).
   Then `I_e > 0`, `γ / cs > 0` and `h(u I_e) = g(γ / cs)`; a state `(I, β)` with `I > 0` is a
   zero of `F` iff it is `(I_e, γ / cs)`; through every `(I₀, β₀)` with `I₀ > 0` there is a
   solution; two solutions with the same initial state and `I(0) > 0` agree for `t ≥ 0`; a
   solution with `I(0) > 0` has `I(t) > 0` for `t ≥ 0`; `(I_e, γ / cs)` is Lyapunov stable (for
   every `ε > 0` there is `δ > 0` such that every solution starting within `δ` of it stays within
   `ε` of it for `t ≥ 0`) and attracts every solution with `I(0) > 0`; and if moreover
   `g'(γ / cs) > 0` and `h'(u I_e) < 0`, there are `δ, C, μ > 0` such that every solution starting
   within `δ` of `(I_e, γ / cs)` is within `C e^{-μ t}` times its initial distance of it at every
   `t ≥ 0`.
3. (Singular perturbation.) Let `c, T > 0` and let `S̄` solve the reduced slow equation
   `S̄' = -c β_e S̄ I_e` on `[0, T]` (derivatives within `[0, T]`), where `β_e = γ / cs` and
   `I_e` is taken at `cs = c S̄`, and suppose that for every `τ ∈ [0, T]`, `S̄(τ) > 0` and, at
   `cs = c S̄(τ)`, (A4), `g'(γ / cs) > 0` and `h'(u I_e) < 0` hold. Then for every `I₀ > 0` and
   `β₀` there are `ε₀ > 0`, `C` and `κ > 0` such that for every `ε ∈ (0, ε₀)` the full model in
   slow time (`IsFullSolution`, `S̃' = -c β S̃ I`, `ε I' = (c S̃ β - γ) I`,
   `ε β' = -α (g(β) - h(u I))`) has a solution on `[0, T]` with initial state `(S̄(0), I₀, β₀)`,
   and every such solution satisfies, for every `τ ∈ [0, T]`, `|S̃(τ) - S̄(τ)| ≤ C ε` and
   `dist ((I(τ), β(τ)), (I_e, γ / cs)) ≤ C (e^{-κ τ / ε} + ε)` at `cs = c S̄(τ)`. This is weaker
   than the source's Tikhonov statement, Proposition 2, which compares `(I, β)` with the solution
   of the reduced model on the fast time scale to within `O(ε)` on all of `[0, T]`, the initial
   layer included, with one `ε*` for all initial values.
4. (Adaptation and fold-change detection.) Under (A4), for every `u' > 0` the contact rate of
   every solution with perception parameter `u'` and `I(0) > 0` tends to `γ / cs`. For
   `u₁, u₂, q > 0`, a solution with perception parameter `q u₁` starting at
   `(h⁻¹(g(γ / cs)) / u₁, γ / cs)`, the steady state for `u₁`, and a solution with perception
   parameter `q u₂` starting at `(h⁻¹(g(γ / cs)) / u₂, γ / cs)` have the same contact rate at
   every `t ≥ 0`.
5. (Set point.) Under (A4), for every `I* > 0` the parameter `u* = h⁻¹(g(γ / cs)) / I*` is
   positive and its endemic infective level `h⁻¹(g(γ / cs)) / u*` is `I*`.

Source: Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2. The model is (6) of Section III.A.
Item 1 is Proposition 1 (Section III.A), stated as exponential instability of the disease-free
state, which its proof derives from the eigenvalue `cs βd - γ > 0` of the Jacobian. Item 2 is
Theorem 1 (Section III.B), which states uniqueness, global asymptotic stability and local
exponential stability under (A1)–(A4) alone; the positivity of `I` is part of the source's
statement in Section III.A that (6) is positive, i.e., that the orthant is forward invariant,
whose part about `β` is false: a solution with `I(0) > 0` and `β(0) ≥ 0` can reach `β < 0`.
Item 3 is a weaker form of Proposition 2 (Section III.C), for the slow-time model (8) and the
reduced slow equation (9), which the source derives from Khalil, Nonlinear Systems, 3rd ed.,
Theorem 11.1, and its Theorem 1; see `tikhonov_approximation` for what Proposition 2 states
beyond item 3. The derivative conditions in item 3 are not stated in the source. Item 4 is
Sections IV.A.1 and IV.A.3 and Theorem 2 of Section IV.B, with its definition of fold-change
detection. Item 5 is Proposition 3 (Section IV.C). The escape bounds of item 1, the existence and
uniqueness of solutions in item 2 and the existence of solutions in item 3 are standard; not
stated in the cited source. -/
theorem contactRate_regulation (hcs : 0 < cs) (hγ : 0 < γ) (hα : 0 < α) (hu : 0 < u)
    (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0)) (hmono : StrictMono g)
    (hanti : StrictAntiOn h (Ici 0)) :
    ((∃ I β, 0 < I ∧ vectorField g h cs γ α u ![I, β] = 0) →
      ∀ βd, vectorField g h cs γ α u ![0, βd] = 0 →
        HasFDerivWithinAt (vectorField g h cs γ α u)
          (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian g h cs γ α u 0 βd)))
          {x | 0 ≤ x 0} ![0, βd] ∧
        0 < cs * βd - γ ∧
        ((cs * βd - γ : ℝ) : ℂ) ∈ spectrum ℂ ((jacobian g h cs γ α u 0 βd).map (algebraMap ℝ ℂ)) ∧
        ∀ κ, 0 < κ → κ < cs * βd - γ →
          (∀ I β, IsSolution g h cs γ α u I β → 0 < I 0 →
            (∀ T, 0 ≤ T → (∀ t ∈ Icc 0 T, dist (I t, β t) (0, βd) ≤ (cs * βd - γ - κ) / cs) →
              I 0 * exp (κ * T) ≤ I T) ∧
            ∃ t, 0 ≤ t ∧ (cs * βd - γ - κ) / cs < dist (I t, β t) (0, βd)) ∧
          ∀ δ > 0, ∃ I β, IsSolution g h cs γ α u I β ∧ dist (I 0, β 0) (0, βd) < δ ∧
            ∃ t, 0 ≤ t ∧ (cs * βd - γ - κ) / cs < dist (I t, β t) (0, βd)) ∧
    (g (γ / cs) ∈ interior (h '' Ici 0) →
      0 < endemicInfected g h cs γ u ∧ 0 < γ / cs ∧
      h (u * endemicInfected g h cs γ u) = g (γ / cs) ∧
      (∀ I β, 0 < I →
        (vectorField g h cs γ α u ![I, β] = 0 ↔ I = endemicInfected g h cs γ u ∧ β = γ / cs)) ∧
      (∀ I₀ β₀, 0 < I₀ → ∃ I β, IsSolution g h cs γ α u I β ∧ I 0 = I₀ ∧ β 0 = β₀) ∧
      (∀ I β I' β', IsSolution g h cs γ α u I β → IsSolution g h cs γ α u I' β' → 0 < I 0 →
        I 0 = I' 0 → β 0 = β' 0 → ∀ t, 0 ≤ t → I t = I' t ∧ β t = β' t) ∧
      (∀ I β, IsSolution g h cs γ α u I β → 0 < I 0 → ∀ t, 0 ≤ t → 0 < I t) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ I β, IsSolution g h cs γ α u I β →
        dist (I 0, β 0) (endemicInfected g h cs γ u, γ / cs) < δ →
          ∀ t, 0 ≤ t → dist (I t, β t) (endemicInfected g h cs γ u, γ / cs) < ε) ∧
      (∀ I β, IsSolution g h cs γ α u I β → 0 < I 0 →
        Tendsto (fun t => (I t, β t)) atTop (𝓝 (endemicInfected g h cs γ u, γ / cs))) ∧
      (0 < deriv g (γ / cs) → deriv h (u * endemicInfected g h cs γ u) < 0 →
        ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ I β, IsSolution g h cs γ α u I β →
          dist (I 0, β 0) (endemicInfected g h cs γ u, γ / cs) < δ → ∀ t, 0 ≤ t →
            dist (I t, β t) (endemicInfected g h cs γ u, γ / cs) ≤
              C * exp (-(μ * t)) * dist (I 0, β 0) (endemicInfected g h cs γ u, γ / cs)) ∧
      (∀ u' > 0, ∀ I β, IsSolution g h cs γ α u' I β → 0 < I 0 →
        Tendsto β atTop (𝓝 (γ / cs))) ∧
      (∀ u₁ u₂ q : ℝ, 0 < u₁ → 0 < u₂ → 0 < q → ∀ I₁ β₁ I₂ β₂ : ℝ → ℝ,
        IsSolution g h cs γ α (q * u₁) I₁ β₁ → IsSolution g h cs γ α (q * u₂) I₂ β₂ →
        I₁ 0 = endemicInfected g h cs γ u₁ → β₁ 0 = γ / cs →
        I₂ 0 = endemicInfected g h cs γ u₂ → β₂ 0 = γ / cs → ∀ t, 0 ≤ t → β₁ t = β₂ t) ∧
      ∀ Istar > 0, 0 < Function.invFunOn h (Ici 0) (g (γ / cs)) / Istar ∧
        endemicInfected g h cs γ (Function.invFunOn h (Ici 0) (g (γ / cs)) / Istar) = Istar) ∧
    (∀ c T : ℝ, 0 < c → 0 < T → ∀ Sbar : ℝ → ℝ,
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt Sbar
        (-(c * (γ / (c * Sbar τ)) * Sbar τ * endemicInfected g h (c * Sbar τ) γ u)) (Icc 0 T) τ) →
      (∀ τ ∈ Icc 0 T, 0 < Sbar τ) →
      (∀ τ ∈ Icc 0 T, g (γ / (c * Sbar τ)) ∈ interior (h '' Ici 0)) →
      (∀ τ ∈ Icc 0 T, 0 < deriv g (γ / (c * Sbar τ))) →
      (∀ τ ∈ Icc 0 T, deriv h (u * endemicInfected g h (c * Sbar τ) γ u) < 0) →
      ∀ I₀ β₀ : ℝ, 0 < I₀ → ∃ ε₀ > 0, ∃ C κ : ℝ, 0 < κ ∧ ∀ ε ∈ Ioo 0 ε₀,
        (∃ S I β : ℝ → ℝ, IsFullSolution g h c γ α u ε T S I β ∧ S 0 = Sbar 0 ∧ I 0 = I₀ ∧
          β 0 = β₀) ∧
        ∀ S I β : ℝ → ℝ, IsFullSolution g h c γ α u ε T S I β → S 0 = Sbar 0 → I 0 = I₀ →
          β 0 = β₀ → ∀ τ ∈ Icc 0 T, |S τ - Sbar τ| ≤ C * ε ∧
            dist (I τ, β τ) (endemicInfected g h (c * Sbar τ) γ u, γ / (c * Sbar τ)) ≤
              C * (exp (-(κ * τ / ε)) + ε)) := by
  refine ⟨?_, ?_, fun c T hc hT Sbar hSbar hpos hA4 hg' hh' I₀ β₀ hI₀ =>
    tikhonov_approximation hc hα hu hg hh hmono hanti hT hSbar hpos hA4 hg' hh' hI₀⟩
  · -- item 1
    rintro ⟨Ie, βe, hIe, hfe⟩ βd hfd
    have hfe0 := congr_fun hfe 0
    have hfe1 := congr_fun hfe 1
    have hfd1 := congr_fun hfd 1
    simp only [vectorField, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      at hfe0 hfe1 hfd1
    have hβe : βe = γ / cs := by
      rcases mul_eq_zero.1 hfe0 with h1 | h1
      · field_simp; linarith
      · exact absurd h1 hIe.ne'
    have hJe : h (u * Ie) = g (γ / cs) := by
      rw [← hβe]
      rcases mul_eq_zero.1 hfe1 with h1 | h1
      · exact absurd h1 (by linarith)
      · linarith
    have hJ : 0 < u * Ie := mul_pos hu hIe
    have hd : g βd = h (u * 0) := by
      rcases mul_eq_zero.1 hfd1 with h1 | h1
      · exact absurd h1 (by linarith)
      · linarith
    rw [mul_zero] at hd
    refine ⟨hasFDerivWithinAt_vectorField hu.le (hg.differentiable one_ne_zero _)
      ((hh.differentiableOn one_ne_zero) _ (mem_Ici.2 (by simp))),
      diseaseFree_rate_pos hmono hanti hcs hJ hJe hd, mem_spectrum_jacobian_diseaseFree βd,
      fun κ hκ0 hκ => ⟨fun I β hsol hI0 => diseaseFree_escape hcs hκ0 hκ hsol hI0,
        fun δ hδ => ?_⟩⟩
    obtain ⟨I, β, hsol, hI0, hβ0⟩ := exists_isSolution hg hh hmono hanti hcs hα hu hJ hJe
      (I₀ := min (δ / 2) 1) (β₀ := βd) (lt_min (half_pos hδ) one_pos)
    refine ⟨I, β, hsol, ?_, (diseaseFree_escape hcs hκ0 hκ hsol
      (by rw [hI0]; exact lt_min (half_pos hδ) one_pos)).2⟩
    rw [Prod.dist_eq, hI0, hβ0, dist_self, Real.dist_eq, sub_zero,
      abs_of_pos (lt_min (half_pos hδ) one_pos)]
    exact max_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)) hδ
  · intro hA4
    obtain ⟨hJ, hJe⟩ := invFunOn_spec hanti hA4
    set J := Function.invFunOn h (Ici 0) (g (γ / cs)) with hJdef
    have hIe : endemicInfected g h cs γ u = J / u := rfl
    have huIe : u * endemicInfected g h cs γ u = J := by rw [hIe]; field_simp
    refine ⟨by rw [hIe]; positivity, by positivity, by rw [huIe, hJe], ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · -- unique positive steady state
      intro I β hI
      constructor
      · intro hf
        have hf0 := congr_fun hf 0
        have hf1 := congr_fun hf 1
        simp only [vectorField, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
          at hf0 hf1
        have hβ : β = γ / cs := by
          rcases mul_eq_zero.1 hf0 with h1 | h1
          · field_simp; linarith
          · exact absurd h1 hI.ne'
        refine ⟨?_, hβ⟩
        have hh' : h (u * I) = h J := by
          rw [hJe, ← hβ]
          rcases mul_eq_zero.1 hf1 with h1 | h1
          · exact absurd h1 (by linarith)
          · linarith
        have := hanti.injOn (mem_Ici.2 (mul_pos hu hI).le) (mem_Ici.2 hJ.le) hh'
        rw [hIe, ← this]
        field_simp
      · rintro ⟨rfl, rfl⟩
        ext i
        fin_cases i
        · simp [vectorField, mul_div_cancel₀ γ hcs.ne']
        · simp [vectorField, huIe, hJe]
    · intro I₀ β₀ hI₀
      exact exists_isSolution hg hh hmono hanti hcs hα hu hJ hJe hI₀
    · intro I β I' β' h₁ h₂ hI0 hI hβ
      exact isSolution_unique hg hh hu h₁ h₂ hI0 hI hβ
    · intro I β hsol hI0
      exact hsol.infected_pos hI0
    · rw [hIe]
      exact stable_of_isSolution hg hh hmono hanti hcs hα hu hJ hJe
    · intro I β hsol hI0
      rw [hIe]
      exact tendsto_of_isSolution hg hh hmono hanti hcs hα hu hJ hJe hsol hI0
    · intro hg' hh'
      rw [huIe] at hh'
      rw [hIe]
      exact exponentiallyStable_of_isSolution hg hh hcs hα hu hJe hg' hh' hJ
    · intro u' hu' I β hsol hI0
      exact (continuous_snd.tendsto _).comp
        (tendsto_of_isSolution hg hh hmono hanti hcs hα hu' hJ hJe hsol hI0)
    · intro u₁ u₂ q hu₁ hu₂ hq I₁ β₁ I₂ β₂ h₁ h₂ hI₁ hβ₁ hI₂ hβ₂
      exact contactRate_eq_of_foldChange hg hh hJ hu₁ hu₂ hq h₁ h₂ hI₁ hI₂ (by rw [hβ₁, hβ₂])
    · intro Istar hIstar
      refine ⟨by positivity, ?_⟩
      simp only [endemicInfected, ← hJdef]
      field_simp

end Domains.Biology.Epidemiology.AdaptiveContactRateSIR
