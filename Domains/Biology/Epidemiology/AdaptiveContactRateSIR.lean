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

* `contactRate_regulation`: for the reduced model, (1) when a steady state with `I > 0` exists,
  every disease-free steady state `(0, βd)` has the eigenvalue `cs βd - γ > 0` and every solution
  with `I(0) > 0` leaves a neighbourhood of it at an exponential rate; (2) under (A4),
  `(I_e, γ / cs)` is the only steady state with `I > 0`, solutions with `I(0) > 0` exist, are
  unique and keep `I > 0`, and `(I_e, γ / cs)` is Lyapunov stable, attracts every solution with
  `I(0) > 0`, and is locally exponentially stable when `g'(γ / cs) > 0` and `h'(u I_e) < 0`;
  (3) the contact rate tends to `γ / cs` for every `u > 0`, and the contact rate after a step of
  `u` from a steady state depends only on the ratio of the new to the old value of `u`;
  (4) `u = h⁻¹(g(γ / cs)) / I*` puts the endemic level at `I* > 0`.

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

## References

* M. A. Al-Radhawi, M. Sadeghi and E. D. Sontag, *Long-term regulation of prolonged epidemic
  outbreaks in large populations via adaptive control: a singular perturbation approach*, IEEE
  Control Systems Letters 6 (2022), 578–583, <https://doi.org/10.1109/lcsys.2021.3083983>;
  arXiv:2103.08488v2, Sections II–IV.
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
  /-- Infectives grow at the per-capita rate `cs β - γ`. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t → HasDerivAt I ((cs * β t - γ) * I t) t
  /-- The contact rate relaxes towards the level where `g(β) = h(u I)`. -/
  hasDerivAt_contactRate : ∀ t, 0 ≤ t → HasDerivAt β (-α * (g (β t) - h (u * I t))) t

/-- **Solution of the full adaptive-contact-rate SIR model in slow time.** In the rescaled
susceptibles `S̃ = ε S`, the rescaled infection coefficient `c̃ = c / ε` and the slow time
`τ = ε t`, the model `S' = -c β S I`, `I' = c β S I - γ I`, `β' = -α (g(β) - h(u I))` reads
`S̃' = -c̃ β S̃ I`, `ε I' = (c̃ S̃ β - γ) I`, `ε β' = -α (g(β) - h(u I))`. This predicate states
these equations for `(S̃, I, β)`, with `c` standing for `c̃`, at every `τ ∈ [0, T]`, with
derivatives within `[0, T]` (one-sided at the ends); the quotients by `ε` follow `x / 0 = 0`.

Source: Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2, Section II.B, (1)–(5), and
Section III.C, (8), whose first equation is printed without its minus sign. -/
structure IsFullSolution (g h : ℝ → ℝ) (c γ α u ε T : ℝ) (S I β : ℝ → ℝ) : Prop where
  /-- The rescaled susceptibles decrease at the rate `c β S I`. -/
  hasDerivWithinAt_susceptible :
    ∀ τ ∈ Icc 0 T, HasDerivWithinAt S (-(c * β τ * S τ * I τ)) (Icc 0 T) τ
  /-- Infectives grow at the per-capita rate `(c S β - γ) / ε`. -/
  hasDerivWithinAt_infected :
    ∀ τ ∈ Icc 0 T, HasDerivWithinAt I ((c * S τ * β τ - γ) * I τ / ε) (Icc 0 T) τ
  /-- The contact rate relaxes at the rate `α / ε` towards the level where `g(β) = h(u I)`. -/
  hasDerivWithinAt_contactRate :
    ∀ τ ∈ Icc 0 T, HasDerivWithinAt β (-α * (g (β τ) - h (u * I τ)) / ε) (Icc 0 T) τ

/-- **Endemic infective level of the reduced adaptive-contact-rate SIR model.**
`I_e = h⁻¹(g(γ / cs)) / u`, where `h⁻¹ = Function.invFunOn h (Ici 0)` is the inverse of `h` on
`[0, ∞)`: at `y` it is some `x ≥ 0` with `h x = y` when one exists (the only one when `h` is
injective on `[0, ∞)`), and an unspecified real number otherwise. Divisions follow
`x / 0 = 0`.

Source: Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2, Section III.B, Theorem 1. -/
noncomputable def endemicInfected (g h : ℝ → ℝ) (cs γ u : ℝ) : ℝ :=
  Function.invFunOn h (Ici 0) (g (γ / cs)) / u

-- The reduced field on `Fin 2 → ℝ`, with `x 0 = I` and `x 1 = β`.
noncomputable def vectorField (g h : ℝ → ℝ) (cs γ α u : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(cs * x 1 - γ) * x 0, -α * (g (x 1) - h (u * x 0))]

-- The Jacobian matrix of `vectorField` at the state `(I, β)`, with the derivative of `h` taken
-- within `[0, ∞)`.
noncomputable def jacobian (g h : ℝ → ℝ) (cs γ α u I β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cs * β - γ, cs * I; α * u * derivWithin h (Ici 0) (u * I), -(α * deriv g β)]

variable {g h : ℝ → ℝ} {cs γ α u : ℝ}

/-! ### The endemic level -/

/-- Under (A2) and (A4), `h⁻¹(g(γ / cs))` is a positive solution of `h x = g(γ / cs)`. -/
private lemma invFunOn_spec (hanti : StrictAntiOn h (Ici 0))
    (hA4 : g (γ / cs) ∈ interior (h '' Ici 0)) :
    0 < Function.invFunOn h (Ici 0) (g (γ / cs)) ∧
      h (Function.invFunOn h (Ici 0) (g (γ / cs))) = g (γ / cs) := by
  have hex : ∃ a ∈ Ici (0 : ℝ), h a = g (γ / cs) := interior_subset hA4
  set J := Function.invFunOn h (Ici 0) (g (γ / cs)) with hJdef
  have hJ0 : 0 ≤ J := Function.invFunOn_mem hex
  have hJ : h J = g (γ / cs) := Function.invFunOn_eq hex
  refine ⟨lt_of_le_of_ne hJ0 fun h0 => ?_, hJ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hA4
  have hmem : g (γ / cs) + ε / 2 ∈ h '' Ici 0 := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq]
    rw [abs_of_pos (by linarith : (0 : ℝ) < g (γ / cs) + ε / 2 - g (γ / cs))]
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

/-- The logarithmic part `Φ(p) = ∫_{log (J / u)}^p (h(J) - h(u e^q)) dq`. -/
private noncomputable def lyapPhi (h : ℝ → ℝ) (u J : ℝ) (p : ℝ) : ℝ :=
  ∫ q in log (J / u)..p, (h J - h (u * exp q))

/-- The Lyapunov function `W(p, β) = Φ(p) + cs / (2 α) (β - γ / cs)²` in the coordinates
`(log I, β)`. -/
private noncomputable def lyap (h : ℝ → ℝ) (cs γ α u J : ℝ) (x : ℝ × ℝ) : ℝ :=
  lyapPhi h u J x.1 + cs / (2 * α) * (x.2 - γ / cs) ^ 2

private lemma continuous_phiIntegrand (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu : 0 ≤ u) (J : ℝ) :
    Continuous fun q : ℝ => h J - h (u * exp q) :=
  continuous_const.sub (hh.continuousOn.comp_continuous (by fun_prop)
    fun q => mem_Ici.2 (by positivity))

private lemma hasDerivAt_lyapPhi (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu0 : 0 ≤ u) (J p : ℝ) :
    HasDerivAt (lyapPhi h u J) (h J - h (u * exp p)) p :=
  ((continuous_phiIntegrand hh hu0 J).integral_hasStrictDerivAt _ p).hasDerivAt

private lemma deriv_lyapPhi (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu0 : 0 ≤ u) (J : ℝ) :
    deriv (lyapPhi h u J) = fun p => h J - h (u * exp p) :=
  funext fun p => (hasDerivAt_lyapPhi hh hu0 J p).deriv

private lemma differentiable_lyapPhi (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu0 : 0 ≤ u) (J : ℝ) :
    Differentiable ℝ (lyapPhi h u J) :=
  fun p => (hasDerivAt_lyapPhi hh hu0 J p).differentiableAt

private lemma lyapPhi_log (u J : ℝ) : lyapPhi h u J (log (J / u)) = 0 := by
  simp [lyapPhi]

/-- The integrand is increasing and vanishes at `log (J / u)`. -/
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
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) : StrictMonoOn (lyapPhi h u J) (Ici (log (J / u))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (differentiable_lyapPhi hh hu.le J).continuous.continuousOn fun q hq => ?_
  rw [interior_Ici] at hq
  rw [deriv_lyapPhi hh hu.le]
  exact phiIntegrand_pos hanti hu hJ hq

private lemma lyapPhi_strictAntiOn (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) : StrictAntiOn (lyapPhi h u J) (Iic (log (J / u))) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _)
    (differentiable_lyapPhi hh hu.le J).continuous.continuousOn fun q hq => ?_
  rw [interior_Iic] at hq
  rw [deriv_lyapPhi hh hu.le]
  exact phiIntegrand_neg hanti hu hJ hq

private lemma lyapPhi_pos (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) {p : ℝ} (hp : p ≠ log (J / u)) : 0 < lyapPhi h u J p := by
  rcases lt_or_gt_of_ne hp with hp | hp
  · have := lyapPhi_strictAntiOn hh hanti hu hJ (mem_Iic.2 hp.le) (mem_Iic.2 le_rfl) hp
    rwa [lyapPhi_log] at this
  · have := lyapPhi_strictMonoOn hh hanti hu hJ (mem_Ici.2 le_rfl) (mem_Ici.2 hp.le) hp
    rwa [lyapPhi_log] at this

private lemma lyapPhi_nonneg (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) (p : ℝ) : 0 ≤ lyapPhi h u J p := by
  by_cases hp : p = log (J / u)
  · rw [hp, lyapPhi_log]
  · exact (lyapPhi_pos hh hanti hu hJ hp).le

/-- Coercivity of `Φ`: it grows at least linearly away from `log (J / u)`. -/
private lemma lyapPhi_coercive (hh : ContDiffOn ℝ 1 h (Ici 0)) (hanti : StrictAntiOn h (Ici 0))
    (hu : 0 < u) {J : ℝ} (hJ : 0 < J) :
    ∃ m > 0, ∀ p, m * (|p - log (J / u)| - 1) ≤ lyapPhi h u J p := by
  set pe := log (J / u)
  set φ := fun q : ℝ => h J - h (u * exp q) with hφ
  have hφp : 0 < φ (pe + 1) := phiIntegrand_pos hanti hu hJ (by linarith)
  have hφn : φ (pe - 1) < 0 := phiIntegrand_neg hanti hu hJ (by linarith)
  have hmono := phiIntegrand_monotone hanti hu J
  have hdiff := differentiable_lyapPhi hh hu.le J
  refine ⟨min (φ (pe + 1)) (-φ (pe - 1)), lt_min hφp (by linarith), fun p => ?_⟩
  set m := min (φ (pe + 1)) (-φ (pe - 1))
  have hm1 : m ≤ φ (pe + 1) := min_le_left _ _
  have hm2 : m ≤ -φ (pe - 1) := min_le_right _ _
  have hm0 : 0 < m := lt_min hφp (by linarith)
  rcases le_total (pe + 1) p with hp | hp
  · -- right branch
    have key := (convex_Ici (pe + 1)).mul_sub_le_image_sub_of_le_deriv
      (f := lyapPhi h u J) hdiff.continuous.continuousOn hdiff.differentiableOn
        (C := φ (pe + 1)) ?_ (pe + 1) (mem_Ici.2 le_rfl) p (mem_Ici.2 hp) hp
    · have h0 : 0 ≤ lyapPhi h u J (pe + 1) := lyapPhi_nonneg hh hanti hu hJ _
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
        (f := lyapPhi h u J) hdiff.continuous.continuousOn hdiff.differentiableOn
          (C := φ (pe - 1)) ?_ p (mem_Iic.2 hp') (pe - 1) (mem_Iic.2 le_rfl) hp'
      · have h0 : 0 ≤ lyapPhi h u J (pe - 1) := lyapPhi_nonneg hh hanti hu hJ _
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

/-- The derivative of `W`. -/
private noncomputable def lyapDeriv (h : ℝ → ℝ) (cs γ α u J : ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (h J - h (u * exp x.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (cs / (2 * α) * (2 * (x.2 - γ / cs))) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma hasFDerivAt_lyap (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu0 : 0 ≤ u) {J : ℝ}
    (x : ℝ × ℝ) :
    HasFDerivAt (lyap h cs γ α u J) (lyapDeriv h cs γ α u J x) x := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => lyapPhi h u J y.1)
      ((h J - h (u * exp x.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (hasDerivAt_lyapPhi hh hu0 J x.1).comp_hasFDerivAt x hasFDerivAt_fst
  have hd : HasDerivAt (fun z : ℝ => cs / (2 * α) * (z - γ / cs) ^ 2)
      (cs / (2 * α) * (2 * (x.2 - γ / cs))) x.2 := by
    have := (((hasDerivAt_id x.2).sub_const (γ / cs)).pow 2).const_mul (cs / (2 * α))
    convert this using 1 <;> simp
  exact h1.add (hd.comp_hasFDerivAt x hasFDerivAt_snd)

private lemma differentiable_lyap (hh : ContDiffOn ℝ 1 h (Ici 0)) (hu0 : 0 ≤ u) {J : ℝ} :
    Differentiable ℝ (lyap h cs γ α u J) :=
  fun x => (hasFDerivAt_lyap hh hu0 x).differentiableAt

/-- The orbital derivative of `W`: `Ẇ = -cs (β - γ / cs) (g(β) - g(γ / cs))`. -/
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

private lemma mul_sub_nonneg_of_monotone (hmono : StrictMono g) (a b : ℝ) :
    0 ≤ (a - b) * (g a - g b) := by
  rcases le_total a b with hab | hab
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (by linarith [hmono.monotone hab])
  · exact mul_nonneg (by linarith) (by linarith [hmono.monotone hab])

private lemma lyapDeriv_logField_nonpos (hmono : StrictMono g) (hcs : 0 < cs) (hα : 0 < α)
    {J : ℝ} (hJe : h J = g (γ / cs)) (x : ℝ × ℝ) :
    lyapDeriv h cs γ α u J x (logField g h cs γ α u x) ≤ 0 := by
  rw [lyapDeriv_logField hcs.ne' hα.ne' hJe]
  have := mul_sub_nonneg_of_monotone hmono x.2 (γ / cs)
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
  simp [lyap, lyapPhi_log]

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
    have h1 : lyapPhi h u J x.1 ≤ c := by unfold lyap at hx; linarith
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

/-- Global forward existence in the coordinates `(log I, β)`, inside a sublevel set of `W`. -/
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

/-- The infectives of a solution keep the sign of `I(0) > 0`: a zero at `t₁` would force `I = 0` on
`[0, t₁]` by backward uniqueness for the linear equation `I' = (cs β - γ) I`. -/
private lemma IsSolution.infected_pos {I β : ℝ → ℝ} (hsol : IsSolution g h cs γ α u I β)
    (hI0 : 0 < I 0) : ∀ t, 0 ≤ t → 0 < I t := by
  have hcI : ∀ t, ContinuousOn I (Icc 0 t) := fun t s hs =>
    (hsol.hasDerivAt_infected s hs.1).continuousAt.continuousWithinAt
  have hne : ∀ t, 0 ≤ t → I t ≠ 0 := by
    intro t₁ ht₁ hz
    have hcβ : ContinuousOn β (Icc 0 t₁) := fun s hs =>
      (hsol.hasDerivAt_contactRate s hs.1).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_const.mul hcβ).sub continuousOn_const : ContinuousOn (fun s => cs * β s - γ)
        (Icc 0 t₁))
    have hlip : ∀ t ∈ Ioc 0 t₁, LipschitzOnWith (Real.toNNReal M)
        (fun y => (cs * β t - γ) * y) univ := by
      intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      have h1 : |cs * β t - γ| ≤ M := by
        have := hM t (Ioc_subset_Icc_self ht)
        rwa [Real.norm_eq_abs] at this
      exact mul_le_mul_of_nonneg_right (h1.trans (Real.le_coe_toNNReal M)) (abs_nonneg _)
    have key := ODE_solution_unique_of_mem_Icc_left (v := fun t y => (cs * β t - γ) * y)
      (s := fun _ => univ) (g := fun _ => (0 : ℝ)) hlip (hcI t₁)
      (fun t ht => (hsol.hasDerivAt_infected t (le_of_lt ht.1)).hasDerivWithinAt)
      (fun _ _ => trivial) continuousOn_const
      (fun t _ => by simpa using hasDerivWithinAt_const t (Iic t) (0 : ℝ))
      (fun _ _ => trivial) hz
    have := key ⟨le_rfl, ht₁⟩
    simp only at this
    linarith
  intro t ht
  by_contra hneg
  push Not at hneg
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht (hcI t) ⟨hneg, hI0.le⟩
  exact hne s hs.1 hs0

/-- While `I > 0`, the pair `(log I, β)` solves the reduced model in the coordinates
`(log I, β)`. -/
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

/-- Two solutions of the model with the same initial state, with `I(0) > 0`, agree for
`t ≥ 0`. -/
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

/-- A solution of the model with `I(0) > 0` is the image of the solution in the coordinates
`(log I, β)`: `I(t) = e^{p(t)}`, and `W(p(t), β(t)) ≤ W(p(0), β(0))`. -/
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

/-- LaSalle's principle in the coordinates `(log I, β)`: every forward solution in a sublevel set
of `W` tends to `(log (J / u), γ / cs)`. -/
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

/-- Lyapunov stability of the equilibrium in the coordinates `(log I, β)`. -/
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

/-- Every solution with `I(0) > 0` tends to the endemic state `(J / u, γ / cs)`. -/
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

/-- Lyapunov stability of the endemic state `(J / u, γ / cs)`. -/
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

-- On the half-space `I ≥ 0`, the field `vectorField` has the Jacobian matrix `jacobian`.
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

-- At a state with `I > 0`, `vectorField` is differentiable with Jacobian matrix `jacobian`.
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

/-- Local exponential stability of the endemic state `(J / u, γ / cs)` when `g'(γ / cs) > 0` and
`h'(J) < 0`. -/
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

/-- If an endemic level `J` exists, the disease-free contact rate exceeds `γ / cs`. -/
private lemma diseaseFree_rate_pos (hmono : StrictMono g) (hanti : StrictAntiOn h (Ici 0))
    (hcs : 0 < cs) {J : ℝ} (hJ : 0 < J) (hJe : h J = g (γ / cs)) {βd : ℝ} (hd : g βd = h 0) :
    0 < cs * βd - γ := by
  have h1 : h J < h 0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hJ.le) hJ
  rw [hJe, ← hd] at h1
  have h2 : γ / cs < βd := hmono.lt_iff_lt.1 h1
  have h3 := (div_lt_iff₀ hcs).1 h2
  linarith

/-- Exponential growth of the infectives while the per-capita growth rate stays above `κ`. -/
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

/-- Existence of a solution through every state with `I > 0`. -/
private lemma exists_isSolution (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hmono : StrictMono g)
    (hanti : StrictAntiOn h (Ici 0)) (hcs : 0 < cs) (hα : 0 < α) (hu : 0 < u) {J : ℝ}
    (hJ : 0 < J) (hJe : h J = g (γ / cs)) {I₀ β₀ : ℝ} (hI₀ : 0 < I₀) :
    ∃ I β : ℝ → ℝ, IsSolution g h cs γ α u I β ∧ I 0 = I₀ ∧ β 0 = β₀ := by
  obtain ⟨x, hx0, -, hxd⟩ := exists_logSolution hg hh hmono hanti hcs hα hu hJ hJe le_rfl
    (y₀ := (log I₀, β₀))
  exact ⟨_, _, isSolution_of_logSolution hxd, by simp [hx0, exp_log hI₀], by simp [hx0]⟩

/-- Escape from the disease-free state `(0, βd)`: for `0 < κ < cs βd - γ` and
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

/-- The Jacobian at the disease-free state `(0, βd)` has the eigenvalue `cs βd - γ`. -/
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

/-- Fold-change detection: the contact rate after a step `u₁ ↦ q u₁` from the steady state of
`u₁` is the same as after a step `u₂ ↦ q u₂` from the steady state of `u₂`. -/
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

/-! ### The page -/

/-- **Stability, adaptation and set point of the reduced adaptive-contact-rate SIR model.**
Let `cs, γ, α, u > 0`, let `g : ℝ → ℝ` be `C¹` and strictly increasing on `ℝ`, and let `h : ℝ → ℝ`
be `C¹` and strictly decreasing on `[0, ∞)`. Consider the reduced model `I' = (cs β - γ) I`,
`β' = -α (g(β) - h(u I))` (`IsSolution`), with field `F = vectorField` on `Fin 2 → ℝ`; distances
between states `(I, β)` are maximum distances.

1. (Disease-free states.) Suppose that `F` vanishes at some `(I, β)` with `I > 0`. Then at every
   `(0, βd)` where `F` vanishes, `F` has, within the half-space `I ≥ 0`, the Jacobian matrix
   `[[cs βd - γ, 0], [α u h'(0), -α g'(βd)]]` (`jacobian`, with `h'(0)` the derivative of `h`
   within `[0, ∞)`), and `cs βd - γ` is positive and is an eigenvalue of that matrix (a point of
   the spectrum of its complexification). For every `κ` with `0 < κ < cs βd - γ`, with
   `r = (cs βd - γ - κ) / cs`: every solution with `I(0) > 0` has `I(0) e^{κ T} ≤ I(T)` whenever
   it stays within `r` of `(0, βd)` on `[0, T]`, and is farther than `r` from `(0, βd)` at some
   time `t ≥ 0`; and for every `δ > 0` some solution starts within `δ` of `(0, βd)`.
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
3. (Adaptation and fold-change detection.) Under (A4), for every `u' > 0` the contact rate of
   every solution with perception parameter `u'` and `I(0) > 0` tends to `γ / cs`. For
   `u₁, u₂, q > 0`, a solution with perception parameter `q u₁` starting at
   `(h⁻¹(g(γ / cs)) / u₁, γ / cs)`, the steady state for `u₁`, and a solution with perception
   parameter `q u₂` starting at `(h⁻¹(g(γ / cs)) / u₂, γ / cs)` have the same contact rate at
   every `t ≥ 0`.
4. (Set point.) Under (A4), for every `I* > 0` the parameter `u* = h⁻¹(g(γ / cs)) / I*` is
   positive and its endemic infective level `h⁻¹(g(γ / cs)) / u*` is `I*`.

Source: Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2. The model is (6) of Section III.A.
Item 1 is Proposition 1 (Section III.A), stated as exponential instability of the disease-free
state, which its proof derives from the eigenvalue `cs βd - γ > 0` of the Jacobian. Item 2 is
Theorem 1 (Section III.B), which states uniqueness, global asymptotic stability and local
exponential stability under (A1)–(A4) alone. Item 3 is Sections IV.A.1 and IV.A.3 and
Theorem 2 of Section IV.B, with its definition of fold-change detection. Item 4 is
Proposition 3 (Section IV.C). The escape bounds of item 1 and the existence, uniqueness and
positivity of solutions in item 2 are standard; not stated in the cited source. -/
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
        endemicInfected g h cs γ (Function.invFunOn h (Ici 0) (g (γ / cs)) / Istar) = Istar) := by
  constructor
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
