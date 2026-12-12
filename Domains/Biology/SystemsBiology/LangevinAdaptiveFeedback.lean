/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.DiagonalCurrentCost
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Langevin model of adaptive negative feedback

Lan, Sartori, Neumann, Sourjik and Tu model a fast output activity `a` coupled to a slow
control coordinate `m`. The coefficients, the two independent integrated noise terms, the
Fokker–Planck currents and the stationary observables are specified below. The phase-space
region is a parameter, not the particular rectangle of the numerical experiment.

The deterministic adapted state need not be stable. Its existence does not imply that the
stationary *mean* activity equals its target. Nor is the paper's energy–speed–accuracy
relation (7) an exact equality for the stationary current integral: its derivation uses
fast–slow separation. The final algebraic lemma concerns only the leading expressions.

## Reference

* G. Lan, P. Sartori, S. Neumann, V. Sourjik and Y. Tu, “The energy–speed–accuracy trade-off
  in sensory adaptation”, *Nature Physics* 8 (2012), 422–428, <https://doi.org/10.1038/nphys2276>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Domains.Biology.LangevinAdaptiveFeedback

/-- Parameters at a fixed real stimulus `s`: positive fast and slow rates `ωa > ωm > 0`,
positive noise diffusivities `Δa, Δm`, real target `a₀` and feedback parameter `β`.
The differentiable response `G(s,m)` has a twice continuously differentiable control slice at
the fixed stimulus, with `∂ₘG > 0` and `∂ₛG < 0` there. The intended regime is `ωm ≪ ωa`;
no numerical separation factor is specified or used in the exact model.

Sources: Lan et al., equations (1)–(3), <https://doi.org/10.1038/nphys2276>;
positivity and twice continuous differentiability are model conventions. -/
structure Model where
  /-- Positive activity response rate.
Sources: Lan et al., equation (2), <https://doi.org/10.1038/nphys2276>. -/
  ωa : {r : ℝ // 0 < r}
  /-- Positive control or adaptation rate.
Sources: Lan et al., equation (3), <https://doi.org/10.1038/nphys2276>. -/
  ωm : {r : ℝ // 0 < r}
  /-- The control rate is smaller than the activity response rate.
Sources: Lan et al., text after equation (3), <https://doi.org/10.1038/nphys2276>. -/
  slower : ωm.val < ωa.val
  /-- Positive activity diffusivity; the white-noise strength is `2 Δa`.
Sources: Lan et al., text after equation (1), <https://doi.org/10.1038/nphys2276>. -/
  Δa : {r : ℝ // 0 < r}
  /-- Positive control diffusivity; the white-noise strength is `2 Δm`.
Sources: Lan et al., text after equation (1), <https://doi.org/10.1038/nphys2276>. -/
  Δm : {r : ℝ // 0 < r}
  /-- Constant target activity, required to be nonzero only for relative error.
Sources: Lan et al., equation (3), <https://doi.org/10.1038/nphys2276>. -/
  a₀ : ℝ
  /-- Real feedback parameter, not restricted to either endpoint `0` or `1`.
Sources: Lan et al., equation (3), <https://doi.org/10.1038/nphys2276>. -/
  β : ℝ
  /-- Fixed stimulus level at which both drifts are evaluated.
Sources: Lan et al., equation (2), <https://doi.org/10.1038/nphys2276>. -/
  s : ℝ
  /-- Mean response as a function of stimulus and control, in that order.
Sources: Lan et al., equation (2), <https://doi.org/10.1038/nphys2276>. -/
  G : ℝ → ℝ → ℝ
  /-- The joint response is differentiable in the real stimulus and control coordinates.
Sources: Lan et al., text after equation (3), <https://doi.org/10.1038/nphys2276>. -/
  differentiable : Differentiable ℝ (Function.uncurry G)
  /-- The response at the chosen stimulus is `C²` as a function of control.
Sources: Model regularity convention for Lan et al., equation (3),
<https://doi.org/10.1038/nphys2276>. -/
  smoothControl : ContDiff ℝ 2 (G s)
  /-- At the fixed stimulus the control partial derivative is strictly positive everywhere.
Sources: Lan et al., text after equation (3), <https://doi.org/10.1038/nphys2276>. -/
  control_pos : ∀ m, 0 < deriv (G s) m
  /-- At the fixed stimulus the stimulus partial derivative is strictly negative at every control.
Sources: Lan et al., text after equation (3), <https://doi.org/10.1038/nphys2276>. -/
  stimulus_neg : ∀ m, deriv (fun u ↦ G u m) s < 0

namespace Model

/-- The unforced velocity at `(a,m)` has components `−ωa (a − G(s,m))` and
`−ωm (a − a₀) [β − (1−β) C ∂ₘG(s,m)]`, with `C = Δm ωa / (Δa ωm)`.
The rates and diffusivities are positive and the stimulus is held fixed.

Sources: Lan et al., equations (2)–(3) and the definition of `C`,
<https://doi.org/10.1038/nphys2276>. -/
noncomputable def drift (p : Model) (x : ℝ × ℝ) : ℝ × ℝ :=
  let C := p.Δm.val * p.ωa.val / (p.Δa.val * p.ωm.val)
  (-p.ωa.val * (x.1 - p.G p.s x.2),
    -p.ωm.val * (x.1 - p.a₀) * (p.β - (1 - p.β) * C * deriv (p.G p.s) x.2))

/-- At the target activity and any real `β`, `(a₀,m)` is a deterministic fixed point exactly
when `G(s,m) = a₀`. This does not assert existence, uniqueness or stability.

Sources: Lan et al., text preceding equation (4), <https://doi.org/10.1038/nphys2276>;
the converse follows here using the positive response rate. -/
theorem adapted_iff (p : Model) (m : ℝ) :
    p.drift (p.a₀, m) = (0, 0) ↔ p.G p.s m = p.a₀ := by
  calc
    _ ↔ p.a₀ = p.G p.s m := by simp [drift, p.ωa.property.ne', sub_eq_zero]
    _ ↔ _ := eq_comm

/-- At any phase point the weighted cross-derivative condition
`Δm ∂ₘFₐ = Δa ∂ₐFₘ` holds exactly when `β = 0` for the differentiable response with
strictly positive control slope and positive rates and diffusivities.

Sources: Lan et al., text around equations (1)–(3), <https://doi.org/10.1038/nphys2276>;
the equivalence is derived here. -/
theorem detailedBalance_iff (p : Model) (a m : ℝ) :
    p.Δm.val * deriv (fun y ↦ (p.drift (a, y)).1) m =
      p.Δa.val * deriv (fun y ↦ (p.drift (y, m)).2) a ↔ p.β = 0 := by
  let g := deriv (p.G p.s) m
  let C := p.Δm.val * p.ωa.val / (p.Δa.val * p.ωm.val)
  have hg := (p.smoothControl.differentiable (by decide) m).hasDerivAt
  have ha : deriv (fun y ↦ (p.drift (a, y)).1) m = -p.ωa.val * -g :=
    ((hg.const_sub a).const_mul (-p.ωa.val)).deriv
  have hm : deriv (fun y ↦ (p.drift (y, m)).2) a =
      (-p.ωm.val * 1) * (p.β - (1 - p.β) * C * g) := by
    change deriv (fun y : ℝ ↦ -p.ωm.val * (y - p.a₀) * (p.β - (1 - p.β) * C * g)) a = _
    rw [deriv_mul_const_field, deriv_const_mul_field, deriv_sub_const, deriv_id'']
  have hC : C * (p.Δa.val * p.ωm.val) = p.Δm.val * p.ωa.val :=
    div_mul_cancel₀ _ (mul_pos p.Δa.property p.ωm.property).ne'
  have hpos : 0 < p.Δm.val * p.ωa.val * g + p.Δa.val * p.ωm.val :=
    add_pos (mul_pos (mul_pos p.Δm.property p.ωa.property) (p.control_pos m))
      (mul_pos p.Δa.property p.ωm.property)
  rw [ha, hm, ← sub_eq_zero]
  have factor : p.Δm.val * (-p.ωa.val * -g) -
      p.Δa.val * ((-p.ωm.val * 1) * (p.β - (1 - p.β) * C * g)) =
      p.β * (p.Δm.val * p.ωa.val * g + p.Δa.val * p.ωm.val) := by
    linear_combination (p.β - 1) * g * hC
  rw [factor, mul_eq_zero]
  simp [hpos.ne']

/-- The two additive Langevin equations on nonnegative time in integral form. On the filtered
measure space, `Bₐ` and `Bₘ` are independent standard Brownian motions (as whole processes).
The state and both drivers are adapted to `𝓕`. At every `t`, the entire path of paired future
increments `(Bₐ(t+u)−Bₐ(t), Bₘ(t+u)−Bₘ(t))`, `u ≥ 0`, is independent of `𝓕 t`.
Almost surely on every interval `[0,t]` the drift along `X` is integrable and the state increment
is the integrated drift plus the Brownian increments scaled by `√(2 Δa)` and `√(2 Δm)`.
The initial state may be random, but cannot anticipate the drivers. White noise is not taken to
be a pointwise derivative.

Sources: Lan et al., equations (1)–(3), <https://doi.org/10.1038/nphys2276>;
independent Gaussian white noises and the nonanticipating integral interpretation are conventions.
-/
def IsLangevinSolution (p : Model) {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) (Bₐ Bₘ : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ × ℝ) : Prop :=
  IsBrownianReal Bₐ μ ∧ IsBrownianReal Bₘ μ ∧
    IndepFun (fun ω t ↦ Bₐ t ω) (fun ω t ↦ Bₘ t ω) μ ∧
    Adapted 𝓕 X ∧ Adapted 𝓕 Bₐ ∧ Adapted 𝓕 Bₘ ∧
    (∀ t : ℝ≥0, Indep (𝓕 t) (MeasurableSpace.comap
      (fun ω (u : ℝ≥0) ↦ (Bₐ (t + u) ω - Bₐ t ω, Bₘ (t + u) ω - Bₘ t ω)) inferInstance) μ) ∧
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      IntervalIntegrable (fun u : ℝ ↦ p.drift (X u.toNNReal ω)) volume 0 t ∧
      X t ω - X 0 ω = (∫ u in (0 : ℝ)..(t : ℝ), p.drift (X u.toNNReal ω)) +
        (Real.sqrt (2 * p.Δa.val) * (Bₐ t ω - Bₐ 0 ω),
         Real.sqrt (2 * p.Δm.val) * (Bₘ t ω - Bₘ 0 ω))

/-- For a real density profile `ρ(a,m)` the activity and control probability currents are
`Jₐ = Fₐ ρ − Δa ∂ₐρ` and `Jₘ = Fₘ ρ − Δm ∂ₘρ` (components zero and one).
Partial derivatives are ordinary one-variable derivatives and are totalized at singular points;
the forward equation requires the relevant derivatives to exist.

Sources: Lan et al., equation (5), <https://doi.org/10.1038/nphys2276>. -/
noncomputable def current (p : Model) (ρ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Fin 2 → ℝ :=
  ![(p.drift x).1 * ρ x - p.Δa.val * deriv (fun a ↦ ρ (a, x.2)) x.1,
    (p.drift x).2 * ρ x - p.Δm.val * deriv (fun m ↦ ρ (x.1, m)) x.2]

/-- For a density evolution the interior of the phase region `U` covers it up to a Lebesgue-null
set. At every positive time the density is nonnegative with unit integral over `U`. In the
interior both density partials exist and the classical time derivative is `−∂ₘJₘ − ∂ₐJₐ`,
with both indicated current partials existing. No boundary conditions are imposed here.

Sources: Lan et al., equation (5), <https://doi.org/10.1038/nphys2276>; the null-set condition
specifies where the classical equation accounts for the density. -/
def IsDensityEvolution (p : Model) (U : Set (ℝ × ℝ)) (P : ℝ → ℝ × ℝ → ℝ) : Prop :=
  volume (U \ interior U) = 0 ∧
  ∀ t : ℝ, 0 < t → (∀ x ∈ U, 0 ≤ P t x) ∧ (∫ x in U, P t x) = 1 ∧
    ∀ x ∈ interior U,
      DifferentiableAt ℝ (fun a ↦ P t (a, x.2)) x.1 ∧
      DifferentiableAt ℝ (fun m ↦ P t (x.1, m)) x.2 ∧
      ∃ da dm : ℝ, HasDerivAt (fun a ↦ p.current (P t) (a, x.2) 0) da x.1 ∧
        HasDerivAt (fun m ↦ p.current (P t) (x.1, m) 1) dm x.2 ∧
        HasDerivAt (fun u ↦ P u x) (-dm - da) t

/-- The activity moment is the Lebesgue integral of `a ρ(a,m)` over the phase region `U`.
For a normalized probability density of finite first moment this is the mean activity. It also
applies to a time slice of a nonstationary density. The integral is zero if not integrable.

Sources: Lan et al., text following equation (6), <https://doi.org/10.1038/nphys2276>. -/
noncomputable def meanActivity (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in U, x.1 * ρ x

/-- For a profile `ρ` on `U` the relative error is `|1 − ⟨a⟩ / a₀|` if `a₀ ≠ 0` and `a ρ`
is integrable there; otherwise it is undefined. The activity moment is a mean for a normalized
probability density. Stationarity and finite dissipation are not needed.

Sources: Lan et al., text following equation (6), <https://doi.org/10.1038/nphys2276>. -/
noncomputable def relativeError (p : Model) (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) : Option ℝ := by
  classical
  exact if p.a₀ ≠ 0 ∧ IntegrableOn (fun x ↦ x.1 * ρ x) U then
    some |1 - meanActivity U ρ / p.a₀| else none

/-- For a profile of finite first activity moment on `U` and a nonzero target, the relative
error is zero exactly when its first activity moment equals the target.

Sources: Derived here from Lan et al., definition following equation (6),
<https://doi.org/10.1038/nphys2276>. -/
theorem relativeError_eq_zero_iff (p : Model) {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (h : p.a₀ ≠ 0) (hρ : IntegrableOn (fun x ↦ x.1 * ρ x) U) :
    p.relativeError U ρ = some 0 ↔ meanActivity U ρ = p.a₀ := by
  calc
    _ ↔ p.a₀ = meanActivity U ρ := by
      simp [relativeError, h, hρ, sub_eq_zero, eq_div_iff h]
    _ ↔ _ := eq_comm

/-- A stationary profile on a measurable phase region, positive and normalized there, satisfying
the time-independent forward equation in its interior, which covers the region up to a null set.
The summed current cost is integrable there; a finite first activity moment is not required.

Sources: Lan et al., equations (5)–(6), <https://doi.org/10.1038/nphys2276>;
positivity and finiteness are model conventions. -/
structure StationaryDensity (p : Model) (U : Set (ℝ × ℝ)) where
  /-- Real stationary density as a function of activity and control.
Sources: Lan et al., text after equation (6), <https://doi.org/10.1038/nphys2276>. -/
  density : ℝ × ℝ → ℝ
  /-- The integration region is Lebesgue measurable.
Sources: Integration convention for Lan et al., equation (6),
<https://doi.org/10.1038/nphys2276>. -/
  measurable_region : MeasurableSet U
  /-- The stationary density is positive throughout the phase region.
Sources: Positivity convention for Lan et al., equation (6), <https://doi.org/10.1038/nphys2276>. -/
  positive : ∀ x ∈ U, 0 < density x
  /-- The constant-in-time profile is a normalized solution of the forward equation on an
  interior of full measure in the integration region.
Sources: Lan et al., equations (5)–(6), <https://doi.org/10.1038/nphys2276>. -/
  stationary : p.IsDensityEvolution U (fun _ ↦ density)
  /-- The sum of the two squared currents divided by their diffusivity times the density is
  integrable over the region.
Sources: Finite-rate convention for Lan et al., equation (6),
<https://doi.org/10.1038/nphys2276>. -/
  finiteCost : IntegrableOn (fun x ↦ diagonalCurrentCost ![p.Δa.val, p.Δm.val]
    (density x) (p.current density x)) U

namespace StationaryDensity
/-- The stationary energy dissipation rate in units of `k T_eff` is the integral over the phase
region of `Jₐ²/(Δa ρ) + Jₘ²/(Δm ρ)`. The stationary profile is normalized, positive there and
has integrable current cost. This is the entropy-production expression, not a time derivative
of the stationary system's Shannon entropy.

Sources: Lan et al., equation (6), <https://doi.org/10.1038/nphys2276>. -/
noncomputable def dissipationRate {p : Model} {U : Set (ℝ × ℝ)} (q : p.StationaryDensity U) : ℝ :=
  ∫ x in U, diagonalCurrentCost ![p.Δa.val, p.Δm.val] (q.density x) (p.current q.density x)

/-- On the measurable phase region of a positive normalized stationary density with finite
current cost and positive diffusivities, dissipation vanishes if and only if the activity and
control currents both vanish Lebesgue-almost everywhere on that region.

Sources: Derived here from Lan et al., equations (5)–(6), <https://doi.org/10.1038/nphys2276>. -/
theorem dissipationRate_eq_zero_iff {p : Model} {U : Set (ℝ × ℝ)} (q : p.StationaryDensity U) :
    q.dissipationRate = 0 ↔ ∀ᵐ x ∂volume.restrict U,
      p.current q.density x 0 = 0 ∧ p.current q.density x 1 = 0 := by
  have hD : ∀ i : Fin 2, 0 < ![p.Δa.val, p.Δm.val] i :=
    Fin.forall_fin_two.mpr ⟨p.Δa.property, p.Δm.property⟩
  have hp := (ae_restrict_mem (μ := volume) q.measurable_region).mono q.positive
  simpa only [dissipationRate, Fin.forall_fin_two] using
    (integral_diagonalCurrentCost_eq_zero_iff hD hp q.finiteCost)

end StationaryDensity

/-- Elimination of the noise scale **between the leading expressions only**. With positive
error prefactor `ε₀` and positive exponential decay coefficient `κ`, substituting
`εlead = ε₀ exp(−κ ωm / Δm)` into `(σa²/κ) ωm log(ε₀/εlead)` gives `σa² ωm²/Δm`,
where `σa² = Δa/ωa`. This is algebra, not an assertion about exact stationary observables.

Sources: Derived here from the two estimates for `β = 1` immediately preceding equation (7)
of Lan et al., <https://doi.org/10.1038/nphys2276>. The reciprocal coefficient here refers
to the coefficient in the exponential; no common prefactor is assumed for the printed estimates. -/
theorem leadingOrder_energySpeedAccuracy (p : Model) {ε₀ κ : ℝ} (hε : 0 < ε₀) (hκ : 0 < κ) :
    let variance := p.Δa.val / p.ωa.val
    let εlead := ε₀ * Real.exp (-κ * p.ωm.val / p.Δm.val)
    variance * p.ωm.val ^ 2 / p.Δm.val =
      variance / κ * p.ωm.val * Real.log (ε₀ / εlead) := by
  dsimp only
  rw [Real.log_div hε.ne' (mul_pos hε (Real.exp_pos _)).ne',
    Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hκ.ne', p.Δm.property.ne', p.ωa.property.ne']
  ring

end Model

end Domains.Biology.LangevinAdaptiveFeedback
