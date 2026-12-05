/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fast-switching distancing converges to the averaged transmission rate

For the control-affine epidemic system `ẋ = f₀(x) + ∑ i, βᵢ(t) fᵢ(x)`, a periodic distancing
policy switched increasingly rapidly converges, uniformly on every finite time interval, to
the policy with constant time-averaged transmission rates.

The controls are Lebesgue measurable and essentially bounded, as in the source:
`AEMeasurable beta volume` allows a measurable representative equal almost everywhere, and
the norm bound holds almost everywhere. The switched trajectories are continuous and satisfy
the integral equation on `[0, ∞)`, so piecewise-constant controls and derivative jumps at
switching times are allowed. The averaged trajectory has constant control and is a classical
solution. Positive invariance is used through the membership of both trajectories in the
compact state set `K`. The explicit coordinate `IntervalIntegrable` hypothesis follows from
the measurability and essential boundedness assumptions on the finite period `0 < T`.

For SIR, take `n = 3`, `m = 1`, `f0 = sirDrift γ`, and `f = fun _ => sirControl`;
the sole control is the transmission rate. Thus rapid periodic relaxation of distancing
behaves like constant distancing at its time-averaged transmission rate.

Source: M. Sadeghi, J. M. Greene, E. D. Sontag, "Universal features of epidemic models under
social distancing guidelines", Annual Reviews in Control 51 (2021) 426–440, Appendix B,
Equations (43)–(45), doi:10.1016/j.arcontrol.2021.04.004.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

namespace WantedExt.Biology.Epidemiology.FastSwitchingDistancingWanted

open MeasureTheory Filter Topology

/-- The control-affine vector field `f₀(y) + ∑ i, u i • f i y` for control value `u`. -/
noncomputable def controlAffineField {n m : ℕ} (f0 : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin m → (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin m → ℝ) (y : Fin n → ℝ) :
    Fin n → ℝ :=
  f0 y + ∑ i, u i • f i y

/-- The time average `β̄ᵢ = (1/T) ∫₀ᵀ βᵢ(t) dt` of a `T`-periodic control. -/
noncomputable def averagedControl {m : ℕ} (beta : ℝ → Fin m → ℝ) (T : ℝ) : Fin m → ℝ :=
  fun i => T⁻¹ * ∫ t in (0 : ℝ)..T, beta t i

/-- SIR drift field `(0, -γ I, γ I)`, with coordinates `(S, I, R)`. -/
noncomputable def sirDrift (γ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, -γ * x 1, γ * x 1]

/-- SIR transmission field `(-S I, S I, 0)`, with coordinates `(S, I, R)`. -/
noncomputable def sirControl (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(x 0 * x 1), x 0 * x 1, 0]

/-- **Fast-switching averaging.** Let the control-affine fields be locally Lipschitz on a
compact state set `K`, and let `β` be periodic with positive period `T`, Lebesgue measurable
and essentially bounded. The continuous integral solutions `x_ω`, driven by `β(ωt)` for
`ω > 0`, and the classical averaged solution `x̄`, driven by `averagedControl beta T`, start
at the same state `x₀ ∈ K` and stay in `K`. Then `x_ω → x̄` uniformly on every `[0, t_f]`
with `t_f > 0` as `ω → ∞`. Integral solutions allow discontinuous switching controls.
The stated coordinate integrability follows from measurability and essential boundedness.

Source: Sadeghi, Greene and Sontag (2021), Appendix B, Equations (43)–(45),
doi:10.1016/j.arcontrol.2021.04.004. -/
theorem_wanted fastSwitching_tendstoUniformlyOn (n m : ℕ)
    (f0 : (Fin n → ℝ) → (Fin n → ℝ))
    (f : Fin m → (Fin n → ℝ) → (Fin n → ℝ))
    (K : Set (Fin n → ℝ))
    (beta : ℝ → Fin m → ℝ)
    (T : ℝ) (hT : 0 < T)
    (x0 : Fin n → ℝ) (hx0 : x0 ∈ K)
    (hK : IsCompact K)
    (hf0 : LocallyLipschitzOn K f0)
    (hf : ∀ i, LocallyLipschitzOn K (f i))
    (hbeta_meas : AEMeasurable beta volume)
    (hbeta_bdd : ∃ C : ℝ, ∀ᵐ t ∂volume, ‖beta t‖ ≤ C)
    (hbeta_per : Function.Periodic beta T)
    (hbeta_int : ∀ i, IntervalIntegrable (fun t => beta t i) volume 0 T)
    (x : ℝ → ℝ → Fin n → ℝ)
    (xbar : ℝ → Fin n → ℝ)
    (hx_init : ∀ ω, 0 < ω → x ω 0 = x0)
    (hx_sol : ∀ ω, 0 < ω →
      ContinuousOn (x ω) (Set.Ici 0) ∧
        ∀ t, 0 ≤ t → x ω t = x0 +
          ∫ s in (0 : ℝ)..t, controlAffineField f0 f (beta (ω * s)) (x ω s))
    (hx_mem : ∀ ω, 0 < ω → ∀ t, 0 ≤ t → x ω t ∈ K)
    (hxbar_init : xbar 0 = x0)
    (hxbar_sol : IsIntegralCurveOn xbar
      (fun _ y => controlAffineField f0 f (averagedControl beta T) y) (Set.Ici 0))
    (hxbar_mem : ∀ t, 0 ≤ t → xbar t ∈ K) :
    ∀ tf : ℝ, 0 < tf → TendstoUniformlyOn (fun ω : ℝ => x ω) xbar atTop (Set.Icc 0 tf)

end WantedExt.Biology.Epidemiology.FastSwitchingDistancingWanted
