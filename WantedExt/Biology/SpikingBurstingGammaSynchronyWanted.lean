/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Spiking, bursting and gamma synchrony

Formal target statements for five theorems of mathematical neuroscience on spiking neurons:

1. **Börgers–Kopell PING gamma rhythm (2003, 2005):** in the theta-neuron reduction of a
   pyramidal–interneuronal network, an excitatory (E) cell released by an inhibitory (I) volley
   whose GABA_A conductance `g e^{-t/τ}` decays with time constant `τ` fires its next spike at a
   time `T_g` with `T_g - τ log (g / I) → L` as `g → ∞` (so the gamma period is set by `τ`);
   E-cells released from any phase in `[-π, π - δ]` fire within a window that shrinks to zero
   as `g → ∞` (synchronization by strong inhibition); and for every cycle length `P` there is a
   sharp drive threshold below which an E-cell is suppressed.
2. **Wang–Buzsáki ING / van Vreeswijk–Abbott–Ermentrout (1994, 1996):** for two weakly coupled
   leaky integrate-and-fire (LIF) oscillators with alpha-function synapses of rate `α`, the phase
   interaction function `H` has `H'(0) < 0` for every `α > 0` and every drive `I₀ > 1`, so the
   in-phase state of the phase-reduced dynamics is asymptotically stable under inhibitory
   coupling and unstable under excitatory coupling; with frequency detuning `Δω` a phase-locked
   state exists if and only if `|Δω|` is at most the maximum of `|ε (H ψ - H (-ψ))|`, and beyond
   that threshold the phase difference drifts without bound.
3. **Carpenter–Hastings nerve-impulse traveling waves (1976, 1977):** for the FitzHugh–Nagumo
   nerve-conduction equations with a slow recovery variable (rate `ε`), for all small `ε > 0`
   there are a traveling action-potential pulse homoclinic to the resting state and periodic
   traveling wave trains.
4. **Rinzel–Terman square-wave bursting and chaos (1987, 1991, 1992):** for a slow–fast system
   `x' = f(x, y)`, `y' = ε g(x, y, μ)` with planar fast variable whose fast subsystem has the
   fold/homoclinic (square-wave) structure of Rinzel's classification, in the geometric class of
   Terman (as codified by Carter 2020), and a parameter `μ` that moves the slow nullcline through
   the homoclinic saddle, for every `δ > 0` and all small `ε > 0` some parameter within `δ` of
   the transition value carries a compact subset of a cross-section on which the transverse first
   return of the flow is conjugate to the full two-sided shift on two symbols (a Smale
   horseshoe).
5. **Keener–Hoppensteadt–Rinzel / Coombes–Bressloff LIF mode locking (1981, 1999):** for the
   sinusoidally forced LIF neuron `v' = -v / τ + I₀ + A sin (ω t)` with threshold `1` and reset
   `0`, when `I₀ - |A| > 1 / τ` the firing-phase map is the lift of an orientation-preserving
   circle homeomorphism, its rotation number is continuous and nonincreasing in the drive, rational
   values are exactly the mode-locked (periodic) firing patterns, and the integer `p : 1` Arnold
   tongues are exactly `|I₀ τ - 1 / (1 - e^{-2π p / (τ ω)})| ≤ |A| / √(τ⁻² + ω²)`; when instead
   `I₀ - |A| < 1 / τ` (with enough mean drive to fire), the firing map is discontinuous and never
   fires while the input is below the leak at threshold.

The PING and ING statements are the rigorous cores of the cited analyses: the PING network is
idealized so that every E-volley triggers an instantaneous I-volley (strong E-to-I coupling with
I-cells below their autonomous firing threshold), and the ING criterion is the weak-coupling
phase-reduced one of van Vreeswijk, Abbott and Ermentrout. The quantitative heterogeneity
thresholds (about `10 %` in the Wang–Buzsáki model), phase walk-through, overlapping Arnold tongues
and chaotic firing in the non-invertible regime are numerical findings in these sources and are
not stated. Carpenter's application to the Hodgkin–Huxley equations rests on hypotheses checked
numerically, so the traveling-wave theorem is stated for the FitzHugh–Nagumo equations, which her
theorem and Hastings's cover unconditionally.

Sources:
- C. Börgers and N. Kopell, *Synchronization in networks of excitatory and inhibitory neurons
  with sparse, random connectivity*, Neural Comput. 15 (2003), 509–538.
- C. Börgers and N. Kopell, *Effects of noisy drive on rhythms in networks of excitatory and
  inhibitory neurons*, Neural Comput. 17 (2005), 557–608.
- X.-J. Wang and G. Buzsáki, *Gamma oscillation by synaptic inhibition in a hippocampal
  interneuronal network model*, J. Neurosci. 16 (1996), 6402–6413.
- C. van Vreeswijk, L. F. Abbott and G. B. Ermentrout, *When inhibition not excitation
  synchronizes neural firing*, J. Comput. Neurosci. 1 (1994), 313–321.
- G. A. Carpenter, *A geometric approach to singular perturbation problems with applications to
  nerve impulse equations*, J. Differential Equations 23 (1977), 335–367.
- S. P. Hastings, *On the existence of homoclinic and periodic orbits for the FitzHugh–Nagumo
  equations*, Quart. J. Math. Oxford 27 (1976), 123–134.
- J. Rinzel, *A formal classification of bursting mechanisms in excitable systems*, in
  *Mathematical Topics in Population Biology, Morphogenesis and Neurosciences*, Lecture Notes in
  Biomathematics 71, Springer, Berlin, 1987, 267–281.
- D. Terman, *Chaotic spikes arising from a model of bursting in excitable membranes*, SIAM J.
  Appl. Math. 51 (1991), 1418–1450.
- D. Terman, *The transition from bursting to continuous spiking in excitable membrane models*,
  J. Nonlinear Sci. 2 (1992), 135–182.
- P. Carter, *Spike-adding canard explosion in a class of square-wave bursters*, J. Nonlinear Sci.
  30 (2020), 2613–2669.
- J. P. Keener, F. C. Hoppensteadt and J. Rinzel, *Integrate-and-fire models of nerve membrane
  response to oscillatory input*, SIAM J. Appl. Math. 41 (1981), 503–517.
- S. Coombes and P. C. Bressloff, *Mode locking and Arnold tongues in integrate-and-fire neural
  oscillators*, Phys. Rev. E 60 (1999), 2086–2096.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace WantedExt.Biology.SpikingBurstingGammaSynchronyWanted

/-! ## Börgers–Kopell PING gamma rhythm -/

/-- Theta-neuron vector field of an E-cell with tonic drive `I` at time `t` after an inhibitory
volley of peak conductance `g` decaying with time constant `τ`:
`θ' = 1 - cos θ + (1 + cos θ) (I - g e^{-t / τ})`. The cell spikes when `θ` crosses `π`. -/
noncomputable def pingThetaField (I g τ t θ : ℝ) : ℝ :=
  1 - Real.cos θ + (1 + Real.cos θ) * (I - g * Real.exp (-t / τ))

/-- `θ` solves the PING E-cell equation `θ' = pingThetaField I g τ t θ` for `t ≥ 0` with
`θ 0 = θ₀`. -/
def IsPingThetaSolution (I g τ θ₀ : ℝ) (θ : ℝ → ℝ) : Prop :=
  θ 0 = θ₀ ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt θ (pingThetaField I g τ t (θ t)) t

/-- First spike time after the inhibitory volley at `t = 0` of an E-cell started at phase `θ₀`:
the infimum of the times `T > 0` at which a solution from `θ₀` reaches `π` for the first time
(`0` if there is none). -/
noncomputable def pingSpikeTime (I g τ θ₀ : ℝ) : ℝ :=
  sInf {T : ℝ | 0 < T ∧ ∃ θ : ℝ → ℝ, IsPingThetaSolution I g τ θ₀ θ ∧ θ T = Real.pi ∧
    ∀ t ∈ Ico 0 T, θ t < Real.pi}

/-- **Börgers–Kopell PING gamma rhythm theorem** (Börgers–Kopell 2003, 2005), in the idealized
theta-neuron network where each E-volley triggers an instantaneous I-volley that resets the
inhibitory conductance to `g e^{-t / τ}`. Let `τ > 0` and E-cell drive `I > 0`.

1. (Well-posed spiking) For every `g ≥ 0` and `θ₀ ∈ [-π, π)` there is a solution `θ` of the E-cell
   equation from `θ₀`, every solution from `θ₀` agrees with it on `[0, ∞)`, and
   `T = pingSpikeTime I g τ θ₀` satisfies `0 < T`, `θ T = π` and `θ t < π` for `t ∈ [0, T)`. With
   `θ₀ = -π` (all E-cells just fired), `T` is the period of the synchronous PING rhythm.
2. (Gamma period set by `τ`) There is `L` with
   `pingSpikeTime I g τ (-π) - τ log (g / I) → L` as `g → ∞`.
3. (Synchronization by strong inhibition) For all `δ > 0` and `η > 0`, for all large `g`, any two
   E-cells released at phases `θ₀, θ₁ ∈ [-π, π - δ]` fire within `η` of each other.
4. (Suppression threshold) For `g > 0`, the spike time from `-π` is strictly decreasing in the
   drive on `(0, ∞)`, and for every cycle length `P > 0` there is `I_c > 0` such that an E-cell
   with drive `I' > 0` fires within the cycle (`pingSpikeTime I' g τ (-π) ≤ P`) if and only if
   `I_c ≤ I'`; less driven cells are suppressed. -/
theorem_wanted borgers_kopell_ping_gamma_synchronization
    (τ I : ℝ) (hτ : 0 < τ) (hI : 0 < I) :
    (∀ g : ℝ, 0 ≤ g → ∀ θ₀ ∈ Ico (-Real.pi) Real.pi,
      ∃ θ : ℝ → ℝ, IsPingThetaSolution I g τ θ₀ θ ∧
        (∀ θ' : ℝ → ℝ, IsPingThetaSolution I g τ θ₀ θ' → ∀ t : ℝ, 0 ≤ t → θ' t = θ t) ∧
        0 < pingSpikeTime I g τ θ₀ ∧ θ (pingSpikeTime I g τ θ₀) = Real.pi ∧
        ∀ t ∈ Ico 0 (pingSpikeTime I g τ θ₀), θ t < Real.pi) ∧
    (∃ L : ℝ, Tendsto (fun g : ℝ => pingSpikeTime I g τ (-Real.pi) - τ * Real.log (g / I))
      atTop (𝓝 L)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ᶠ g in atTop,
      ∀ θ₀ ∈ Icc (-Real.pi) (Real.pi - δ), ∀ θ₁ ∈ Icc (-Real.pi) (Real.pi - δ),
        |pingSpikeTime I g τ θ₀ - pingSpikeTime I g τ θ₁| < η) ∧
    ∀ g : ℝ, 0 < g →
      StrictAntiOn (fun I' : ℝ => pingSpikeTime I' g τ (-Real.pi)) (Ioi 0) ∧
      ∀ P : ℝ, 0 < P → ∃ Ic : ℝ, 0 < Ic ∧
        ∀ I' : ℝ, 0 < I' → (pingSpikeTime I' g τ (-Real.pi) ≤ P ↔ Ic ≤ I')

/-! ## Wang–Buzsáki ING and the van Vreeswijk–Abbott–Ermentrout criterion -/

/-- Period `T = log (I₀ / (I₀ - 1))` of the LIF neuron `V' = I₀ - V` (membrane time constant `1`)
with threshold `1`, reset `0` and drive `I₀ > 1`. -/
noncomputable def lifPeriod (I₀ : ℝ) : ℝ :=
  Real.log (I₀ / (I₀ - 1))

/-- Infinitesimal phase response curve `Z(t) = e^t / I₀` of that LIF neuron at time `t` after a
spike, extended `T`-periodically. A voltage kick `ΔV` at time `t` advances the next spike by
`Z(t) ΔV` to first order. -/
noncomputable def lifPhaseResponse (I₀ t : ℝ) : ℝ :=
  Real.exp (lifPeriod I₀ * Int.fract (t / lifPeriod I₀)) / I₀

/-- `T`-periodic synaptic drive produced by a presynaptic neuron firing at the times `k T`
through alpha-function synapses `α² s e^{-α s}`: at time `u = T fract (t / T)` after the last
spike it equals `∑ₖ α² (u + k T) e^{-α (u + k T)} =
α² e^{-α u} (u / (1 - q) + T q / (1 - q)²)` with `q = e^{-α T}`. -/
noncomputable def alphaSynapticDrive (α T t : ℝ) : ℝ :=
  α ^ 2 * Real.exp (-α * (T * Int.fract (t / T))) *
    (T * Int.fract (t / T) / (1 - Real.exp (-α * T)) +
      T * Real.exp (-α * T) / (1 - Real.exp (-α * T)) ^ 2)

/-- Phase interaction function `H(ψ) = (1 / T) ∫₀ᵀ Z(t) s(t + ψ) dt` of two identical LIF
oscillators with drive `I₀` coupled through alpha-function synapses of rate `α`: with coupling
strength `ε`, the phase-reduced dynamics is `θᵢ' = 1 + ε H(θⱼ - θᵢ)`, so the phase difference
`ψ = θ₂ - θ₁` obeys `ψ' = ε (H(-ψ) - H(ψ))`. -/
noncomputable def lifInteraction (I₀ α ψ : ℝ) : ℝ :=
  (1 / lifPeriod I₀) * ∫ t in (0 : ℝ)..lifPeriod I₀,
    lifPhaseResponse I₀ t * alphaSynapticDrive α (lifPeriod I₀) (t + ψ)

/-- **Inhibitory synchronization theorem** (van Vreeswijk–Abbott–Ermentrout 1994; the mechanism of
Wang–Buzsáki 1996 ING). Let `H = lifInteraction I₀ α` for drive `I₀ > 1` and synaptic rate
`α > 0`.

1. `H` is differentiable at `0` with `H'(0) < 0`.
2. (Inhibition synchronizes) For every inhibitory coupling `ε < 0` there is `δ > 0` such that every
   solution of `ψ' = ε (H(-ψ) - H(ψ))` on `[0, ∞)` with `|ψ 0| < δ` tends to `0`.
3. (Excitation desynchronizes) For every excitatory coupling `ε > 0` there is `ρ > 0` such that
   every solution of the same equation with `0 < |ψ 0| < ρ` reaches `|ψ t| ≥ ρ` at some `t ≥ 0`.
4. (Heterogeneity threshold) For coupling `ε` and frequency detuning `Δω`, let
   `M = ⨆ ψ, |ε (H ψ - H (-ψ))|`. The equation `ψ' = Δω + ε (H(-ψ) - H(ψ))` has a phase-locked
   equilibrium if and only if `|Δω| ≤ M`, and if `|Δω| > M` every solution satisfies
   `|ψ t| → ∞`. -/
theorem_wanted wang_buzsaki_ing_inhibitory_synchronization
    (I₀ α : ℝ) (hI₀ : 1 < I₀) (hα : 0 < α) :
    (∃ d : ℝ, d < 0 ∧ HasDerivAt (lifInteraction I₀ α) d 0) ∧
    (∀ ε : ℝ, ε < 0 → ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → HasDerivAt ψ
        (ε * (lifInteraction I₀ α (-ψ t) - lifInteraction I₀ α (ψ t))) t) →
      |ψ 0| < δ → Tendsto ψ atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ ψ : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → HasDerivAt ψ
        (ε * (lifInteraction I₀ α (-ψ t) - lifInteraction I₀ α (ψ t))) t) →
      0 < |ψ 0| → |ψ 0| < ρ → ∃ t : ℝ, 0 ≤ t ∧ ρ ≤ |ψ t|) ∧
    ∀ ε Δω : ℝ,
      let M := ⨆ ψ : ℝ, |ε * (lifInteraction I₀ α ψ - lifInteraction I₀ α (-ψ))|
      ((∃ ψ : ℝ, Δω + ε * (lifInteraction I₀ α (-ψ) - lifInteraction I₀ α ψ) = 0) ↔
        |Δω| ≤ M) ∧
      (M < |Δω| → ∀ ψ : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t → HasDerivAt ψ
          (Δω + ε * (lifInteraction I₀ α (-ψ t) - lifInteraction I₀ α (ψ t))) t) →
        Tendsto (fun t => |ψ t|) atTop atTop)

/-! ## Carpenter–Hastings traveling nerve impulses -/

/-- FitzHugh–Nagumo cubic `f(u) = u (1 - u) (u - a)` with excitation threshold `a`. -/
def fhnCubic (a u : ℝ) : ℝ :=
  u * (1 - u) * (u - a)

/-- `(U, U', W)` is a traveling wave of speed `c` of the FitzHugh–Nagumo nerve-conduction
equations `u_t = u_xx + f(u) - w`, `w_t = ε (u - γ w)` in the coordinate `ξ = x + c t`
(`u = U(x + c t)`, `w = W(x + c t)`): `U' = U'`, `(U')' = c U' - f(U) + W`,
`W' = ε (U - γ W) / c`. -/
def IsFhnTravelingWave (a γ ε c : ℝ) (U U' W : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ, HasDerivAt U (U' ξ) ξ ∧ HasDerivAt U' (c * U' ξ - fhnCubic a (U ξ) + W ξ) ξ ∧
    HasDerivAt W (ε * (U ξ - γ * W ξ) / c) ξ

/-- **Carpenter–Hastings traveling nerve-impulse theorem** (Hastings 1976; Carpenter 1977) for
the FitzHugh–Nagumo equations with threshold `a ∈ (0, 1 / 2)` and recovery constant `γ > 0`
with `γ (1 - a)² < 4`, so that the resting state `(0, 0)` is the only spatially uniform
equilibrium. There is `ε₀ > 0` such that for every recovery rate `ε ∈ (0, ε₀)`:

1. (Solitary pulse) there are a speed `c > 0` and a traveling wave `(U, U', W)` of speed `c` with
   `U, U', W → 0` as `ξ → ±∞` and `U ξ ≠ 0` for some `ξ`: an action potential homoclinic to rest;
2. (Wave trains) there are a speed `c > 0`, a wavelength `L > 0` and an `L`-periodic traveling
   wave `(U, U', W)` of speed `c` with `U` not constant. -/
theorem_wanted carpenter_nerve_impulse_traveling_waves
    (a γ : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) (hγ : 0 < γ) (hγa : γ * (1 - a) ^ 2 < 4) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
      (∃ c : ℝ, 0 < c ∧ ∃ U U' W : ℝ → ℝ, IsFhnTravelingWave a γ ε c U U' W ∧
        Tendsto U atTop (𝓝 0) ∧ Tendsto U atBot (𝓝 0) ∧
        Tendsto U' atTop (𝓝 0) ∧ Tendsto U' atBot (𝓝 0) ∧
        Tendsto W atTop (𝓝 0) ∧ Tendsto W atBot (𝓝 0) ∧ ∃ ξ : ℝ, U ξ ≠ 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ L : ℝ, 0 < L ∧ ∃ U U' W : ℝ → ℝ, IsFhnTravelingWave a γ ε c U U' W ∧
        Function.Periodic U L ∧ Function.Periodic U' L ∧ Function.Periodic W L ∧
        ∃ ξ₁ ξ₂ : ℝ, U ξ₁ ≠ U ξ₂

/-! ## Rinzel–Terman square-wave bursting and chaos -/

/-- Jacobian of the fast subsystem `x' = f(x, y)` (slow variable `y` frozen) at `x`, as a linear
map of `ℝ × ℝ`. -/
noncomputable def fastJacobian (f : ℝ × ℝ → ℝ → ℝ × ℝ) (x : ℝ × ℝ) (y : ℝ) :
    ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  (fderiv ℝ (fun z => f z y) x).toLinearMap

/-- `φ` is an orbit of the fast subsystem `x' = f(x, y)`. -/
def IsFastOrbit (f : ℝ × ℝ → ℝ → ℝ × ℝ) (y : ℝ) (φ : ℝ → ℝ × ℝ) : Prop :=
  ∀ s : ℝ, HasDerivAt φ (f (φ s) y) s

/-- `γ` is a nonconstant `T`-periodic orbit of the fast subsystem `x' = f(x, y)`. -/
def IsFastPeriodicOrbit (f : ℝ × ℝ → ℝ → ℝ × ℝ) (y : ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ IsFastOrbit f y γ ∧ ∃ s₁ s₂ : ℝ, γ s₁ ≠ γ s₂

/-- `η` is an orbit of the fast subsystem `x' = f(x, y)` homoclinic to the equilibrium `p`. -/
def IsFastHomoclinic (f : ℝ × ℝ → ℝ → ℝ × ℝ) (y : ℝ) (p : ℝ × ℝ) (η : ℝ → ℝ × ℝ) : Prop :=
  IsFastOrbit f y η ∧ Tendsto η atTop (𝓝 p) ∧ Tendsto η atBot (𝓝 p) ∧ ∃ s : ℝ, η s ≠ p

/-- `ψ` solves the adjoint variational equation `ψ' = -ψ ∘ D_x f(η(t), y)` along the fast orbit
`η` (covectors written as continuous linear functionals). -/
def IsFastAdjointSolution (f : ℝ × ℝ → ℝ → ℝ × ℝ) (y : ℝ) (η : ℝ → ℝ × ℝ)
    (ψ : ℝ → ℝ × ℝ →L[ℝ] ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt ψ (-((ψ t).comp (fderiv ℝ (fun z => f z y) (η t)))) t

/-- Melnikov integral `∫ ψ(t) (∂_y f(η(t), y)) dt` measuring the splitting of the homoclinic orbit
`η` as the frozen slow variable moves away from `y`. -/
noncomputable def fastMelnikovIntegral (f : ℝ × ℝ → ℝ → ℝ × ℝ) (y : ℝ) (η : ℝ → ℝ × ℝ)
    (ψ : ℝ → ℝ × ℝ →L[ℝ] ℝ) : ℝ :=
  ∫ t : ℝ, ψ t (deriv (fun y' => f (η t) y') y)

/-- Slow drift `(1 / T) ∫₀ᵀ g(γ(s), y, μ) ds` averaged over a fast periodic orbit `γ` of
period `T`. -/
noncomputable def averagedSlowDrift (g : ℝ × ℝ → ℝ → ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (T y μ : ℝ) : ℝ :=
  (1 / T) * ∫ s in (0 : ℝ)..T, g (γ s) y μ

/-- `Λ` is a horseshoe of the slow–fast flow `x' = f(x, y)`, `y' = ε g(x, y, μ)` on a local
cross-section `U ∩ {y = y₀}` (`U` open): `Λ` is a compact subset of `U ∩ {y = y₀}` on which the
flow crosses upward (`g > 0`), the first upward return `R : Λ → Λ` to `U ∩ {y = y₀}` (the
solution from `z` reaches `R z` at the return time `ret z`, which depends continuously on `z`,
and meets `U ∩ {y = y₀}` in between only where `g ≤ 0`) leaves `Λ` invariant, and `R` is
topologically conjugate to the left shift on `ℤ → Bool`. -/
def IsBurstingHorseshoe (f : ℝ × ℝ → ℝ → ℝ × ℝ) (g : ℝ × ℝ → ℝ → ℝ → ℝ) (ε μ y₀ : ℝ)
    (Λ : Set ((ℝ × ℝ) × ℝ)) : Prop :=
  IsCompact Λ ∧ (∀ z ∈ Λ, z.2 = y₀ ∧ 0 < g z.1 y₀ μ) ∧
    ∃ U : Set ((ℝ × ℝ) × ℝ), IsOpen U ∧ Λ ⊆ U ∧
      ∃ R : Λ → Λ, ∃ h : Λ ≃ₜ (ℤ → Bool), (∀ z : Λ, h (R z) = fun n => h z (n + 1)) ∧
        ∃ ret : Λ → ℝ, Continuous ret ∧ ∀ z : Λ, 0 < ret z ∧
          ∃ w : ℝ → (ℝ × ℝ) × ℝ, w 0 = z ∧ w (ret z) = R z ∧
            (∀ t : ℝ, HasDerivAt w (f (w t).1 (w t).2, ε * g (w t).1 (w t).2 μ) t) ∧
            ∀ t ∈ Ioo 0 (ret z), w t ∈ U → (w t).2 = y₀ → g (w t).1 y₀ μ ≤ 0

/-- **Rinzel–Terman square-wave bursting chaos theorem** (Rinzel 1987; Terman 1991, 1992), for
Terman's class of square-wave bursters as codified by Carter (2020). Let `f : ℝ² × ℝ → ℝ²` and
`g : ℝ² × ℝ × ℝ → ℝ` be smooth and consider `x' = f(x, y)`, `y' = ε g(x, y, μ)`, with
`y_L < y_h < y_R < y_p`. Assume:

- (Z-shaped critical curve) the fast equilibria are exactly the bottom branch `p_b y` for
  `y ≤ y_R`, the middle branch `p_m y` for `y ∈ [y_L, y_R]` and the upper branch `p_u y` for
  `y ≥ y_L`, these maps are continuous there, the three are pairwise distinct for
  `y ∈ (y_L, y_R)`, and they coalesce in folds `p_b y_R = p_m y_R`, `p_u y_L = p_m y_L`;
- (Stability) for `y < y_R` the Jacobian at `p_b y` has positive determinant and negative trace
  (attracting), and for `y ∈ (y_L, y_R)` the Jacobian at `p_m y` has negative determinant (saddle);
- (Saddle homoclinic orbit) at `y_h` there is an orbit `η` homoclinic to `p_m y_h`, the saddle
  quantity is negative (negative trace at `p_m y_h`), and a bounded nonzero solution `ψ` of the
  adjoint variational equation along `η` gives an integrable, nonzero Melnikov integral, so `η`
  breaks transversally as `y` moves through `y_h`;
- (Active phase) for `y ∈ (y_h, y_p)`, `Γ y` is a periodic orbit of period `T y`, jointly
  continuous in `(y, s)`, with `∫₀^{T y} tr D_x f(Γ y s, y) ds < 0` (its nontrivial Floquet
  multiplier is less than `1`), and `T y → ∞` as `y → y_h⁺`;
- (Unstable manifold of the saddle) for `y ∈ (y_L, y_R)` the two branches `φ₋ y`, `φ₊ y` of the
  unstable manifold of `p_m y` are fast orbits leaving `p_m y`, disjoint from each other and
  from `p_m y`, with `φ₋ y → p_b y`; the branch `φ₊ y` tends to `p_b y` for `y ∈ (y_L, y_h)`,
  equals `η` at `y_h`, and approaches `Γ y` (distance to its range tends to `0`) for
  `y ∈ (y_h, y_R)`;
- (Jump at the fold) at `y_R` a fast orbit `φ_R` leaves `p_b y_R` and approaches `Γ y_R`;
- (Slow flow at `μ*`) `g (p_b y) y μ* > 0` for `y ∈ [y_L, y_R]` (silent phase), the averaged
  drift of `g (·) y μ*` over `Γ y` is negative for `y ∈ (y_h, y_R]` (active phase), the slow
  nullcline passes through the homoclinic saddle, `g (p_m y_h) y_h μ* = 0`, and
  `μ ↦ g (p_m y_h) y_h μ` has a nonzero derivative at `μ*`.

Then for every `δ > 0` there is `ε₀ > 0` such that for every `ε ∈ (0, ε₀)` some parameter `μ`
with `|μ - μ*| < δ` and some section level `y₀ ∈ (y_h, y_R)` carry a horseshoe of the slow–fast
flow (`IsBurstingHorseshoe`). -/
theorem_wanted rinzel_terman_square_wave_bursting_chaos
    (f : ℝ × ℝ → ℝ → ℝ × ℝ) (g : ℝ × ℝ → ℝ → ℝ → ℝ)
    (hf : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => f p.1 p.2)
    (hg : ContDiff ℝ ∞ fun p : ((ℝ × ℝ) × ℝ) × ℝ => g p.1.1 p.1.2 p.2)
    (yL yh yR yp μstar : ℝ) (hLh : yL < yh) (hhR : yh < yR) (hRp : yR < yp)
    (pb pm pu : ℝ → ℝ × ℝ) (hpbc : ContinuousOn pb (Iic yR))
    (hpmc : ContinuousOn pm (Icc yL yR)) (hpuc : ContinuousOn pu (Ici yL))
    (heq : ∀ (x : ℝ × ℝ) (y : ℝ), f x y = 0 ↔
      (y ≤ yR ∧ x = pb y) ∨ (y ∈ Icc yL yR ∧ x = pm y) ∨ (yL ≤ y ∧ x = pu y))
    (hdist : ∀ y ∈ Ioo yL yR, pb y ≠ pm y ∧ pm y ≠ pu y ∧ pb y ≠ pu y)
    (hfoldR : pb yR = pm yR) (hfoldL : pu yL = pm yL)
    (hpb : ∀ y : ℝ, y < yR → 0 < LinearMap.det (fastJacobian f (pb y) y) ∧
      LinearMap.trace ℝ (ℝ × ℝ) (fastJacobian f (pb y) y) < 0)
    (hpm : ∀ y ∈ Ioo yL yR, LinearMap.det (fastJacobian f (pm y) y) < 0)
    (η : ℝ → ℝ × ℝ) (hη : IsFastHomoclinic f yh (pm yh) η)
    (hsaddle : LinearMap.trace ℝ (ℝ × ℝ) (fastJacobian f (pm yh) yh) < 0)
    (ψ : ℝ → ℝ × ℝ →L[ℝ] ℝ) (hψ : IsFastAdjointSolution f yh η ψ)
    (hψb : ∃ C : ℝ, ∀ t : ℝ, ‖ψ t‖ ≤ C) (hψ0 : ∃ t : ℝ, ψ t ≠ 0)
    (hmelint : MeasureTheory.Integrable fun t : ℝ => ψ t (deriv (fun y' => f (η t) y') yh))
    (hmel : fastMelnikovIntegral f yh η ψ ≠ 0)
    (Γ : ℝ → ℝ → ℝ × ℝ) (T : ℝ → ℝ)
    (hΓ : ∀ y ∈ Ioo yh yp, IsFastPeriodicOrbit f y (Γ y) (T y))
    (hΓc : ContinuousOn (fun q : ℝ × ℝ => Γ q.1 q.2) (Ioo yh yp ×ˢ univ))
    (hΓs : ∀ y ∈ Ioo yh yp,
      ∫ s in (0 : ℝ)..T y, LinearMap.trace ℝ (ℝ × ℝ) (fastJacobian f (Γ y s) y) < 0)
    (hT : Tendsto T (𝓝[>] yh) atTop)
    (φm φp : ℝ → ℝ → ℝ × ℝ)
    (hW : ∀ y ∈ Ioo yL yR, IsFastOrbit f y (φm y) ∧ IsFastOrbit f y (φp y) ∧
      Tendsto (φm y) atBot (𝓝 (pm y)) ∧ Tendsto (φp y) atBot (𝓝 (pm y)) ∧
      (∀ s t : ℝ, φm y s ≠ φp y t) ∧ (∀ s : ℝ, φm y s ≠ pm y ∧ φp y s ≠ pm y) ∧
      Tendsto (φm y) atTop (𝓝 (pb y)))
    (hWlow : ∀ y ∈ Ioo yL yh, Tendsto (φp y) atTop (𝓝 (pb y)))
    (hWhom : φp yh = η)
    (hWper : ∀ y ∈ Ioo yh yR,
      Tendsto (fun t => Metric.infDist (φp y t) (range (Γ y))) atTop (𝓝 0))
    (φR : ℝ → ℝ × ℝ) (hjump : IsFastOrbit f yR φR ∧ Tendsto φR atBot (𝓝 (pb yR)) ∧
      (∀ s : ℝ, φR s ≠ pb yR) ∧
      Tendsto (fun t => Metric.infDist (φR t) (range (Γ yR))) atTop (𝓝 0))
    (hsilent : ∀ y ∈ Icc yL yR, 0 < g (pb y) y μstar)
    (hactive : ∀ y ∈ Ioc yh yR, averagedSlowDrift g (Γ y) (T y) y μstar < 0)
    (hnull : g (pm yh) yh μstar = 0)
    (htrans : ∃ D : ℝ, D ≠ 0 ∧ HasDerivAt (fun μ => g (pm yh) yh μ) D μstar) :
    ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
      ∃ μ ∈ Ioo (μstar - δ) (μstar + δ), ∃ y₀ ∈ Ioo yh yR,
        ∃ Λ : Set ((ℝ × ℝ) × ℝ), IsBurstingHorseshoe f g ε μ y₀ Λ

/-! ## Keener–Hoppensteadt–Rinzel and Coombes–Bressloff LIF mode locking -/

/-- Membrane potential at time `t` of the LIF neuron `v' = -v / τ + I₀ + A sin (w t)` reset to
`v = 0` at time `s`: `v(t) = ∫ₛᵗ e^{-(t - u) / τ} (I₀ + A sin (w u)) du`. -/
noncomputable def lifVoltage (τ I₀ A w s t : ℝ) : ℝ :=
  ∫ u in s..t, Real.exp (-(t - u) / τ) * (I₀ + A * Real.sin (w * u))

/-- Next firing time after a reset at time `s`: the infimum of the times `t > s` at which the
membrane potential reaches the threshold `1` (`0` if there is none). -/
noncomputable def lifFiringTime (τ I₀ A w s : ℝ) : ℝ :=
  sInf {t : ℝ | s < t ∧ lifVoltage τ I₀ A w s t = 1}

/-- Firing-phase map `F(φ) = (w / 2π) · lifFiringTime (2π φ / w)`, measuring firing times in
forcing periods `2π / w`. -/
noncomputable def lifPhaseMap (τ I₀ A w φ : ℝ) : ℝ :=
  w / (2 * Real.pi) * lifFiringTime τ I₀ A w (2 * Real.pi / w * φ)

/-- Rotation number of the firing-phase map: the limit of `Fⁿ(0) / n`, the mean number of
forcing periods per interspike interval (`limUnder` junk value if the limit does not exist). -/
noncomputable def lifRotationNumber (τ I₀ A w : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => (lifPhaseMap τ I₀ A w)^[n] 0 / n

/-- **Mode-locking and Arnold-tongue theorem for the forced LIF neuron**
(Keener–Hoppensteadt–Rinzel 1981; Coombes–Bressloff 1999). Let `τ > 0`, `w > 0` and consider the
region `I₀ - |A| > 1 / τ`, where the input always exceeds the leak at threshold.

1. (Firing) For every reset time `s`, `t = lifFiringTime τ I₀ A w s` satisfies `s < t`,
   `lifVoltage τ I₀ A w s t = 1` and `lifVoltage τ I₀ A w s u < 1` for `u ∈ (s, t)`.
2. (Circle homeomorphism) The firing-phase map is a continuous, strictly increasing
   `CircleDeg1Lift`.
3. (Rotation number) `Fⁿ(φ) / n → lifRotationNumber τ I₀ A w` for every `φ`.
4. (Mode locking) For `p : ℤ` and `q ≥ 1`, the rotation number equals `p / q` if and only if
   some phase satisfies `F^[q] φ = φ + p` (a `q`-spike firing pattern repeating every `p` forcing
   periods).
5. (Integer Arnold tongues) For `p ≥ 1`, the rotation number equals `p` if and only if
   `|I₀ τ - 1 / (1 - e^{-2π p / (τ w)})| ≤ |A| / √(τ⁻² + w²)`.
6. The rotation number is continuous in `(I₀, A)` on the region and nonincreasing in `I₀`. -/
theorem_wanted coombes_bressloff_lif_mode_locking
    (τ w : ℝ) (hτ : 0 < τ) (hω : 0 < w) :
    (∀ I₀ A : ℝ, |A| + 1 / τ < I₀ →
      (∀ s : ℝ, s < lifFiringTime τ I₀ A w s ∧
        lifVoltage τ I₀ A w s (lifFiringTime τ I₀ A w s) = 1 ∧
        ∀ u ∈ Ioo s (lifFiringTime τ I₀ A w s), lifVoltage τ I₀ A w s u < 1) ∧
      (∃ F : CircleDeg1Lift, ⇑F = lifPhaseMap τ I₀ A w ∧ Continuous F ∧ StrictMono F) ∧
      (∀ φ : ℝ, Tendsto (fun n : ℕ => (lifPhaseMap τ I₀ A w)^[n] φ / n) atTop
        (𝓝 (lifRotationNumber τ I₀ A w))) ∧
      (∀ p : ℤ, ∀ q : ℕ, 0 < q → (lifRotationNumber τ I₀ A w = p / q ↔
        ∃ φ : ℝ, (lifPhaseMap τ I₀ A w)^[q] φ = φ + p)) ∧
      ∀ p : ℕ, 0 < p → (lifRotationNumber τ I₀ A w = p ↔
        |I₀ * τ - 1 / (1 - Real.exp (-(2 * Real.pi * p) / (τ * w)))| ≤
          |A| / Real.sqrt ((1 / τ) ^ 2 + w ^ 2))) ∧
    ContinuousOn (fun x : ℝ × ℝ => lifRotationNumber τ x.1 x.2 w) {x | |x.2| + 1 / τ < x.1} ∧
    ∀ A I₀ I₁ : ℝ, |A| + 1 / τ < I₀ → I₀ ≤ I₁ →
      lifRotationNumber τ I₁ A w ≤ lifRotationNumber τ I₀ A w

/-- **Discontinuous firing map beyond the invertibility threshold**
(Keener–Hoppensteadt–Rinzel 1981; Coombes–Bressloff 1999). Let `τ > 0`, `w > 0`, and let the
drive satisfy `(1 / τ) (1 + |A| / √(τ⁻² + w²)) < I₀ < 1 / τ + |A|`: the input
`I₀ + A sin (w t)` falls below the leak `1 / τ` at threshold during part of each period, but the
mean drive makes every reset trajectory fire. Then:

1. every reset trajectory reaches threshold, and `t = lifFiringTime τ I₀ A w s` is its first
   passage: `s < t`, `lifVoltage τ I₀ A w s t = 1` and `lifVoltage τ I₀ A w s u < 1` for
   `u ∈ (s, t)`;
2. the firing map commutes with the forcing period:
   `lifFiringTime (s + 2π / w) = lifFiringTime s + 2π / w`;
3. firing only occurs while the input is at least the leak at threshold:
   `1 / τ ≤ I₀ + A sin (w · lifFiringTime s)`;
4. the firing map `s ↦ lifFiringTime τ I₀ A w s` is not continuous. -/
theorem_wanted coombes_bressloff_lif_discontinuous_firing_map
    (τ w I₀ A : ℝ) (hτ : 0 < τ) (hω : 0 < w)
    (hfire : 1 / τ * (1 + |A| / Real.sqrt ((1 / τ) ^ 2 + w ^ 2)) < I₀)
    (hsub : I₀ < 1 / τ + |A|) :
    (∀ s : ℝ, s < lifFiringTime τ I₀ A w s ∧
      lifVoltage τ I₀ A w s (lifFiringTime τ I₀ A w s) = 1 ∧
      ∀ u ∈ Ioo s (lifFiringTime τ I₀ A w s), lifVoltage τ I₀ A w s u < 1) ∧
    (∀ s : ℝ, lifFiringTime τ I₀ A w (s + 2 * Real.pi / w) =
      lifFiringTime τ I₀ A w s + 2 * Real.pi / w) ∧
    (∀ s : ℝ, 1 / τ ≤ I₀ + A * Real.sin (w * lifFiringTime τ I₀ A w s)) ∧
    ¬ Continuous (lifFiringTime τ I₀ A w)

end WantedExt.Biology.SpikingBurstingGammaSynchronyWanted
