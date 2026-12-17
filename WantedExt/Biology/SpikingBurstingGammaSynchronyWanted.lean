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

Target statements on spiking neuron models: the release of a theta neuron from an inhibitory
pulse that decays exponentially, phase locking of two weakly coupled leaky integrate-and-fire
oscillators with alpha-function synapses, travelling pulses and wave trains of the
FitzHugh–Nagumo equations for small recovery rate, Smale horseshoes in square-wave bursters, and
the firing map of the leaky integrate-and-fire neuron with sinusoidal input in its invertible and
non-invertible regimes. Each statement says in its own docstring which of its clauses the cited
sources state, and where.

## References

- C. Börgers and N. Kopell, *Synchronization in networks of excitatory and inhibitory neurons
  with sparse, random connectivity*, Neural Comput. 15 (2003), 509–538.
- C. van Vreeswijk, L. F. Abbott and G. B. Ermentrout, *When inhibition not excitation
  synchronizes neural firing*, J. Comput. Neurosci. 1 (1994), 313–321.
- X.-J. Wang and G. Buzsáki, *Gamma oscillation by synaptic inhibition in a hippocampal
  interneuronal network model*, J. Neurosci. 16 (1996), 6402–6413.
- S. P. Hastings, *On the existence of homoclinic and periodic orbits for the FitzHugh–Nagumo
  equations*, Quart. J. Math. Oxford (2) 27 (1976), 123–134 (not read; unverified).
- G. A. Carpenter, *A geometric approach to singular perturbation problems with applications to
  nerve impulse equations*, J. Differential Equations 23 (1977), 335–367 (not read; unverified).
- G. Arioli and H. Koch, *Existence and stability of traveling pulse solutions of the
  FitzHugh–Nagumo equation*, Nonlinear Anal. 113 (2015), 51–70.
- J. Rinzel, *A formal classification of bursting mechanisms in excitable systems*, in
  Proceedings of the International Congress of Mathematicians (Berkeley, 1986), 1987,
  1578–1593.
- D. Terman, *Chaotic spikes arising from a model of bursting in excitable membranes*, SIAM J.
  Appl. Math. 51 (1991), 1418–1450 (not read; unverified).
- D. Terman, *The transition from bursting to continuous spiking in excitable membrane models*,
  J. Nonlinear Sci. 2 (1992), 135–182 (not read; unverified).
- P. Carter, *Spike-adding canard explosion in a class of square-wave bursters*, J. Nonlinear Sci.
  30 (2020), 2613–2669.
- J. P. Keener, F. C. Hoppensteadt and J. Rinzel, *Integrate-and-fire models of nerve membrane
  response to oscillatory input*, SIAM J. Appl. Math. 41 (1981), 503–517 (not read; unverified).
- S. Coombes and P. C. Bressloff, *Mode locking and Arnold tongues in integrate-and-fire neural
  oscillators*, Phys. Rev. E 60 (1999), 2086–2096 (not read; unverified).
- R. Brette, *Dynamics of one-dimensional spiking neuron models*, J. Math. Biol. 48 (2004),
  38–56.
- P. C. Bressloff, *Lectures in mathematical neuroscience*, IAS/Park City Mathematics Series
  lecture notes.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace WantedExt.Biology.SpikingBurstingGammaSynchronyWanted

/-! ## Release of a theta neuron from decaying inhibition (Börgers–Kopell) -/

/-- **Solution of the theta-neuron equation under decaying inhibition.**
Let $I$, $g$, $\tau$ and $\theta_0$ be real numbers. A function $\theta : \mathbb{R} \to \mathbb{R}$
is a solution from $\theta_0$ when $\theta(0) = \theta_0$ and, at every $t \ge 0$, $\theta$ is
differentiable with

$$\theta'(t) = 1 - \cos\theta(t) + \bigl(1 + \cos\theta(t)\bigr)\bigl(I - g e^{-t/\tau}\bigr).$$

Differentiability at $t = 0$ is two-sided, and nothing is required for $t < 0$.

Source: C. Börgers and N. Kopell, Synchronization in networks of excitatory and inhibitory
neurons with sparse, random connectivity, Neural Comput. 15 (2003), 509–538, Section 4.1,
Eqs. (4.3)–(4.4), p. 519: the same initial value problem for a theta neuron with drive $I > 0$
that receives at time $0$ an inhibitory pulse of strength $g > 0$ decaying with time constant
$\tau$ (written $\tau_I$ there), with $-\pi < \theta_0 < \pi$ and the equation required for
$t > 0$. -/
def IsPingThetaSolution (I g τ θ₀ : ℝ) (θ : ℝ → ℝ) : Prop :=
  θ 0 = θ₀ ∧ ∀ t : ℝ, 0 ≤ t →
    HasDerivAt θ (1 - Real.cos (θ t) + (1 + Real.cos (θ t)) * (I - g * Real.exp (-t / τ))) t

/-- **Release of a theta neuron from decaying inhibition (Börgers–Kopell), as a statement to
prove.**
Let $\tau > 0$ and $I > 0$. For real $I'$, $g$ and $\theta_0$, a solution with drive $I'$ from
$\theta_0$ is a function $\theta : \mathbb{R} \to \mathbb{R}$ with $\theta(0) = \theta_0$ that is
differentiable at every $t \ge 0$ (two-sided at $t = 0$) with

$$\theta'(t) = 1 - \cos\theta(t) + \bigl(1 + \cos\theta(t)\bigr)\bigl(I' - g e^{-t/\tau}\bigr).$$

The spike time $T(I', g, \theta_0)$ is the infimum of the set of $T' > 0$ for which some solution
with drive $I'$ from $\theta_0$ satisfies $\theta(T') = \pi$ and $\theta(t) < \pi$ for all
$t \in [0, T')$, with the convention that the infimum of the empty set is $0$. Then:

1. for every $g \ge 0$ and $\theta_0 \in [-\pi, \pi)$ there is a solution $\theta$ with drive $I$
   from $\theta_0$ such that every solution with drive $I$ from $\theta_0$ agrees with $\theta$
   on $[0, \infty)$, and $T = T(I, g, \theta_0)$ satisfies $T > 0$, $\theta(T) = \pi$ and
   $\theta(t) < \pi$ for all $t \in [0, T)$;
2. there is a real $L$ with $T(I, g, -\pi) - \tau \log(g/I) \to L$ as $g \to \infty$;
3. for all $\delta > 0$ and $\eta > 0$ there is $g_1$ such that for all $g \ge g_1$ and all
   $\theta_0, \theta_1 \in [-\pi, \pi - \delta]$,
   $|T(I, g, \theta_0) - T(I, g, \theta_1)| < \eta$;
4. for every $g > 0$ the map $I' \mapsto T(I', g, -\pi)$ is strictly decreasing on
   $(0, \infty)$, and for every $P > 0$ there is $I_c > 0$ such that every $I' > 0$ satisfies
   $T(I', g, -\pi) \le P$ if and only if $I_c \le I'$.

Source: C. Börgers and N. Kopell, Synchronization in networks of excitatory and inhibitory
neurons with sparse, random connectivity, Neural Comput. 15 (2003), 509–538, Section 4.1,
pp. 519–521. Eqs. (4.3)–(4.4) are the equation above. Eqs. (4.9)–(4.11) give the time at which
the strongly attracting trajectory of the phase portrait (the stable river of Figure 5C) reaches
$\pi$ as $\tau \log g - \tau \log(I - J^*)$, where $J^* \in (0, I)$, the value of
$I - g e^{-t/\tau}$ at that time, does not depend on $g$. The text argues from the phase
portrait, without proof, that for large $g$ solutions from phases not close to $\pi$ are drawn
to that trajectory; this is the content of clauses 2 and 3. The source does not prove
clauses 1–4; clauses 1 and 4 are part of this formalization. -/
theorem_wanted borgers_kopell_ping_gamma_synchronization
    (τ I : ℝ) (hτ : 0 < τ) (hI : 0 < I) :
    let T : ℝ → ℝ → ℝ → ℝ := fun I' g θ₀ =>
      sInf {T' : ℝ | 0 < T' ∧ ∃ θ : ℝ → ℝ, IsPingThetaSolution I' g τ θ₀ θ ∧ θ T' = Real.pi ∧
        ∀ t ∈ Ico 0 T', θ t < Real.pi}
    (∀ g : ℝ, 0 ≤ g → ∀ θ₀ ∈ Ico (-Real.pi) Real.pi,
      ∃ θ : ℝ → ℝ, IsPingThetaSolution I g τ θ₀ θ ∧
        (∀ θ' : ℝ → ℝ, IsPingThetaSolution I g τ θ₀ θ' → ∀ t : ℝ, 0 ≤ t → θ' t = θ t) ∧
        0 < T I g θ₀ ∧ θ (T I g θ₀) = Real.pi ∧
        ∀ t ∈ Ico 0 (T I g θ₀), θ t < Real.pi) ∧
    (∃ L : ℝ, Tendsto (fun g : ℝ => T I g (-Real.pi) - τ * Real.log (g / I))
      atTop (𝓝 L)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ᶠ g in atTop,
      ∀ θ₀ ∈ Icc (-Real.pi) (Real.pi - δ), ∀ θ₁ ∈ Icc (-Real.pi) (Real.pi - δ),
        |T I g θ₀ - T I g θ₁| < η) ∧
    ∀ g : ℝ, 0 < g →
      StrictAntiOn (fun I' : ℝ => T I' g (-Real.pi)) (Ioi 0) ∧
      ∀ P : ℝ, 0 < P → ∃ Ic : ℝ, 0 < Ic ∧
        ∀ I' : ℝ, 0 < I' → (T I' g (-Real.pi) ≤ P ↔ Ic ≤ I')

/-! ## Wang–Buzsáki ING and the van Vreeswijk–Abbott–Ermentrout criterion -/

/-- **Phase locking of two weakly coupled leaky integrate-and-fire oscillators with
alpha-function synapses, as a statement to prove.**
Let $I_0 > 1$ and $\alpha > 0$, and let $T = \log\bigl(I_0/(I_0 - 1)\bigr)$. For real $t$ write
$u(t) = T\{t/T\} \in [0, T)$, where $\{x\} = x - \lfloor x \rfloor$ is the fractional part, let
$q = e^{-\alpha T}$, and let

$$Z(t) = \frac{e^{u(t)}}{I_0}, \qquad
s(t) = \alpha^2 e^{-\alpha u(t)} \Bigl(\frac{u(t)}{1 - q} + \frac{T q}{(1 - q)^2}\Bigr), \qquad
H(\psi) = \frac{1}{T} \int_0^T Z(t)\, s(t + \psi)\, dt.$$

Then:

1. $H$ is differentiable at $0$ and $H'(0) < 0$;
2. for every $\varepsilon < 0$ there is $\delta > 0$ such that every function
   $\psi : \mathbb{R} \to \mathbb{R}$ that is differentiable at every $t \ge 0$ with
   $\psi'(t) = \varepsilon\bigl(H(-\psi(t)) - H(\psi(t))\bigr)$ and has $|\psi(0)| < \delta$
   satisfies $\psi(t) \to 0$ as $t \to \infty$;
3. for every $\varepsilon > 0$ there is $\rho > 0$ such that every function $\psi$ as in clause 2,
   for this $\varepsilon$ and with $0 < |\psi(0)| < \rho$, has $|\psi(t)| \ge \rho$ for some
   $t \ge 0$;
4. for all real $\varepsilon$ and $\Delta\omega$, let $M$ be the supremum over real $\psi$ of
   $|\varepsilon(H(\psi) - H(-\psi))|$, taken to be $0$ if these values are unbounded; then
   $\Delta\omega + \varepsilon\bigl(H(-\psi) - H(\psi)\bigr) = 0$ for some real $\psi$ if and
   only if $|\Delta\omega| \le M$, and if $M < |\Delta\omega|$, every function $\psi$ that is
   differentiable at every $t \ge 0$ with
   $\psi'(t) = \Delta\omega + \varepsilon\bigl(H(-\psi(t)) - H(\psi(t))\bigr)$ satisfies
   $|\psi(t)| \to \infty$ as $t \to \infty$.

Source: C. van Vreeswijk, L. F. Abbott and G. B. Ermentrout, When inhibition not excitation
synchronizes neural firing, J. Comput. Neurosci. 1 (1994), 313–321. Clause 1 is the sign
computation of the section Integrate and Fire Models, Eqs. (2.10)–(2.15) and the remark after
Eq. (2.15), pp. 315–316: for the model of Eq. (2.1) with constant drive $I_0$, threshold $1$ and
reset $0$, and the periodic alpha-function input of Eq. (2.6), whose unit-strength case is $s$,
the function $G(\varphi)$ of Eq. (2.10), a positive multiple of $H(\varphi T) - H(-\varphi T)$
for excitatory coupling, has negative slope at $\varphi = 0$. The phase-difference equation of
clauses 2–4 is Eqs. (3.14)–(3.15), p. 317. The source does not prove clauses 2–4; they are part
of this formalization.

Source: X.-J. Wang and G. Buzsáki, Gamma oscillation by synaptic inhibition in a hippocampal
interneuronal network model, J. Neurosci. 16 (1996), 6402–6413, Results, sections *Spike
afterhyperpolarization, inhibition, and synchronization* and *Heterogeneity and asynchrony*,
Figures 3 and 5: synchronization of a network of interneurons by mutual inhibition, and its loss
under heterogeneous drive, in simulations of a conductance-based model. The source does not prove
any of the clauses. -/
theorem_wanted wang_buzsaki_ing_inhibitory_synchronization
    (I₀ α : ℝ) (hI₀ : 1 < I₀) (hα : 0 < α) :
    let T := Real.log (I₀ / (I₀ - 1))
    let Z : ℝ → ℝ := fun t => Real.exp (T * Int.fract (t / T)) / I₀
    let s : ℝ → ℝ := fun t => α ^ 2 * Real.exp (-α * (T * Int.fract (t / T))) *
      (T * Int.fract (t / T) / (1 - Real.exp (-α * T)) +
        T * Real.exp (-α * T) / (1 - Real.exp (-α * T)) ^ 2)
    let H : ℝ → ℝ := fun ψ => (1 / T) * ∫ t in (0 : ℝ)..T, Z t * s (t + ψ)
    (∃ d : ℝ, d < 0 ∧ HasDerivAt H d 0) ∧
    (∀ ε : ℝ, ε < 0 → ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → HasDerivAt ψ (ε * (H (-ψ t) - H (ψ t))) t) →
      |ψ 0| < δ → Tendsto ψ atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ ψ : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → HasDerivAt ψ (ε * (H (-ψ t) - H (ψ t))) t) →
      0 < |ψ 0| → |ψ 0| < ρ → ∃ t : ℝ, 0 ≤ t ∧ ρ ≤ |ψ t|) ∧
    ∀ ε Δω : ℝ,
      let M := ⨆ ψ : ℝ, |ε * (H ψ - H (-ψ))|
      ((∃ ψ : ℝ, Δω + ε * (H (-ψ) - H ψ) = 0) ↔ |Δω| ≤ M) ∧
      (M < |Δω| → ∀ ψ : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t → HasDerivAt ψ (Δω + ε * (H (-ψ t) - H (ψ t))) t) →
        Tendsto (fun t => |ψ t|) atTop atTop)

/-! ## Carpenter–Hastings travelling nerve impulses -/

/-- **Travelling wave of the FitzHugh–Nagumo equations.**
Let $a$, $\gamma$, $\varepsilon$ and $c$ be real numbers and let $f(u) = u(1 - u)(u - a)$. A
travelling wave of speed $c$ of the FitzHugh–Nagumo equations $u_t = u_{xx} + f(u) - w$,
$w_t = \varepsilon(u - \gamma w)$ is a pair $u(x, t) = U(x + ct)$, $w(x, t) = W(x + ct)$ given by
functions $U, U', W : \mathbb{R} \to \mathbb{R}$ such that, at every $\xi \in \mathbb{R}$, $U$ is
differentiable with derivative $U'(\xi)$, $U'$ is differentiable with derivative
$cU'(\xi) - f(U(\xi)) + W(\xi)$, and $W$ is differentiable with derivative
$\varepsilon\bigl(U(\xi) - \gamma W(\xi)\bigr)/c$, a quotient taken to be $0$ when $c = 0$.

Source: G. Arioli and H. Koch, Existence and stability of traveling pulse solutions of the
FitzHugh–Nagumo equation, Nonlinear Anal. 113 (2015), 51–70, Section 1, Eqs. (1.1), (1.2) and
(1.4): the same equations and cubic, with the travelling-wave profile equations written in the
coordinate $x - ct$, which turns $c$ into $-c$. -/
def IsFhnTravelingWave (a γ ε c : ℝ) (U U' W : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ, HasDerivAt U (U' ξ) ξ ∧
    HasDerivAt U' (c * U' ξ - U ξ * (1 - U ξ) * (U ξ - a) + W ξ) ξ ∧
    HasDerivAt W (ε * (U ξ - γ * W ξ) / c) ξ

/-- **Travelling pulses and wave trains of the FitzHugh–Nagumo equations for small recovery rate,
as a statement to prove.**
Let $0 < a < 1/2$ and $\gamma > 0$ with $\gamma(1 - a)^2 < 4$, and let
$f(u) = u(1 - u)(u - a)$. For $\varepsilon > 0$ and $c > 0$, a travelling wave of speed $c$ of
the FitzHugh–Nagumo equations $u_t = u_{xx} + f(u) - w$, $w_t = \varepsilon(u - \gamma w)$ is a
pair $u(x, t) = U(x + ct)$, $w(x, t) = W(x + ct)$ with $U$, $U'$, $W$ differentiable on
$\mathbb{R}$ and $U'' = cU' - f(U) + W$, $W' = \varepsilon(U - \gamma W)/c$. Then there is
$\varepsilon_0 > 0$ such that for every $\varepsilon \in (0, \varepsilon_0)$:

1. there are $c > 0$ and a travelling wave of speed $c$ with $U$, $U'$, $W$ tending to $0$ at
   $\pm\infty$ and $U$ not identically zero;
2. there are $c > 0$, $L > 0$ and a travelling wave of speed $c$ with $U$, $U'$, $W$ all
   $L$-periodic and $U$ not constant.

Source: S. P. Hastings, On the existence of homoclinic and periodic orbits for the
FitzHugh–Nagumo equations, Quart. J. Math. Oxford (2) 27 (1976), 123–134 (not read; unverified).
Credited for clause 1 because Arioli and Koch, Section 1, cite it for the existence of the fast
pulse for small $\varepsilon$; its title also names periodic orbits (clause 2). Its theorems,
their hypotheses on $a$ and $\gamma$ and their locators were not checked.

Source: G. A. Carpenter, A geometric approach to singular perturbation problems with applications
to nerve impulse equations, J. Differential Equations 23 (1977), 335–367 (not read; unverified).
Credited for clause 1 because Arioli and Koch, Section 1, cite it for the existence of the fast
pulse for small $\varepsilon$; its theorems and their locators were not checked.

Source: G. Arioli and H. Koch, Existence and stability of traveling pulse solutions of the
FitzHugh–Nagumo equation, Nonlinear Anal. 113 (2015), 51–70, Section 1, Eqs. (1.1), (1.2) and
(1.4): the equations, with the profile equations in the coordinate $x - ct$, and the statement
that for sufficiently small $\varepsilon > 0$ the existence of the fast pulse was proved by
perturbative methods, citing Hastings (1976) and Carpenter (1977) among others. The source does
not prove clauses 1 and 2, and the hypothesis $\gamma(1 - a)^2 < 4$ is part of this
formalization. -/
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

/-- **Orbit of the fast subsystem.**
Let $f : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}^2$ and $y \in \mathbb{R}$. A function
$\varphi : \mathbb{R} \to \mathbb{R}^2$ is an orbit of the fast subsystem $x' = f(x, y)$, with
$y$ held fixed, when $\varphi$ is differentiable at every $s \in \mathbb{R}$ with
$\varphi'(s) = f(\varphi(s), y)$.

Source: P. Carter, Spike-adding canard explosion in a class of square-wave bursters,
J. Nonlinear Sci. 30 (2020), 2613–2669, Section 2.1, Eq. (2.3), p. 2620: the layer problem of a
slow–fast system with two fast variables and one slow variable, in which the slow variable is
constant. -/
def IsFastOrbit (f : ℝ × ℝ → ℝ → ℝ × ℝ) (y : ℝ) (φ : ℝ → ℝ × ℝ) : Prop :=
  ∀ s : ℝ, HasDerivAt φ (f (φ s) y) s

/-- **Periodic orbit of the fast subsystem.**
Let $f : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}^2$ and $y, T \in \mathbb{R}$. A function
$\gamma : \mathbb{R} \to \mathbb{R}^2$ is a periodic orbit of period $T$ of the fast subsystem
$x' = f(x, y)$ when $T > 0$, $\gamma(s + T) = \gamma(s)$ for all $s$, $\gamma$ is differentiable
at every $s$ with $\gamma'(s) = f(\gamma(s), y)$, and $\gamma$ is not constant; $T$ need not be
the least period.

Source: P. Carter, Spike-adding canard explosion in a class of square-wave bursters,
J. Nonlinear Sci. 30 (2020), 2613–2669, Section 2.1, Hypothesis 4 and the paragraph after it,
p. 2622: the family of periodic orbits of the layer problem (2.3) with periods $T_p(y)$. -/
def IsFastPeriodicOrbit (f : ℝ × ℝ → ℝ → ℝ × ℝ) (y : ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ IsFastOrbit f y γ ∧ ∃ s₁ s₂ : ℝ, γ s₁ ≠ γ s₂

/-- **Homoclinic orbit of the fast subsystem.**
Let $f : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}^2$, $y \in \mathbb{R}$ and
$p \in \mathbb{R}^2$. A function $\eta : \mathbb{R} \to \mathbb{R}^2$ is an orbit of the fast
subsystem $x' = f(x, y)$ homoclinic to $p$ when $\eta$ is differentiable at every $s$ with
$\eta'(s) = f(\eta(s), y)$, $\eta(s) \to p$ as $s \to \infty$ and as $s \to -\infty$, and
$\eta(s) \ne p$ for some $s$.

Source: P. Carter, Spike-adding canard explosion in a class of square-wave bursters,
J. Nonlinear Sci. 30 (2020), 2613–2669, Section 2.1, Hypothesis 3, p. 2621: an orbit of the
layer problem (2.3) bi-asymptotic to the saddle equilibrium of the middle branch. -/
def IsFastHomoclinic (f : ℝ × ℝ → ℝ → ℝ × ℝ) (y : ℝ) (p : ℝ × ℝ) (η : ℝ → ℝ × ℝ) : Prop :=
  IsFastOrbit f y η ∧ Tendsto η atTop (𝓝 p) ∧ Tendsto η atBot (𝓝 p) ∧ ∃ s : ℝ, η s ≠ p

/-- **Solution of the adjoint variational equation along a fast orbit.**
Let $f : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}^2$, $y \in \mathbb{R}$ and
$\eta : \mathbb{R} \to \mathbb{R}^2$. For $x \in \mathbb{R}^2$ let $D_x f(x, y)$ be the derivative
at $x$ of $z \mapsto f(z, y)$, a linear map of $\mathbb{R}^2$, taken to be $0$ where that map is
not differentiable. A map $\psi$ from $\mathbb{R}$ to the normed space of continuous linear
functionals on $\mathbb{R}^2$ solves the adjoint variational equation along $\eta$ when it is
differentiable at every $t$ with $\psi'(t) = -\psi(t) \circ D_x f(\eta(t), y)$.

Source: P. Carter, Spike-adding canard explosion in a class of square-wave bursters,
J. Nonlinear Sci. 30 (2020), 2613–2669, Section 2.1, Eqs. (2.7)–(2.8), p. 2622: the
linearization of the layer problem along the homoclinic orbit and its adjoint equation, written
there for column vectors with the transposed Jacobian. -/
def IsFastAdjointSolution (f : ℝ × ℝ → ℝ → ℝ × ℝ) (y : ℝ) (η : ℝ → ℝ × ℝ)
    (ψ : ℝ → ℝ × ℝ →L[ℝ] ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt ψ (-((ψ t).comp (fderiv ℝ (fun z => f z y) (η t)))) t

/-- **Horseshoe of a slow–fast flow on a cross-section.**
Let $f : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}^2$,
$g : \mathbb{R}^2 \times \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and
$\varepsilon, \mu, y_0 \in \mathbb{R}$, and consider the flow $x' = f(x, y)$,
$y' = \varepsilon g(x, y, \mu)$ on $\mathbb{R}^2 \times \mathbb{R}$. A set
$\Lambda \subseteq \mathbb{R}^2 \times \mathbb{R}$ is a horseshoe at level $y_0$ when:

1. $\Lambda$ is compact and every $(x, y) \in \Lambda$ has $y = y_0$ and $g(x, y_0, \mu) > 0$;
2. there are an open set $U \supseteq \Lambda$, a map $R : \Lambda \to \Lambda$ and a
   homeomorphism $h$ from $\Lambda$ onto the space $\{0, 1\}^{\mathbb{Z}}$ of two-sided sequences
   of two symbols, with the product topology, such that $h(R(z))_n = h(z)_{n+1}$ for all
   $z \in \Lambda$ and $n \in \mathbb{Z}$;
3. there is a continuous $r : \Lambda \to \mathbb{R}$ such that for every $z \in \Lambda$,
   $r(z) > 0$ and some $w : \mathbb{R} \to \mathbb{R}^2 \times \mathbb{R}$ that is
   differentiable at every time and solves the flow has $w(0) = z$ and $w(r(z)) = R(z)$, and
   $g(x, y_0, \mu) \le 0$ whenever $w(t) = (x, y_0) \in U$ with $0 < t < r(z)$.

Source: D. Terman, Chaotic spikes arising from a model of bursting in excitable membranes, SIAM J.
Appl. Math. 51 (1991), 1418–1450 (not read; unverified). Its abstract, read on the publisher's
page, names the Smale horseshoe that this definition renders; the precise form above (a compact
set in the section $y = y_0$, a first return through points of the section where $g > 0$, and a
conjugacy to the shift on two symbols) is defined here. -/
def IsBurstingHorseshoe (f : ℝ × ℝ → ℝ → ℝ × ℝ) (g : ℝ × ℝ → ℝ → ℝ → ℝ) (ε μ y₀ : ℝ)
    (Λ : Set ((ℝ × ℝ) × ℝ)) : Prop :=
  IsCompact Λ ∧ (∀ z ∈ Λ, z.2 = y₀ ∧ 0 < g z.1 y₀ μ) ∧
    ∃ U : Set ((ℝ × ℝ) × ℝ), IsOpen U ∧ Λ ⊆ U ∧
      ∃ R : Λ → Λ, ∃ h : Λ ≃ₜ (ℤ → Bool), (∀ z : Λ, h (R z) = fun n => h z (n + 1)) ∧
        ∃ ret : Λ → ℝ, Continuous ret ∧ ∀ z : Λ, 0 < ret z ∧
          ∃ w : ℝ → (ℝ × ℝ) × ℝ, w 0 = z ∧ w (ret z) = R z ∧
            (∀ t : ℝ, HasDerivAt w (f (w t).1 (w t).2, ε * g (w t).1 (w t).2 μ) t) ∧
            ∀ t ∈ Ioo 0 (ret z), w t ∈ U → (w t).2 = y₀ → g (w t).1 y₀ μ ≤ 0

/-- **Horseshoes in square-wave bursters near the crossing of the homoclinic saddle by the slow
nullcline, as a statement to prove.**
Let $f : \mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}^2$ and
$g : \mathbb{R}^2 \times \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ be infinitely
differentiable, and consider for real $\varepsilon$ and $\mu$ the flow $x' = f(x, y)$,
$y' = \varepsilon g(x, y, \mu)$ on $\mathbb{R}^2 \times \mathbb{R}$. A fast orbit at level $y$ is
a function $\varphi : \mathbb{R} \to \mathbb{R}^2$ differentiable at every $s$ with
$\varphi'(s) = f(\varphi(s), y)$. Write $D_x f(x, y)$ for the derivative at $x$ of
$z \mapsto f(z, y)$, $\partial_y f(x, y)$ for the derivative at $y$ of $y' \mapsto f(x, y')$, and
$d(p, A)$ for the infimum of the distances from a point $p$ to the points of a set $A$. Let
$y_L < y_h < y_R < y_p$ and $\mu^*$ be real numbers, and assume:

- the zeros of $f(\cdot, y)$ are exactly $p_b(y)$ for $y \le y_R$, $p_m(y)$ for
  $y \in [y_L, y_R]$ and $p_u(y)$ for $y \ge y_L$, where $p_b, p_m, p_u : \mathbb{R} \to
  \mathbb{R}^2$ are continuous on these intervals; the three points are pairwise distinct for
  $y \in (y_L, y_R)$, $p_b(y_R) = p_m(y_R)$ and $p_u(y_L) = p_m(y_L)$;
- for $y < y_R$ the linear map $D_x f(p_b(y), y)$ has positive determinant and negative trace,
  and for $y \in (y_L, y_R)$ the linear map $D_x f(p_m(y), y)$ has negative determinant;
- $\eta$ is a fast orbit at level $y_h$ that tends to $p_m(y_h)$ as $s \to \pm\infty$ and is not
  identically $p_m(y_h)$, and $D_x f(p_m(y_h), y_h)$ has negative trace;
- $\psi$ maps $\mathbb{R}$ to the continuous linear functionals on $\mathbb{R}^2$, is bounded in
  norm and not identically zero, is differentiable at every $t$ with
  $\psi'(t) = -\psi(t) \circ D_x f(\eta(t), y_h)$, and
  $t \mapsto \psi(t)\bigl(\partial_y f(\eta(t), y_h)\bigr)$ is integrable on $\mathbb{R}$ with
  nonzero integral;
- for $y \in (y_h, y_p)$, $\Gamma(y, \cdot)$ is a nonconstant fast orbit at level $y$ with
  $\Gamma(y, s + T(y)) = \Gamma(y, s)$ for all $s$, where $T(y) > 0$; the map
  $(y, s) \mapsto \Gamma(y, s)$ is continuous on $(y_h, y_p) \times \mathbb{R}$;
  $\int_0^{T(y)} \operatorname{tr} D_x f(\Gamma(y, s), y)\, ds < 0$; and $T(y) \to \infty$ as
  $y \to y_h$ from above;
- for $y \in (y_L, y_R)$, $\varphi_-(y, \cdot)$ and $\varphi_+(y, \cdot)$ are fast orbits at level
  $y$ that tend to $p_m(y)$ as $s \to -\infty$, never take the value $p_m(y)$ and have disjoint
  ranges, and $\varphi_-(y, s) \to p_b(y)$ as $s \to \infty$; moreover
  $\varphi_+(y, s) \to p_b(y)$ as $s \to \infty$ for $y \in (y_L, y_h)$,
  $\varphi_+(y_h, \cdot) = \eta$, and $d(\varphi_+(y, s), \Gamma(y, \mathbb{R})) \to 0$ as
  $s \to \infty$ for $y \in (y_h, y_R)$;
- $\varphi_R$ is a fast orbit at level $y_R$ that tends to $p_b(y_R)$ as $s \to -\infty$, never
  takes the value $p_b(y_R)$, and has $d(\varphi_R(s), \Gamma(y_R, \mathbb{R})) \to 0$ as
  $s \to \infty$;
- $g(p_b(y), y, \mu^*) > 0$ for $y \in [y_L, y_R]$,
  $\frac{1}{T(y)} \int_0^{T(y)} g(\Gamma(y, s), y, \mu^*)\, ds < 0$ for $y \in (y_h, y_R]$,
  $g(p_m(y_h), y_h, \mu^*) = 0$, and $\mu \mapsto g(p_m(y_h), y_h, \mu)$ has a nonzero derivative
  at $\mu^*$.

Then for every $\delta > 0$ there is $\varepsilon_0 > 0$ such that for every
$\varepsilon \in (0, \varepsilon_0)$ there are $\mu$ with $|\mu - \mu^*| < \delta$, a level
$y_0 \in (y_h, y_R)$ and a set $\Lambda \subseteq \mathbb{R}^2 \times \mathbb{R}$ such that:
$\Lambda$ is compact and every $(x, y) \in \Lambda$ has $y = y_0$ and $g(x, y_0, \mu) > 0$; there
are an open set $U \supseteq \Lambda$, a map $R : \Lambda \to \Lambda$ and a homeomorphism $h$
from $\Lambda$ onto the space $\{0, 1\}^{\mathbb{Z}}$ of two-sided sequences of two symbols, with
the product topology, such that $h(R(z))_n = h(z)_{n+1}$ for all $z \in \Lambda$ and
$n \in \mathbb{Z}$; and there is a continuous $r : \Lambda \to \mathbb{R}$ such that for every
$z \in \Lambda$, $r(z) > 0$ and some $w : \mathbb{R} \to \mathbb{R}^2 \times \mathbb{R}$ that is
differentiable at every time and solves the flow has $w(0) = z$ and $w(r(z)) = R(z)$, and
$g(x, y_0, \mu) \le 0$ whenever $w(t) = (x, y_0) \in U$ with $0 < t < r(z)$.

Source: J. Rinzel, A formal classification of bursting mechanisms in excitable systems, in
Proceedings of the International Congress of Mathematicians (Berkeley, 1986), 1987, 1578–1593,
Section 2 and Figure 1B, pp. 1579–1581: a qualitative description of the geometry assumed here,
namely a Z-shaped curve of fast equilibria, a branch of fast periodic orbits ending at a
homoclinic orbit of the middle saddle, and the slow drift averaged over a fast period, Eq. (2.1);
the author calls the classification not rigorous (p. 1591). The source does not prove the
statement.

Source: P. Carter, Spike-adding canard explosion in a class of square-wave bursters,
J. Nonlinear Sci. 30 (2020), 2613–2669, Section 2.1, Hypotheses 1–5, pp. 2620–2623. The
hypotheses on the fast equilibria and their stability, on the homoclinic orbit with its adjoint
solution and Melnikov integral, and on the two branches of the unstable manifold of the middle
saddle are this formalization's rendering of Hypotheses 1–5 there (without the requirement of
Hypothesis 3 that the homoclinic orbit surround the upper equilibrium). The hypotheses on the
periodic orbits are consequences that the source draws from Hypothesis 4 (p. 2622) and are
assumed here. The jump orbit at the fold and the hypotheses on the slow flow at $\mu^*$ differ
from Hypotheses 6–7 there (pp. 2623–2624) and are part of this formalization. The source does not
prove the statement; its Theorem 2.2 (p. 2624) is about spike adding.

Source: D. Terman, Chaotic spikes arising from a model of bursting in excitable membranes, SIAM J.
Appl. Math. 51 (1991), 1418–1450 (not read; unverified). Its abstract, read on the publisher's
page, states that as the number of spikes per burst changes with the parameters, a class of
models of electrical activity in pancreatic beta cells may have chaotic dynamics through a Smale
horseshoe. The theorem stating this, its hypotheses and its locator were not checked, so the
hypotheses above are not claimed to be those of the source.

Source: D. Terman, The transition from bursting to continuous spiking in excitable membrane
models, J. Nonlinear Sci. 2 (1992), 135–182 (not read; unverified). Its summary, read on the
publisher's page, states that during this transition the maximal invariant set of a
two-dimensional map is topologically equivalent to a shift on more and more symbols; no theorem
or locator was checked. -/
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
    (hpb : ∀ y : ℝ, y < yR →
      0 < LinearMap.det ((fderiv ℝ (fun z => f z y) (pb y)).toLinearMap) ∧
      LinearMap.trace ℝ (ℝ × ℝ) ((fderiv ℝ (fun z => f z y) (pb y)).toLinearMap) < 0)
    (hpm : ∀ y ∈ Ioo yL yR,
      LinearMap.det ((fderiv ℝ (fun z => f z y) (pm y)).toLinearMap) < 0)
    (η : ℝ → ℝ × ℝ) (hη : IsFastHomoclinic f yh (pm yh) η)
    (hsaddle :
      LinearMap.trace ℝ (ℝ × ℝ) ((fderiv ℝ (fun z => f z yh) (pm yh)).toLinearMap) < 0)
    (ψ : ℝ → ℝ × ℝ →L[ℝ] ℝ) (hψ : IsFastAdjointSolution f yh η ψ)
    (hψb : ∃ C : ℝ, ∀ t : ℝ, ‖ψ t‖ ≤ C) (hψ0 : ∃ t : ℝ, ψ t ≠ 0)
    (hmelint : MeasureTheory.Integrable fun t : ℝ => ψ t (deriv (fun y' => f (η t) y') yh))
    (hmel : (∫ t : ℝ, ψ t (deriv (fun y' => f (η t) y') yh)) ≠ 0)
    (Γ : ℝ → ℝ → ℝ × ℝ) (T : ℝ → ℝ)
    (hΓ : ∀ y ∈ Ioo yh yp, IsFastPeriodicOrbit f y (Γ y) (T y))
    (hΓc : ContinuousOn (fun q : ℝ × ℝ => Γ q.1 q.2) (Ioo yh yp ×ˢ univ))
    (hΓs : ∀ y ∈ Ioo yh yp,
      ∫ s in (0 : ℝ)..T y,
        LinearMap.trace ℝ (ℝ × ℝ) ((fderiv ℝ (fun z => f z y) (Γ y s)).toLinearMap) < 0)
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
    (hactive : ∀ y ∈ Ioc yh yR, (1 / T y) * (∫ s in (0 : ℝ)..T y, g (Γ y s) y μstar) < 0)
    (hnull : g (pm yh) yh μstar = 0)
    (htrans : ∃ D : ℝ, D ≠ 0 ∧ HasDerivAt (fun μ => g (pm yh) yh μ) D μstar) :
    ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
      ∃ μ ∈ Ioo (μstar - δ) (μstar + δ), ∃ y₀ ∈ Ioo yh yR,
        ∃ Λ : Set ((ℝ × ℝ) × ℝ), IsBurstingHorseshoe f g ε μ y₀ Λ

/-! ## Keener–Hoppensteadt–Rinzel and Coombes–Bressloff LIF mode locking -/

/-- **Firing map and mode locking of the leaky integrate-and-fire neuron with sinusoidal input
in the invertible regime, as a statement to prove.**
Let $\tau > 0$ and $w > 0$. For real $I_0$, $A$, $s$ and $t$ let

$$V_{I_0, A}(s, t) = \int_s^t e^{-(t - u)/\tau}\bigl(I_0 + A \sin(wu)\bigr)\, du,$$

the membrane potential at time $t$ of the neuron $v' = -v/\tau + I_0 + A\sin(wt)$ after a reset
to $0$ at time $s$. Let $t_{I_0, A}(s)$ be the infimum of the set of $t > s$ with
$V_{I_0, A}(s, t) = 1$, taken to be $0$ if the set is empty; let
$F_{I_0, A}(\varphi) = \frac{w}{2\pi}\, t_{I_0, A}\bigl(\frac{2\pi}{w}\varphi\bigr)$ be the
firing-phase map, with $n$-th iterate $F_{I_0, A}^n$; and let the rotation number
$\rho(I_0, A)$ be the limit of $F_{I_0, A}^n(0)/n$ as $n \to \infty$, an unspecified real number
when this limit does not exist. Then clauses 1–5 hold for all $I_0$ and $A$ with
$I_0 > |A| + 1/\tau$, and clause 6 holds:

1. for every $s$, $t = t_{I_0, A}(s)$ satisfies $t > s$, $V_{I_0, A}(s, t) = 1$ and
   $V_{I_0, A}(s, u) < 1$ for all $u \in (s, t)$;
2. $F_{I_0, A}$ is continuous and strictly increasing and satisfies
   $F_{I_0, A}(\varphi + 1) = F_{I_0, A}(\varphi) + 1$ for all $\varphi$;
3. $F_{I_0, A}^n(\varphi)/n \to \rho(I_0, A)$ as $n \to \infty$, for every real $\varphi$;
4. for every integer $p$ and integer $q \ge 1$, $\rho(I_0, A) = p/q$ if and only if
   $F_{I_0, A}^q(\varphi) = \varphi + p$ for some real $\varphi$;
5. for every integer $p \ge 1$, $\rho(I_0, A) = p$ if and only if

    $$\Bigl|I_0\tau - \frac{1}{1 - e^{-2\pi p/(\tau w)}}\Bigr| \le
    \frac{|A|}{\sqrt{\tau^{-2} + w^2}};$$

6. $\rho$ is continuous on the set of $(I_0, A)$ with $I_0 > |A| + 1/\tau$, and
   $\rho(I_1, A) \le \rho(I_0, A)$ whenever $I_0 > |A| + 1/\tau$ and $I_1 \ge I_0$.

Source: R. Brette, Dynamics of one-dimensional spiking neuron models, J. Math. Biol. 48 (2004),
38–56, for a class of models that contains this one: the spike map of Section 2.2, p. 40, and
Section 3.1, Proposition 5, p. 47, give clause 1; Section 2.2, Theorems 2 and 3, p. 41, with
Section 3.2, p. 48, give clause 2, since $I_0 + A\sin(wt) > 1/\tau$ for all $t$ here; Section 3.2,
items 1 and 2, p. 48, recall the facts about circle maps used in clauses 3, 4 and 6 (existence
and independence of the rotation number, its continuity in the map, and convergence to periodic
orbits at rational values). The source does not prove clauses 4–6 as stated for this model.

Source: J. P. Keener, F. C. Hoppensteadt and J. Rinzel, Integrate-and-fire models of nerve
membrane response to oscillatory input, SIAM J. Appl. Math. 41 (1981), 503–517 (not read;
unverified). Brette (2004), Section 2.2, pp. 40–41, states that this paper studied the spike map
of the periodically driven model and first stated Theorem 3 there for sinusoidal input.

Source: P. C. Bressloff, Lectures in mathematical neuroscience, IAS/Park City Mathematics Series
lecture notes, Lecture 1, Section 1.3, Eqs. (1.37)–(1.40): the firing-time map of this model, the
invertibility condition $I_0 - 1/\tau > |A|$ for sinusoidal input and the rotation number, as
results of Keener, Hoppensteadt and Rinzel (1981).

Source: S. Coombes and P. C. Bressloff, Mode locking and Arnold tongues in integrate-and-fire
neural oscillators, Phys. Rev. E 60 (1999), 2086–2096 (not read; unverified). Its abstract, read
on PubMed, describes Arnold tongues of mode-locked solutions found by a linear stability analysis
of the firing map and checked numerically for sinusoidal forcing. No locator in it was verified
for the formula of clause 5, which is therefore part of this formalization. -/
theorem_wanted coombes_bressloff_lif_mode_locking
    (τ w : ℝ) (hτ : 0 < τ) (hω : 0 < w) :
    let V : ℝ → ℝ → ℝ → ℝ → ℝ := fun I₀ A s t =>
      ∫ u in s..t, Real.exp (-(t - u) / τ) * (I₀ + A * Real.sin (w * u))
    let fire : ℝ → ℝ → ℝ → ℝ := fun I₀ A s => sInf {t : ℝ | s < t ∧ V I₀ A s t = 1}
    let Φ : ℝ → ℝ → ℝ → ℝ := fun I₀ A φ =>
      w / (2 * Real.pi) * fire I₀ A (2 * Real.pi / w * φ)
    let ρ : ℝ → ℝ → ℝ := fun I₀ A => limUnder atTop fun n : ℕ => (Φ I₀ A)^[n] 0 / n
    (∀ I₀ A : ℝ, |A| + 1 / τ < I₀ →
      (∀ s : ℝ, s < fire I₀ A s ∧ V I₀ A s (fire I₀ A s) = 1 ∧
        ∀ u ∈ Ioo s (fire I₀ A s), V I₀ A s u < 1) ∧
      (∃ F : CircleDeg1Lift, ⇑F = Φ I₀ A ∧ Continuous F ∧ StrictMono F) ∧
      (∀ φ : ℝ, Tendsto (fun n : ℕ => (Φ I₀ A)^[n] φ / n) atTop (𝓝 (ρ I₀ A))) ∧
      (∀ p : ℤ, ∀ q : ℕ, 0 < q → (ρ I₀ A = p / q ↔ ∃ φ : ℝ, (Φ I₀ A)^[q] φ = φ + p)) ∧
      ∀ p : ℕ, 0 < p → (ρ I₀ A = p ↔
        |I₀ * τ - 1 / (1 - Real.exp (-(2 * Real.pi * p) / (τ * w)))| ≤
          |A| / Real.sqrt ((1 / τ) ^ 2 + w ^ 2))) ∧
    ContinuousOn (fun x : ℝ × ℝ => ρ x.1 x.2) {x | |x.2| + 1 / τ < x.1} ∧
    ∀ A I₀ I₁ : ℝ, |A| + 1 / τ < I₀ → I₀ ≤ I₁ → ρ I₁ A ≤ ρ I₀ A

/-- **Discontinuous firing map of the leaky integrate-and-fire neuron with sinusoidal input, as a
statement to prove.**
Let $\tau > 0$, $w > 0$ and real $I_0$, $A$ with

$$\frac{1}{\tau}\Bigl(1 + \frac{|A|}{\sqrt{\tau^{-2} + w^2}}\Bigr) < I_0 < \frac{1}{\tau} + |A|.$$

For real $s$ and $t$ let
$V(s, t) = \int_s^t e^{-(t - u)/\tau}\bigl(I_0 + A\sin(wu)\bigr)\, du$, the membrane potential
at time $t$ of the neuron $v' = -v/\tau + I_0 + A\sin(wt)$ after a reset to $0$ at time $s$, and
let $t_f(s)$ be the infimum of the set of $t > s$ with $V(s, t) = 1$, taken to be $0$ if the set
is empty. Then:

1. for every $s$, $t = t_f(s)$ satisfies $t > s$, $V(s, t) = 1$ and $V(s, u) < 1$ for all
   $u \in (s, t)$;
2. $t_f(s + 2\pi/w) = t_f(s) + 2\pi/w$ for every $s$;
3. $I_0 + A\sin\bigl(w\, t_f(s)\bigr) \ge 1/\tau$ for every $s$;
4. the map $t_f$ is not continuous.

Source: R. Brette, Dynamics of one-dimensional spiking neuron models, J. Math. Biol. 48 (2004),
38–56, for a class of models that contains this one: Section 3.1, Proposition 5, p. 47, with the
spike map of Section 2.2, p. 40 (clause 1); Section 3.2, p. 48 (clause 2); Section 2.2,
Theorem 2, p. 41 (clause 3); Section 3.2, item 3, p. 49, which states that the spike map is
discontinuous when the vector field at threshold is negative at some time, and Figure 2, p. 50,
an example with sinusoidal input (clause 4).

Source: J. P. Keener, F. C. Hoppensteadt and J. Rinzel, Integrate-and-fire models of nerve
membrane response to oscillatory input, SIAM J. Appl. Math. 41 (1981), 503–517 (not read;
unverified). Bressloff, Lectures in mathematical neuroscience (IAS/Park City Mathematics Series
lecture notes), Lecture 1, Section 1.3, Eqs. (1.37)–(1.40), recalls from it that when the
invertibility condition fails the firing-time map is defined by the smallest branch of the
inverse and is a discontinuous, piecewise monotonic circle map. -/
theorem_wanted coombes_bressloff_lif_discontinuous_firing_map
    (τ w I₀ A : ℝ) (hτ : 0 < τ) (hω : 0 < w)
    (hfire : 1 / τ * (1 + |A| / Real.sqrt ((1 / τ) ^ 2 + w ^ 2)) < I₀)
    (hsub : I₀ < 1 / τ + |A|) :
    let V : ℝ → ℝ → ℝ := fun s t =>
      ∫ u in s..t, Real.exp (-(t - u) / τ) * (I₀ + A * Real.sin (w * u))
    let fire : ℝ → ℝ := fun s => sInf {t : ℝ | s < t ∧ V s t = 1}
    (∀ s : ℝ, s < fire s ∧ V s (fire s) = 1 ∧ ∀ u ∈ Ioo s (fire s), V s u < 1) ∧
    (∀ s : ℝ, fire (s + 2 * Real.pi / w) = fire s + 2 * Real.pi / w) ∧
    (∀ s : ℝ, 1 / τ ≤ I₀ + A * Real.sin (w * fire s)) ∧
    ¬ Continuous fire

end WantedExt.Biology.SpikingBurstingGammaSynchronyWanted
