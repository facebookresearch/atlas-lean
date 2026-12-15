/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Planetary circulation energetics and regimes

Formal target statements for five results on global constraints of planetary
atmospheric circulations:

1. **Hide's non-superrotation theorem** (Hide 1969): maximum principle for absolute
   angular momentum in steady axisymmetric viscous flow.
2. **Lorenz available potential energy** (Lorenz 1955): isentropic-coordinate form of
   the total potential energy and the variational characterization of the reference
   state.
3. **Emanuel maximum potential intensity** (Emanuel 1986; Bister and Emanuel 1998).
4. **Charney–DeVore multiple blocking equilibria** (Charney and DeVore 1979).
5. **Plumb two-wave instability of the resting stratosphere** (Holton and Lindzen 1972;
   Plumb 1977).
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.PlanetaryCirculationEnergeticsWanted

noncomputable section

/-! ## Hide's non-superrotation theorem -/

/-- **Absolute angular momentum.** The absolute angular momentum per unit mass
$M(s, z) = s (\Omega s + u(s, z))$ on the meridional half-plane, where $s$ is the distance
from the rotation axis and $z$ is the height. -/
def hideM (Ω : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * (Ω * p.1 + u p)

/-- **Radial partial derivative.** $\partial_s g(s, z)$. -/
def dS (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => g (s, p.2)) p.1

/-- **Vertical partial derivative.** $\partial_z g(s, z)$. -/
def dZ (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun z => g (p.1, z)) p.2

/-- **Second radial partial derivative.** $\partial_s^2 g(s, z)$. -/
def dSS (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s => deriv (fun s' => g (s', p.2)) s) p.1

/-- **Second vertical partial derivative.** $\partial_z^2 g(s, z)$. -/
def dZZ (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun z => deriv (fun z' => g (p.1, z')) z) p.2

/-- **Mixed partial derivative.** $\partial_z \partial_s g(s, z)$. -/
def dSZ (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun z => deriv (fun s => g (s, z)) p.1) p.2

/-- **Axisymmetric viscous angular-momentum operator.** The operator
$\partial_s^2 M - s^{-1} \partial_s M + \partial_z^2 M$, the Navier–Stokes torque divided by
$\nu$. -/
def hideViscousOp (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dSS g p - dS g p / p.1 + dZZ g p

/-- **Hide's non-superrotation theorem.**
Let $\nu > 0$, $\Omega > 0$, planetary radius $a > 0$, and let $D$ be a connected open subset
of the meridional half-plane $\{s > 0\}$. Let $u$ be the relative zonal velocity, with
$M = s (\Omega s + u) \in C^2(D) \cap C(\overline{D})$, let the meridional velocity $v_m$ be
locally bounded on $D$, and let the steady balance
$v_m \cdot \nabla M = \nu (\partial_s^2 M - s^{-1} \partial_s M + \partial_z^2 M) + \mathcal{S}$
hold in $D$, where $\mathcal{S}$ is the eddy torque per unit mass. Then:
1. If $\mathcal{S} \equiv 0$: $M$ has no strict local maximum in $D$; an interior local
   maximum forces $M$ to be locally constant; and on every bounded open nonempty
   subdomain the maximum of $M$ over the closure is attained on the boundary.
2. At a strict local maximum with negative-definite Hessian, $\mathcal{S} > 0$.
3. If $\mathcal{S} \equiv 0$, $D$ is bounded, and $M \le \Omega a^2$ on $\partial D$, then
   either $M < \Omega a^2$ throughout $D$ or $M$ is constant on $D$; in particular at every
   point with $s > a$ (such as an equatorial point above the surface)
   $u \le \Omega (a^2 - s^2) / s < 0$: no superrotation.

Sources: R. Hide, *Dynamics of the atmospheres of the major planets with an appendix on
the viscous boundary layer at the rigid bounding surface of an electrically-conducting
rotating fluid in the presence of a magnetic field*, Journal of the Atmospheric
Sciences 26 (1969); G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed.,
Cambridge University Press (2017). -/
public theorem_wanted hide_non_superrotation_theorem
    (ν Ω a : ℝ) (D : Set (ℝ × ℝ)) (u S : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ × ℝ)
    (hν : 0 < ν) (hΩ : 0 < Ω) (ha : 0 < a)
    (hDo : IsOpen D) (hDc : IsConnected D) (hDs : ∀ p ∈ D, 0 < p.1)
    (hv : ∀ p ∈ D, ∃ U ∈ nhds p, ∃ C : ℝ, ∀ q ∈ U ∩ D, ‖v q‖ ≤ C)
    (hM2 : ContDiffOn ℝ 2 (hideM Ω u) D)
    (hMc : ContinuousOn (hideM Ω u) (closure D))
    (hbal : ∀ p ∈ D,
      (v p).1 * dS (hideM Ω u) p + (v p).2 * dZ (hideM Ω u) p =
        ν * hideViscousOp (hideM Ω u) p + S p) :
    ((∀ p ∈ D, S p = 0) →
      (∀ p ∈ D, ¬ ∃ U ∈ nhds p, ∀ q ∈ U, q ≠ p → hideM Ω u q < hideM Ω u p) ∧
      (∀ p ∈ D, IsLocalMax (hideM Ω u) p →
        ∃ U ∈ nhds p, ∀ q ∈ U, hideM Ω u q = hideM Ω u p) ∧
      (∀ D' : Set (ℝ × ℝ), IsOpen D' → D' ⊆ D → Bornology.IsBounded D' → D'.Nonempty →
        ∃ q ∈ frontier D', ∀ x ∈ closure D', hideM Ω u x ≤ hideM Ω u q)) ∧
    (∀ p ∈ D, (∃ U ∈ nhds p, ∀ q ∈ U, q ≠ p → hideM Ω u q < hideM Ω u p) →
      dSS (hideM Ω u) p < 0 →
      0 < dSS (hideM Ω u) p * dZZ (hideM Ω u) p - dSZ (hideM Ω u) p ^ 2 →
      0 < S p) ∧
    ((∀ p ∈ D, S p = 0) → Bornology.IsBounded D →
      (∀ q ∈ frontier D, hideM Ω u q ≤ Ω * a ^ 2) →
      ((∀ p ∈ D, hideM Ω u p < Ω * a ^ 2) ∨ ∃ C : ℝ, ∀ p ∈ D, hideM Ω u p = C) ∧
      (∀ p ∈ D, a < p.1 →
        u p ≤ Ω * (a ^ 2 - p.1 ^ 2) / p.1 ∧ Ω * (a ^ 2 - p.1 ^ 2) / p.1 < 0))

/-! ## Lorenz available potential energy -/

/-- **Isentropic mean pressure.**
$\bar{p}(\theta) = |\mathcal{A}|^{-1} \int_{\mathcal{A}} p(x, \theta) \, dA$. -/
def lorenzMeanPressure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → ℝ → ℝ) (θ : ℝ) : ℝ :=
  (μ univ).toReal⁻¹ * ∫ x, p x θ ∂μ

/-- **Total potential energy in isentropic coordinates.** The internal plus gravitational
potential energy
$\Pi[p] = c_\Pi \int_{\mathcal{A}} \int_0^\infty p(x, \theta)^{1+\kappa} \, d\theta \, dA$, where
$c_\Pi = c_p / (g (1 + \kappa) p_0^\kappa)$. -/
def lorenzTotalPE {X : Type*} [MeasurableSpace X] (cp g κ p0 : ℝ) (μ : Measure X)
    (p : X → ℝ → ℝ) : ℝ :=
  cp / (g * (1 + κ) * p0 ^ κ) * ∫ x, (∫ θ in Ioi (0 : ℝ), p x θ ^ (1 + κ)) ∂μ

/-- **Lorenz available potential energy.**
For a dry hydrostatic ideal-gas atmosphere with $\kappa = R / c_p > 0$, $g > 0$, $p_0 > 0$,
write $c_\Pi = c_p / (g (1 + \kappa) p_0^\kappa)$.
1. (Column identity.) For a column with surface pressure $p_s > 0$ and potential
   temperature $\theta(p)$ strictly decreasing in pressure (increasing with height),
   $\theta \to \infty$ and $\theta p^{1+\kappa} \to 0$ as $p \to 0^+$, and isentropic
   pressure $p(\theta)$ given by the inverse of $\theta(p)$ above the surface and by
   Lorenz's convention $p(\theta) = p_s$ below the surface potential temperature,
   $(c_p / g) \int_0^{p_s} T \, dp = c_\Pi \int_0^\infty p(\theta)^{1+\kappa} \, d\theta$
   with $T = \theta (p / p_0)^\kappa$; integrating over the surface $\mathcal{A}$ gives
   $\Pi[p]$.
2. (Variational characterization.) For every admissible field $p(x, \theta) \ge 0$,
   nonincreasing in $\theta$, the horizontally uniform reference state
   $p_r(\theta) = \bar{p}(\theta)$ (which has the same isentropic mean pressure and is
   therefore reachable by adiabatic rearrangement) satisfies $\Pi[p_r] \le \Pi[p]$; the
   available potential energy is $\mathcal{E}_A = \Pi[p] - \Pi[p_r] \ge 0$, given by
   $\mathcal{E}_A = c_\Pi \iint (p^{1+\kappa} - \bar{p}^{1+\kappa}) \, dA \, d\theta$ over
   $\mathcal{A} \times (0, \infty)$, with equality iff $p$ is independent of $x$ on almost
   every isentrope.

The Lorenz energy cycle ($dK/dt = \mathcal{C} - \mathcal{D}$,
$d\mathcal{E}_A/dt = \mathcal{G} - \mathcal{C}$) for the hydrostatic primitive equations is
described in the roadmap page and is not part of this target statement.

Sources: E. N. Lorenz, *Available potential energy and the maintenance of the general
circulation*, Tellus 7 (1955); G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*,
2nd ed., Cambridge University Press (2017). -/
public theorem_wanted lorenz_available_potential_energy
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (cp g κ p0 : ℝ) (hcp : 0 < cp) (hg : 0 < g) (hκ : 0 < κ) (hp0 : 0 < p0) :
    (∀ (ps : ℝ) (θcol pcol : ℝ → ℝ), 0 < ps →
      StrictAntiOn θcol (Ioc 0 ps) → ContinuousOn θcol (Ioc 0 ps) → 0 < θcol ps →
      Tendsto θcol (nhdsWithin 0 (Ioi 0)) atTop →
      Tendsto (fun q => θcol q * q ^ (1 + κ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) →
      (∀ θ : ℝ, θ ≤ θcol ps → pcol θ = ps) →
      (∀ θ : ℝ, θcol ps ≤ θ → pcol θ ∈ Ioc 0 ps ∧ θcol (pcol θ) = θ) →
      IntegrableOn (fun θ => pcol θ ^ (1 + κ)) (Ioi 0) →
      cp / g * ∫ q in (0 : ℝ)..ps, θcol q * (q / p0) ^ κ =
        cp / (g * (1 + κ) * p0 ^ κ) * ∫ θ in Ioi (0 : ℝ), pcol θ ^ (1 + κ)) ∧
    (∀ p : X → ℝ → ℝ, μ univ ≠ 0 →
      (∀ x θ, 0 ≤ p x θ) → (∀ x, Antitone (p x)) →
      Measurable (fun q : X × ℝ => p q.1 q.2) →
      Integrable (fun q : X × ℝ => p q.1 q.2 ^ (1 + κ)) (μ.prod (volume.restrict (Ioi 0))) →
      (∀ θ, Integrable (fun x => p x θ) μ) →
      lorenzTotalPE cp g κ p0 μ (fun _ θ => lorenzMeanPressure μ p θ) ≤
        lorenzTotalPE cp g κ p0 μ p ∧
      lorenzTotalPE cp g κ p0 μ p -
          lorenzTotalPE cp g κ p0 μ (fun _ θ => lorenzMeanPressure μ p θ) =
        cp / (g * (1 + κ) * p0 ^ κ) *
          ∫ θ in Ioi (0 : ℝ),
            (∫ x, (p x θ ^ (1 + κ) - lorenzMeanPressure μ p θ ^ (1 + κ)) ∂μ) ∧
      (lorenzTotalPE cp g κ p0 μ p =
          lorenzTotalPE cp g κ p0 μ (fun _ θ => lorenzMeanPressure μ p θ) ↔
        ∀ᵐ θ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ x ∂μ,
          p x θ = lorenzMeanPressure μ p θ))

/-! ## Emanuel maximum potential intensity -/

/-- **Emanuel maximum potential intensity of tropical cyclones.**
At the radius of maximum wind $r_m > 0$, with gradient wind $v_m = V_{\max} > 0$ and
absolute angular momentum $M = r_m v_m$ (the scale assumption $f r_m \ll v$), let $s^*(M)$
be the saturation moist entropy of the $M$-surface, $s_b(M) = s^*(M)$ the well-mixed
boundary-layer entropy, $T_b = T_s$ the boundary-layer temperature, $0 < T_o < T_s$ the
outflow temperature, $C_k, C_D > 0$ the exchange coefficients, and $s_0^*$, $k_0^*$ the
sea-surface saturation entropy and enthalpy, with $T_s (s_0^* - s_b) = k_0^* - k_b$.
Assume the slantwise-neutral free-troposphere relation
$M / r_m^2 = -(T_s - T_o) \, ds^*/dM$. Then:
1. If the boundary-layer budgets give $ds_b/dM = -C_k (s_0^* - s_b) / (C_D r_m v_m)$,
   then $V_{\max}^2 = (C_k / C_D)(T_s - T_o)(s_0^* - s_b)$, which equals
   $(C_k / C_D)((T_s - T_o) / T_s)(k_0^* - k_b)$.
2. (Bister–Emanuel.) If frictional dissipative heating $C_D |V|^3$ is returned to the
   inflow as an enthalpy source, so that
   $ds_b/dM = -(C_k (s_0^* - s_b) + C_D v_m^2 / T_s) / (C_D r_m v_m)$, then
   $V_{\max}^2 = (C_k / C_D)((T_s - T_o) / T_o)(k_0^* - k_b)$.

Sources: K. A. Emanuel, *An air–sea interaction theory for tropical cyclones. Part I:
Steady-state maintenance*, Journal of the Atmospheric Sciences 43 (1986); M. Bister and
K. A. Emanuel, *Dissipative heating and hurricane intensity*, Meteorology and
Atmospheric Physics 65 (1998); G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*,
2nd ed., Cambridge University Press (2017). -/
public theorem_wanted emanuel_hurricane_maximum_potential_intensity
    (Ck CD Ts To rm vm s0 k0 kb dsStar dsB : ℝ) (sStar sB : ℝ → ℝ)
    (hCk : 0 < Ck) (hCD : 0 < CD) (hTo : 0 < To) (hToTs : To < Ts)
    (hrm : 0 < rm) (hvm : 0 < vm)
    (hmix : ∀ M : ℝ, sB M = sStar M)
    (hdsStar : HasDerivAt sStar dsStar (rm * vm))
    (hdsB : HasDerivAt sB dsB (rm * vm))
    (hfree : rm * vm / rm ^ 2 = -(Ts - To) * dsStar)
    (henth : Ts * (s0 - sB (rm * vm)) = k0 - kb) :
    (dsB = -(Ck * (s0 - sB (rm * vm))) / (CD * rm * vm) →
      vm ^ 2 = Ck / CD * (Ts - To) * (s0 - sB (rm * vm)) ∧
      vm ^ 2 = Ck / CD * ((Ts - To) / Ts) * (k0 - kb)) ∧
    (dsB = -(Ck * (s0 - sB (rm * vm)) + CD * vm ^ 2 / Ts) / (CD * rm * vm) →
      vm ^ 2 = Ck / CD * ((Ts - To) / To) * (k0 - kb))

/-! ## Charney–DeVore multiple equilibria -/

/-- **Charney–DeVore steady-state cubic.**
$F(U) = (U^* - U)(\kappa^2 + k^2 (U - U_R)^2) - \gamma h_0^2 U$. -/
def cdvCubic (Ustar UR κ k γ h0 U : ℝ) : ℝ :=
  (Ustar - U) * (κ ^ 2 + k ^ 2 * (U - UR) ^ 2) - γ * h0 ^ 2 * U

/-- **Three-mode Charney–DeVore truncation.** The Galerkin truncation with zonal wind $U$
and wave amplitudes $A$, $B$ of $\cos(kx) \sin(\pi y / L)$ and $\sin(kx) \sin(\pi y / L)$,
Ekman damping $\kappa$, and topographic coupling constants $c, d > 0$ fixed by the
retained modes: $\dot{U} = \kappa (U^* - U) + c h_0 B$, $\dot{A} = -\kappa A + k (U - U_R) B$,
$\dot{B} = -\kappa B - k (U - U_R) A - d h_0 U$. -/
def cdvVectorField (Ustar UR κ k h0 c d : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (κ * (Ustar - y.1) + c * h0 * y.2.2,
   -κ * y.2.1 + k * (y.1 - UR) * y.2.2,
   -κ * y.2.2 - k * (y.1 - UR) * y.2.1 - d * h0 * y.1)

/-- **Slaved zonal-flow dynamics.** The equation
$\dot{U} = \kappa F(U) / (\kappa^2 + k^2 (U - U_R)^2)$, obtained by replacing the wave by
its steady damped topographic response. -/
def cdvSlaved (Ustar UR κ k γ h0 U : ℝ) : ℝ :=
  κ * cdvCubic Ustar UR κ k γ h0 U / (κ ^ 2 + k ^ 2 * (U - UR) ^ 2)

/-- **Three-root region.** The region of $(\kappa, h_0)$-parameter space with
$\kappa, h_0 > 0$ in which $F$ has three distinct real roots. -/
def cdvThreeRootRegion (Ustar UR k γ : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ ∃ U1 U2 U3 : ℝ, U1 < U2 ∧ U2 < U3 ∧
    cdvCubic Ustar UR q.1 k γ q.2 U1 = 0 ∧ cdvCubic Ustar UR q.1 k γ q.2 U2 = 0 ∧
    cdvCubic Ustar UR q.1 k γ q.2 U3 = 0}

/-- **Charney–DeVore multiple blocking equilibria.**
For the three-mode truncation with $k > 0$, $0 < U_R < U^*$, couplings $c, d > 0$, and
$\gamma = c d$:
1. For $\kappa > 0$, steady states correspond exactly to real roots of
   $F(U) = (U^* - U)(\kappa^2 + k^2 (U - U_R)^2) - \gamma h_0^2 U$.
2. For fixed $\kappa > 0$ and $|h_0|$ small, or fixed $h_0$ and $\kappa$ large, $F$ has
   exactly one real root. For every $\varepsilon > 0$, for all sufficiently small
   $h_0 > 0$ there is $\kappa_0(h_0) > 0$ such that for $0 < \kappa < \kappa_0$ the roots
   are exactly three, $U_1 < U_R < U_2 < U_3 < U^*$, with $(U_R - U_1) / h_0$ and
   $(U_2 - U_R) / h_0$ within $\varepsilon$ of $\sqrt{\gamma U_R / (k^2 (U^* - U_R))}$.
3. $F'(U_1) < 0$, $F'(U_2) > 0$, $F'(U_3) < 0$, so under the slaved dynamics
   $\dot{U} = \kappa F(U) / (\kappa^2 + k^2 (U - U_R)^2)$ the states $U_1$ (blocked) and
   $U_3$ (zonal) are linearly stable and $U_2$ unstable; and on the boundary of the
   three-root region in the open $(\kappa, h_0)$ quadrant, $F$ has a double root
   ($F = F' = 0$), the saddle-node set.

Sources: J. G. Charney and J. G. DeVore, *Multiple flow equilibria in the atmosphere
and blocking*, Journal of the Atmospheric Sciences 36 (1979); G. K. Vallis,
*Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017). -/
public theorem_wanted charney_devore_multiple_blocking_equilibria
    (Ustar UR k c d : ℝ) (hUR : 0 < UR) (hURU : UR < Ustar) (hk : 0 < k)
    (hc : 0 < c) (hd : 0 < d) :
    (∀ κ h0 U : ℝ, 0 < κ →
      ((∃ A B : ℝ, cdvVectorField Ustar UR κ k h0 c d (U, A, B) = 0) ↔
        cdvCubic Ustar UR κ k (c * d) h0 U = 0)) ∧
    (∀ κ : ℝ, 0 < κ → ∃ h1 > 0, ∀ h0 : ℝ, |h0| < h1 →
      ∃! U : ℝ, cdvCubic Ustar UR κ k (c * d) h0 U = 0) ∧
    (∀ h0 : ℝ, ∃ κ1 > 0, ∀ κ > κ1, ∃! U : ℝ, cdvCubic Ustar UR κ k (c * d) h0 U = 0) ∧
    (∀ ε > 0, ∃ h1 > 0, ∀ h0 ∈ Ioo 0 h1, ∃ κ0 > 0, ∀ κ ∈ Ioo 0 κ0,
      ∃ U1 U2 U3 : ℝ, U1 < UR ∧ UR < U2 ∧ U2 < U3 ∧ U3 < Ustar ∧
        (∀ U : ℝ, cdvCubic Ustar UR κ k (c * d) h0 U = 0 ↔ U = U1 ∨ U = U2 ∨ U = U3) ∧
        |(UR - U1) / h0 - Real.sqrt (c * d * UR / (k ^ 2 * (Ustar - UR)))| < ε ∧
        |(U2 - UR) / h0 - Real.sqrt (c * d * UR / (k ^ 2 * (Ustar - UR)))| < ε ∧
        deriv (cdvCubic Ustar UR κ k (c * d) h0) U1 < 0 ∧
        0 < deriv (cdvCubic Ustar UR κ k (c * d) h0) U2 ∧
        deriv (cdvCubic Ustar UR κ k (c * d) h0) U3 < 0 ∧
        deriv (cdvSlaved Ustar UR κ k (c * d) h0) U1 < 0 ∧
        0 < deriv (cdvSlaved Ustar UR κ k (c * d) h0) U2 ∧
        deriv (cdvSlaved Ustar UR κ k (c * d) h0) U3 < 0) ∧
    (∀ q ∈ frontier (cdvThreeRootRegion Ustar UR k (c * d)), 0 < q.1 → 0 < q.2 →
      ∃ U : ℝ, cdvCubic Ustar UR q.1 k (c * d) q.2 U = 0 ∧
        deriv (cdvCubic Ustar UR q.1 k (c * d) q.2) U = 0)

/-! ## Plumb two-wave QBO instability -/

/-- **Wave momentum flux.** The momentum flux of the wave with phase speed $\pm c$,
$F_\pm(z) = \pm F_0 \exp(-\int_0^z \alpha N / (k (c \mp \bar{u}(z'))^2) \, dz')$. -/
def plumbFlux (sgn F0 α N k c : ℝ) (ubar : ℝ → ℝ) (z : ℝ) : ℝ :=
  sgn * F0 * Real.exp (-∫ z' in (0 : ℝ)..z, α * N / (k * (c - sgn * ubar z') ^ 2))

/-- **Wave drag on the mean flow.** $-\rho_0^{-1} \partial_z (F_+ + F_-)$. -/
def plumbWaveDrag (ρ0 F0 α N k c : ℝ) (ubar : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(1 / ρ0) *
    deriv (fun z' => plumbFlux 1 F0 α N k c ubar z' + plumbFlux (-1) F0 α N k c ubar z') z

/-- **Damping scale.** $\lambda = \alpha N / (k c^2)$. -/
def plumbLambda (α N k c : ℝ) : ℝ := α * N / (k * c ^ 2)

/-- **Forcing strength.** $\mu = 4 \alpha N F_0 / (\rho_0 k c^3)$. -/
def plumbMu (ρ0 F0 α N k c : ℝ) : ℝ := 4 * α * N * F0 / (ρ0 * k * c ^ 3)

/-- **Linearized mean-flow operator.**
$\mathcal{L}_\mu w = \nu w'' + \mu (e^{-\lambda z} \int_0^z w)'$ on real profiles. -/
def plumbLinearRHS (ν lam μ : ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  ν * deriv (deriv w) z +
    μ * deriv (fun z' => Real.exp (-lam * z') * ∫ y in (0 : ℝ)..z', w y) z

/-- **Linearized mean-flow operator on complex profiles.** The same operator
$\mathcal{L}_\mu w = \nu w'' + \mu (e^{-\lambda z} \int_0^z w)'$, acting on complex-valued
profiles. -/
def plumbLinearRHSC (ν lam μ : ℝ) (w : ℝ → ℂ) (z : ℝ) : ℂ :=
  (ν : ℂ) * deriv (deriv w) z +
    (μ : ℂ) * deriv (fun z' => (Real.exp (-lam * z') : ℂ) * ∫ y in (0 : ℝ)..z', w y) z

/-- **Plumb two-wave instability of the resting stratosphere.**
In the Holton–Lindzen–Plumb model of the quasi-biennial oscillation on $0 < z < D$ with
$\rho_0, \nu, k, c, F_0, \alpha, N > 0$,
$\partial_t \bar{u} = \nu \partial_z^2 \bar{u} - \rho_0^{-1} \partial_z (F_+ + F_-)$,
$\bar{u}(0) = \bar{u}(D) = 0$:
0. The resting state $\bar{u} \equiv 0$ is steady (the fluxes cancel).
1. (Linearization.) The derivative at $\varepsilon = 0$ of the wave drag of
   $\varepsilon u$ is $\mu \partial_z (e^{-\lambda z} \int_0^z u)$, with
   $\lambda = \alpha N / (k c^2)$ and $\mu = 4 \alpha N F_0 / (\rho_0 k c^3)$.
2. (Weak forcing.) If $0 < \mu < \sqrt{2} \pi \nu / D^2$, every classical solution of
   $\partial_t u = \mathcal{L}_\mu u$, $u(t, 0) = u(t, D) = 0$, decays exponentially in
   $L^2(0, D)$ at a uniform rate.
3. (Strong forcing.) There is a finite $\mu_c$ such that for $\mu > \mu_c$ the operator
   $\mathcal{L}_\mu$ with Dirichlet conditions has an eigenvalue with positive real part,
   so the resting atmosphere is unstable to a growing mean-flow shear.

The compact-resolvent property and the finite-amplitude periodic oscillation seen in
Plumb's numerical solutions are described in the roadmap page and are not part of this
target statement.

Sources: J. R. Holton and R. S. Lindzen, *An updated theory for the quasi-biennial
cycle of the tropical stratosphere*, Journal of the Atmospheric Sciences 29 (1972);
R. A. Plumb, *The interaction of two internal waves with the mean flow: implications
for the theory of the quasi-biennial oscillation*, Journal of the Atmospheric Sciences
34 (1977); G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge
University Press (2017). -/
public theorem_wanted plumb_two_wave_qbo_reversal
    (ρ0 ν D k c F0 α N : ℝ) (hρ0 : 0 < ρ0) (hν : 0 < ν) (hD : 0 < D) (hk : 0 < k)
    (hc : 0 < c) (hF0 : 0 < F0) (hα : 0 < α) (hN : 0 < N) :
    (∀ z : ℝ, plumbWaveDrag ρ0 F0 α N k c (fun _ => 0) z = 0) ∧
    (∀ u : ℝ → ℝ, ContDiff ℝ 1 u → ∀ z ∈ Ioo 0 D,
      HasDerivAt (fun ε : ℝ => plumbWaveDrag ρ0 F0 α N k c (fun z' => ε * u z') z)
        (plumbMu ρ0 F0 α N k c *
          deriv (fun z' => Real.exp (-plumbLambda α N k c * z') *
            ∫ y in (0 : ℝ)..z', u y) z) 0) ∧
    (∀ μ : ℝ, 0 < μ → μ < Real.sqrt 2 * Real.pi * ν / D ^ 2 →
      ∃ C > 0, ∃ γ > 0, ∀ u : ℝ → ℝ → ℝ,
        ContDiff ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) →
        (∀ t : ℝ, 0 < t → ∀ z ∈ Ioo 0 D,
          deriv (fun t' => u t' z) t = plumbLinearRHS ν (plumbLambda α N k c) μ (u t) z) →
        (∀ t : ℝ, 0 ≤ t → u t 0 = 0 ∧ u t D = 0) →
        ∀ t : ℝ, 0 ≤ t →
          ∫ z in (0 : ℝ)..D, u t z ^ 2 ≤
            C * Real.exp (-γ * t) * ∫ z in (0 : ℝ)..D, u 0 z ^ 2) ∧
    (∃ μc : ℝ, ∀ μ > μc, ∃ σ : ℂ, 0 < σ.re ∧ ∃ φ : ℝ → ℂ,
      ContDiff ℝ 2 φ ∧ (∃ z ∈ Ioo 0 D, φ z ≠ 0) ∧ φ 0 = 0 ∧ φ D = 0 ∧
      ∀ z ∈ Ioo 0 D, σ * φ z = plumbLinearRHSC ν (plumbLambda α N k c) μ φ z)

end

end WantedExt.EarthScience.PlanetaryCirculationEnergeticsWanted
