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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Frontogenesis and symmetric instability

Formal target statements for three results of semigeostrophic theory:

1. **Hoskins–Bretherton semigeostrophic frontogenesis** (Hoskins and Bretherton
   1972): in geostrophic coordinates the uniform-potential-vorticity deformation front
   reduces to a linear Neumann problem with explicitly advected lid data, and the
   Jacobian of the map back to physical space vanishes on a lid in finite time.
2. **Benamou–Brenier–Cullen optimal-transport formulation** (Cullen and Purser 1984;
   Benamou and Brenier 1998): global weak solutions of the dual
   transport/Monge–Ampère problem in geostrophic coordinates.
3. **Stone–Hoskins symmetric instability** (Stone 1966; Hoskins 1974): growing
   symmetric modes exist exactly when `f q < 0`, with the maximal growth rate given by
   the smaller eigenvalue of the slantwise stability matrix.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.FrontogenesisSymmetricInstabilityWanted

noncomputable section

/-! ## Hoskins–Bretherton frontogenesis -/

/-- **Horizontal partial derivative.** The derivative $\partial_X \Psi(X, Z)$, taken in the
first argument at fixed height $Z$. -/
def partialX (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  deriv (fun X' => Ψ X' Z) X

/-- **Second horizontal partial derivative.** The derivative $\partial_X^2 \Psi(X, Z)$. -/
def partialXX (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  deriv (fun X' => deriv (fun X'' => Ψ X'' Z) X') X

/-- **Second vertical partial derivative.** The derivative $\partial_Z^2 \Psi(X, Z)$, used at
interior heights. -/
def partialZZ (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  deriv (fun Z' => deriv (fun Z'' => Ψ X Z'') Z') Z

/-- **One-sided vertical derivative on the slab.** The derivative $\partial_Z \Psi(X, Z)$
taken within the closed slab $0 \le Z \le H$, so it is one-sided on the lids $Z = 0$ and
$Z = H$. -/
def partialZSlab (H : ℝ) (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  derivWithin (fun Z' => Ψ X Z') (Icc 0 H) Z

/-- **Time slice.** The function $(X, Z) \mapsto \Phi(X, Z, T)$ obtained from a function of
$(X, Z, T)$ by fixing the time $T$. -/
def timeSlice (Φ : ℝ → ℝ → ℝ → ℝ) (T : ℝ) : ℝ → ℝ → ℝ :=
  fun X Z => Φ X Z T

/-- **Hoskins–Bretherton Neumann problem.** The predicate that $\Psi$ solves the
Hoskins–Bretherton Neumann problem in geostrophic coordinates on the strip
$\mathbb{R} \times [0, H]$: $\Psi$ is $C^2$ on the closed strip,
$\partial_X^2 \Psi + (f^2 / N^2)\, \partial_Z^2 \Psi = f^2$ for $0 < Z < H$,
$\partial_Z \Psi = b_0$ on $Z = 0$, $\partial_Z \Psi = b_H$ on $Z = H$, and
$\partial_X \Psi \to 0$ as $|X| \to \infty$ uniformly in $Z \in [0, H]$. -/
def IsSGNeumannSolution (f N2 H : ℝ) (b0 bH : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Ψ p.1 p.2) (univ ×ˢ Icc 0 H) ∧
  (∀ X : ℝ, ∀ Z ∈ Ioo 0 H, partialXX Ψ X Z + f ^ 2 / N2 * partialZZ Ψ X Z = f ^ 2) ∧
  (∀ X : ℝ, partialZSlab H Ψ X 0 = b0 X) ∧
  (∀ X : ℝ, partialZSlab H Ψ X H = bH X) ∧
  (∀ ε > 0, ∃ R : ℝ, ∀ X : ℝ, R ≤ |X| → ∀ Z ∈ Icc 0 H, |partialX Ψ X Z| ≤ ε)

/-- **Lower-lid buoyancy.** The buoyancy in geostrophic coordinates on the lower lid,
advected by the deformation $DX/Dt = -\alpha X$: $b(X, 0, T) = \beta_0(X e^{\alpha T})$. -/
def hbLowerLid (α : ℝ) (β0 : ℝ → ℝ) (T X : ℝ) : ℝ :=
  β0 (X * Real.exp (α * T))

/-- **Upper-lid buoyancy.** The buoyancy in geostrophic coordinates on the upper lid,
$b(X, H, T) = N^2 H + \beta_H(X e^{\alpha T})$. -/
def hbUpperLid (α N2 H : ℝ) (βH : ℝ → ℝ) (T X : ℝ) : ℝ :=
  N2 * H + βH (X * Real.exp (α * T))

/-- **Jacobian of the geostrophic map.** The Jacobian of the map from geostrophic to
physical position, $J = \partial x / \partial X = 1 - f^{-2} \partial_X^2 \Phi$, equal to
$f / (f + \partial_x v_g)$. -/
def hbJacobian (f : ℝ) (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  1 - partialXX Ψ X Z / f ^ 2

/-- **Physical cross-front position.** The position $x = X - f^{-2} \partial_X \Phi$. -/
def hbPhysicalPosition (f : ℝ) (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  X - partialX Ψ X Z / f ^ 2

/-- **Hoskins–Bretherton semigeostrophic frontogenesis.**
On an $f$-plane ($f > 0$) between rigid lids $Z = 0$ and $Z = H$, with confluent strain
rate $\alpha > 0$ and uniform initial potential vorticity $q_0 > 0$ (so $N^2 = q_0 / f$),
let the initial lid buoyancy be $\beta_0(X)$ at $Z = 0$ and $N^2 H + \beta_H(X)$ at $Z = H$,
where $\beta_0$ and $\beta_H$ are smooth with bounded derivatives, share far-field limits
$\beta_+ \ne \beta_-$ as $X \to \pm\infty$, are integrable perturbations of these limits on
the half-lines, and satisfy $\int (\beta_H - \beta_0)\, dX = 0$. Then, in geostrophic
coordinates $(X, Z, T)$:
1. There is a modified potential $\Phi$, smooth on
   $\mathbb{R} \times [0, H] \times [0, \infty)$, which for every $T \ge 0$ solves
   $\partial_X^2 \Phi + (f^2 / N^2)\, \partial_Z^2 \Phi = f^2$ with Neumann data
   $\partial_Z \Phi = \beta_0(X e^{\alpha T})$ on $Z = 0$ and
   $\partial_Z \Phi = N^2 H + \beta_H(X e^{\alpha T})$ on $Z = H$ (the lid buoyancy is
   advected by $DX/Dt = -\alpha X$ and conserved, $Db/Dt = 0$), and
   $\partial_X \Phi \to 0$ as $|X| \to \infty$; this determines $\Phi$ up to an additive
   constant.
2. The Jacobian $J = 1 - f^{-2} \partial_X^2 \Phi$ tends to $1$ as $|X| \to \infty$, is
   harmonic in the stretched variables
   ($\partial_X^2 J + (f^2 / N^2)\, \partial_Z^2 J = 0$), and its infimum over the closed
   strip is attained (or approached) on a lid.
3. If initially $J > 0$ (equivalently $f + \partial_x v_g > 0$), then the collapse time
   $T^*$ is finite and positive: for $0 \le T < T^*$, $J > 0$ and
   $X \mapsto x = X - f^{-2} \partial_X \Phi$ is an increasing bijection of each level; at
   $T^*$ the Jacobian vanishes at a lid point; and as $T \uparrow T^*$ the lid relative
   vorticity $\partial_x v_g = f (1 / J - 1)$ and the lid cross-front buoyancy gradient
   $\partial_x b = (\partial_X b) / J$ are unbounded (a surface front).

Sources: B. J. Hoskins and F. P. Bretherton, *Atmospheric frontogenesis models:
mathematical formulation and solution*, Journal of the Atmospheric Sciences 29 (1972);
M. J. P. Cullen, *A Mathematical Theory of Large-Scale Atmosphere/Ocean Flow*, Imperial
College Press (2006); G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed.,
Cambridge University Press (2017). -/
public theorem_wanted hoskins_bretherton_semigeostrophic_frontogenesis
    (f H α q0 βp βm : ℝ) (β0 βH : ℝ → ℝ)
    (hf : 0 < f) (hH : 0 < H) (hα : 0 < α) (hq0 : 0 < q0)
    (hβ0 : ∀ n : ℕ, ContDiff ℝ n β0) (hβH : ∀ n : ℕ, ContDiff ℝ n βH)
    (hβ0b : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ X : ℝ, |iteratedDeriv n β0 X| ≤ C)
    (hβHb : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ X : ℝ, |iteratedDeriv n βH X| ≤ C)
    (hβ0p : Tendsto β0 atTop (nhds βp)) (hβ0m : Tendsto β0 atBot (nhds βm))
    (hβHp : Tendsto βH atTop (nhds βp)) (hβHm : Tendsto βH atBot (nhds βm))
    (hβpm : βp ≠ βm)
    (hi0p : IntegrableOn (fun X => β0 X - βp) (Ici 0))
    (hi0m : IntegrableOn (fun X => β0 X - βm) (Iic 0))
    (hiHp : IntegrableOn (fun X => βH X - βp) (Ici 0))
    (hiHm : IntegrableOn (fun X => βH X - βm) (Iic 0))
    (hflux : ∫ X : ℝ, (βH X - β0 X) = 0) :
    ∃ Φ : ℝ → ℝ → ℝ → ℝ,
      (∀ n : ℕ, ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ => Φ p.1 p.2.1 p.2.2)
        (univ ×ˢ (Icc 0 H ×ˢ Ici 0))) ∧
      (∀ T : ℝ, 0 ≤ T →
        IsSGNeumannSolution f (q0 / f) H (hbLowerLid α β0 T)
          (hbUpperLid α (q0 / f) H βH T) (timeSlice Φ T)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ Ψ : ℝ → ℝ → ℝ,
        IsSGNeumannSolution f (q0 / f) H (hbLowerLid α β0 T)
          (hbUpperLid α (q0 / f) H βH T) Ψ →
        ∃ C : ℝ, ∀ X : ℝ, ∀ Z ∈ Icc 0 H, Ψ X Z = Φ X Z T + C) ∧
      (∀ T : ℝ, 0 ≤ T →
        (∀ Z ∈ Icc 0 H,
          Tendsto (fun X => hbJacobian f (timeSlice Φ T) X Z) (cocompact ℝ) (nhds 1)) ∧
        (∀ X : ℝ, ∀ Z ∈ Ioo 0 H,
          partialXX (hbJacobian f (timeSlice Φ T)) X Z +
            f ^ 2 / (q0 / f) * partialZZ (hbJacobian f (timeSlice Φ T)) X Z = 0) ∧
        (∀ X : ℝ, ∀ Z ∈ Icc 0 H, ∃ X' : ℝ,
          min (hbJacobian f (timeSlice Φ T) X' 0) (hbJacobian f (timeSlice Φ T) X' H) ≤
            hbJacobian f (timeSlice Φ T) X Z)) ∧
      ((∀ X : ℝ, ∀ Z ∈ Icc 0 H, 0 < hbJacobian f (timeSlice Φ 0) X Z) →
        ∃ Tstar : ℝ, 0 < Tstar ∧
          (∀ T ∈ Ico 0 Tstar, ∀ X : ℝ, ∀ Z ∈ Icc 0 H,
            0 < hbJacobian f (timeSlice Φ T) X Z) ∧
          (∀ T ∈ Ico 0 Tstar, ∀ Z ∈ Icc 0 H,
            StrictMono (fun X => hbPhysicalPosition f (timeSlice Φ T) X Z) ∧
            Function.Surjective (fun X => hbPhysicalPosition f (timeSlice Φ T) X Z)) ∧
          (∃ X₀ Z₀ : ℝ, (Z₀ = 0 ∨ Z₀ = H) ∧ hbJacobian f (timeSlice Φ Tstar) X₀ Z₀ = 0) ∧
          (∀ M : ℝ, ∃ T ∈ Ico 0 Tstar, ∃ X Z : ℝ, (Z = 0 ∨ Z = H) ∧
            M < f * (1 / hbJacobian f (timeSlice Φ T) X Z - 1)) ∧
          (∀ M : ℝ, ∃ T ∈ Ico 0 Tstar, ∃ X : ℝ,
            M < |deriv (hbLowerLid α β0 T) X| / hbJacobian f (timeSlice Φ T) X 0 ∨
            M < |deriv (hbUpperLid α (q0 / f) H βH T) X| /
              hbJacobian f (timeSlice Φ T) X H))

/-! ## Benamou–Brenier–Cullen optimal-transport formulation -/

/-- **Coordinate gradient on three-space.** The gradient
$\nabla g(X) = (\partial_1 g(X), \partial_2 g(X), \partial_3 g(X))$ on $\mathbb{R}^3$,
computed by applying the Fréchet derivative to the coordinate vectors. -/
def grad3 (g : (Fin 3 → ℝ) → ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ g X (Pi.single i 1)

/-- **Dual semigeostrophic velocity.** The velocity in geostrophic coordinates,
$w(X) = J(X - \nabla P^*(X))$ with $J(a_1, a_2, a_3) = (-a_2, a_1, 0)$; with coordinates
indexed from $0$, this reads $w = (-(X_1 - \partial_1 P^*), X_0 - \partial_0 P^*, 0)$. -/
def sgDualVelocity (Pstar : (Fin 3 → ℝ) → ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(X 1 - grad3 Pstar X 1), X 0 - grad3 Pstar X 0, 0]

/-- **Benamou–Brenier–Cullen optimal-transport formulation.**
Global weak existence for the dual problem of the semigeostrophic equations. Let
$\Omega \subseteq \mathbb{R}^3$ be a bounded open set normalized to $|\Omega| = 1$ (with
$f = 1$), and let $\nu_0 \ge 0$ be a compactly supported probability density in
$L^p(\mathbb{R}^3)$ for some $p > 1$. Then for every $T > 0$ the dual problem
$\partial_t \nu + \nabla_X \cdot (\nu w) = 0$, $w = J(X - \nabla P_t^*(X))$,
$\det D^2 P_t^* = \nu_t$, $\nabla P_t^*(X) \in \overline{\Omega}$, has a weak solution on
$[0, T]$: $\nu_t \ge 0$ with support in a fixed ball, $\nu \in L^\infty(0, T; L^p)$,
$P_t^*$ convex, $\nabla P_t^*$ pushing $\nu_t$ forward to Lebesgue measure on $\Omega$ (the
Brenier solution of the second boundary-value problem for the Monge–Ampère equation) with
$\nabla P_t^* \in \overline{\Omega}$ on the support of $\nu_t$, the field $w$ weakly
divergence-free, and the transport equation holding against every compactly supported
$C^1$ test function on $[0, T) \times \mathbb{R}^3$ with initial datum $\nu_0$.

The physical-space equivalence for smooth solutions with $D^2 P_t$ positive definite,
which motivates this dual problem, is described in the roadmap page and is not part of
this target statement.

Sources: M. J. P. Cullen and R. J. Purser, *An extended Lagrangian theory of
semi-geostrophic frontogenesis*, Journal of the Atmospheric Sciences 41 (1984);
J.-D. Benamou and Y. Brenier, *Weak existence for the semigeostrophic equations
formulated as a coupled Monge–Ampère/transport problem*, SIAM Journal on Applied
Mathematics 58 (1998); M. J. P. Cullen, *A Mathematical Theory of Large-Scale
Atmosphere/Ocean Flow*, Imperial College Press (2006). -/
public theorem_wanted benamou_brenier_cullen_semigeostrophic_ot
    (Ω : Set (Fin 3 → ℝ)) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩv : volume Ω = 1)
    (ν0 : (Fin 3 → ℝ) → ℝ) (p : ℝ) (hp : 1 < p)
    (hν0m : Measurable ν0) (hν0n : ∀ X, 0 ≤ ν0 X) (hν0c : HasCompactSupport ν0)
    (hν0i : ∫ X, ν0 X = 1) (hν0p : MemLp ν0 (ENNReal.ofReal p) volume) :
    ∀ T : ℝ, 0 < T →
      ∃ (ν : ℝ → (Fin 3 → ℝ) → ℝ) (Pstar : ℝ → (Fin 3 → ℝ) → ℝ) (R C : ℝ),
        Measurable (fun q : ℝ × (Fin 3 → ℝ) => ν q.1 q.2) ∧
        ν 0 = ν0 ∧
        (∀ t ∈ Icc 0 T,
          (∀ X, 0 ≤ ν t X) ∧
          (∀ X, R < ‖X‖ → ν t X = 0) ∧
          MemLp (ν t) (ENNReal.ofReal p) volume ∧
          eLpNorm (ν t) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C ∧
          ConvexOn ℝ univ (Pstar t) ∧
          (∀ g : (Fin 3 → ℝ) → ℝ, Continuous g → (∃ K : ℝ, ∀ x, |g x| ≤ K) →
            ∫ X, g (grad3 (Pstar t) X) * ν t X = ∫ x in Ω, g x) ∧
          (∀ᵐ X ∂volume, 0 < ν t X → grad3 (Pstar t) X ∈ closure Ω) ∧
          (∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
            ∫ X, ∑ i : Fin 3, sgDualVelocity (Pstar t) X i * grad3 φ X i = 0)) ∧
        (∀ φ : ℝ × (Fin 3 → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          (∀ t X, T ≤ t → φ (t, X) = 0) →
          (∫ t in (0 : ℝ)..T, ∫ X, ν t X * (deriv (fun s => φ (s, X)) t +
              ∑ i : Fin 3, sgDualVelocity (Pstar t) X i * grad3 (fun Y => φ (t, Y)) X i)) +
            ∫ X, ν0 X * φ (0, X) = 0)

/-! ## Stone–Hoskins symmetric instability -/

/-- **Inertial frequency squared.** $F^2 = f (f - \partial_y U)$. -/
def siF2 (f Uy : ℝ) : ℝ := f * (f - Uy)

/-- **Baroclinicity.** $S^2 = \partial_y B = -f \partial_z U$, by thermal wind balance
$f \partial_z U = -\partial_y B$. -/
def siS2 (f Uz : ℝ) : ℝ := -f * Uz

/-- **Ertel potential vorticity of the basic state.**
$q = (f - \partial_y U) N^2 + \partial_z U \, \partial_y B$ with
$\partial_y B = -f \partial_z U$. -/
def siErtelPV (f Uy Uz N2 : ℝ) : ℝ := (f - Uy) * N2 + Uz * (-f * Uz)

/-- **Plane-wave growth rate squared.**
$\sigma^2(l, m) = -(N^2 l^2 - 2 S^2 l m + F^2 m^2) / (l^2 + m^2)$. -/
def siGrowthRateSq (N2 F2 S2 l m : ℝ) : ℝ :=
  -(N2 * l ^ 2 - 2 * S2 * l * m + F2 * m ^ 2) / (l ^ 2 + m ^ 2)

/-- **Smaller eigenvalue of the slantwise stability matrix.** For the matrix with rows
$(N^2, -S^2)$ and $(-S^2, F^2)$,
$\lambda_{\min} = (N^2 + F^2)/2 - \sqrt{((N^2 - F^2)/2)^2 + S^4}$. -/
def siLambdaMin (N2 F2 S2 : ℝ) : ℝ :=
  (N2 + F2) / 2 - Real.sqrt (((N2 - F2) / 2) ^ 2 + S2 ^ 2)

/-- **Maximal growth rate squared.**
$\sigma_{\max}^2 = \sqrt{((N^2 - F^2)/2)^2 + S^4} - (N^2 + F^2)/2 = -\lambda_{\min}$. -/
def siSigmaMaxSq (N2 F2 S2 : ℝ) : ℝ :=
  Real.sqrt (((N2 - F2) / 2) ^ 2 + S2 ^ 2) - (N2 + F2) / 2

/-- **Symmetric plane wave.** $\psi(t, y, z) = e^{\sigma t} \cos(l y + m z)$. -/
def siPlaneWave (σ l m : ℝ) (t y z : ℝ) : ℝ :=
  Real.exp (σ * t) * Real.cos (l * y + m * z)

/-- **Second meridional derivative.** $\partial_y^2 \psi(t, y, z)$. -/
def siDyy (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun y' => deriv (fun y'' => ψ t y'' z) y') y

/-- **Second vertical derivative.** $\partial_z^2 \psi(t, y, z)$. -/
def siDzz (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun z' => deriv (fun z'' => ψ t y z'') z') z

/-- **Mixed meridional-vertical derivative.** $\partial_y \partial_z \psi(t, y, z)$. -/
def siDyz (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun y' => deriv (fun z' => ψ t y' z') z) y

/-- **Linearized symmetric-disturbance operator.** The operator
$\partial_t^2 \nabla^2 \psi + N^2 \psi_{yy} - 2 S^2 \psi_{yz} + F^2 \psi_{zz}$, where subscripts
denote partial derivatives and $\nabla^2 = \partial_y^2 + \partial_z^2$. -/
def siOperator (N2 F2 S2 : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun t' => deriv (fun t'' => siDyy ψ t'' y z + siDzz ψ t'' y z) t') t +
    N2 * siDyy ψ t y z - 2 * S2 * siDyz ψ t y z + F2 * siDzz ψ t y z

/-- **Stone–Hoskins symmetric instability criterion.**
For an inviscid Boussinesq basic state on an $f$-plane ($f \ne 0$) with uniform gradients
$\partial_y U$ and $\partial_z U$, thermal wind balance $\partial_y B = -f \partial_z U$,
and $N^2 = \partial_z B > 0$:
0. $f q = F^2 N^2 - S^4$.
1. The plane wave $e^{\sigma t} \cos(l y + m z)$ with $(l, m) \ne (0, 0)$ solves the
   linearized symmetric equation iff
   $\sigma^2 = -(N^2 l^2 - 2 S^2 l m + F^2 m^2) / (l^2 + m^2)$; an exponentially growing
   ($\sigma > 0$) symmetric mode exists iff $f q < 0$ (Hoskins' criterion).
2. The supremum of $\sigma^2$ over nonzero wavevectors is attained and equals
   $\sigma_{\max}^2 = \sqrt{((N^2 - F^2)/2)^2 + S^4} - (N^2 + F^2)/2 = -\lambda_{\min}$,
   attained exactly by eigenvectors of $\lambda_{\min}$ for the matrix with rows
   $(N^2, -S^2)$ and $(-S^2, F^2)$.
3. For uniform vertical shear $U = \Lambda z$ ($\partial_y U = 0$,
   $\partial_z U = \Lambda \ne 0$) with $\mathrm{Ri} = N^2 / \Lambda^2$:
   $f q = f^2 N^2 (1 - \mathrm{Ri}^{-1})$, so instability occurs iff $\mathrm{Ri} < 1$; and
   for fixed $\mathrm{Ri} \in (0, 1)$, $\sigma_{\max} \sim |f| (\mathrm{Ri}^{-1} - 1)^{1/2}$
   as $N^2 / f^2 \to \infty$ (here $F^2 = f^2$, $S^2 = -f \Lambda$,
   $\Lambda = \sqrt{N^2 / \mathrm{Ri}}$).

Stone's comparison of symmetric, baroclinic and Kelvin–Helmholtz growth rates in the
non-geostrophic Eady problem ($\mathrm{Ri}_c \approx 0.95$) is an approximate numerical
classification described in the roadmap page and is not part of this target statement.

Sources: P. H. Stone, *On non-geostrophic baroclinic stability*, Journal of the
Atmospheric Sciences 23 (1966); B. J. Hoskins, *The role of potential vorticity in
symmetric stability and instability*, Quarterly Journal of the Royal Meteorological
Society 100 (1974); G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed.,
Cambridge University Press (2017). -/
public theorem_wanted stone_hoskins_symmetric_instability
    (f Uy Uz N2 : ℝ) (hf : f ≠ 0) (hN2 : 0 < N2) :
    f * siErtelPV f Uy Uz N2 = siF2 f Uy * N2 - siS2 f Uz ^ 2 ∧
    (∀ σ l m : ℝ, (l, m) ≠ (0, 0) →
      ((∀ t y z : ℝ,
          siOperator N2 (siF2 f Uy) (siS2 f Uz) (siPlaneWave σ l m) t y z = 0) ↔
        σ ^ 2 = siGrowthRateSq N2 (siF2 f Uy) (siS2 f Uz) l m)) ∧
    ((∃ σ l m : ℝ, 0 < σ ∧ (l, m) ≠ (0, 0) ∧ ∀ t y z : ℝ,
        siOperator N2 (siF2 f Uy) (siS2 f Uz) (siPlaneWave σ l m) t y z = 0) ↔
      f * siErtelPV f Uy Uz N2 < 0) ∧
    IsGreatest
      {s : ℝ | ∃ l m : ℝ, (l, m) ≠ (0, 0) ∧
        s = siGrowthRateSq N2 (siF2 f Uy) (siS2 f Uz) l m}
      (siSigmaMaxSq N2 (siF2 f Uy) (siS2 f Uz)) ∧
    (∀ l m : ℝ, (l, m) ≠ (0, 0) →
      (siGrowthRateSq N2 (siF2 f Uy) (siS2 f Uz) l m =
          siSigmaMaxSq N2 (siF2 f Uy) (siS2 f Uz) ↔
        N2 * l - siS2 f Uz * m = siLambdaMin N2 (siF2 f Uy) (siS2 f Uz) * l ∧
        -siS2 f Uz * l + siF2 f Uy * m = siLambdaMin N2 (siF2 f Uy) (siS2 f Uz) * m)) ∧
    (∀ Λ : ℝ, Λ ≠ 0 → Uy = 0 → Uz = Λ →
      f * siErtelPV f Uy Uz N2 = f ^ 2 * N2 * (1 - 1 / (N2 / Λ ^ 2)) ∧
      (f * siErtelPV f Uy Uz N2 < 0 ↔ N2 / Λ ^ 2 < 1)) ∧
    (∀ Ri : ℝ, 0 < Ri → Ri < 1 →
      Tendsto
        (fun M : ℝ => Real.sqrt (siSigmaMaxSq M (f ^ 2) (-f * Real.sqrt (M / Ri))) /
          (|f| * Real.sqrt (1 / Ri - 1)))
        atTop (nhds 1))

end

end WantedExt.EarthScience.FrontogenesisSymmetricInstabilityWanted
