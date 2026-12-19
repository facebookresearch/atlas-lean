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
   symmetric modes exist exactly when $f q < 0$, with the maximal growth rate given by
   the smaller eigenvalue of the slantwise stability matrix.
-/

set_option autoImplicit false

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.FrontogenesisSymmetricInstabilityWanted

noncomputable section

/-! ## Hoskins–Bretherton frontogenesis -/

-- Horizontal partial derivative $\partial_X \Psi(X, Z)$, in the first argument at fixed $Z$.
private def partialX (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  deriv (fun X' => Ψ X' Z) X

-- Second horizontal partial derivative $\partial_X^2 \Psi(X, Z)$.
private def partialXX (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  deriv (fun X' => deriv (fun X'' => Ψ X'' Z) X') X

-- Second vertical partial derivative $\partial_Z^2 \Psi(X, Z)$, used at interior heights.
private def partialZZ (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  deriv (fun Z' => deriv (fun Z'' => Ψ X Z'') Z') Z

-- Vertical derivative $\partial_Z \Psi(X, Z)$ within the closed slab $0 \le Z \le H$, so it is
-- one-sided on the lids $Z = 0$ and $Z = H$.
private def partialZSlab (H : ℝ) (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  derivWithin (fun Z' => Ψ X Z') (Icc 0 H) Z

-- Time slice $(X, Z) \mapsto \Phi(X, Z, T)$ of a function of $(X, Z, T)$.
private def timeSlice (Φ : ℝ → ℝ → ℝ → ℝ) (T : ℝ) : ℝ → ℝ → ℝ :=
  fun X Z => Φ X Z T

-- Hoskins–Bretherton Neumann problem on the strip $\mathbb{R} \times [0, H]$: $\Psi$ is $C^2$ on
-- the closed strip, $\partial_X^2 \Psi + (f^2 / N^2)\, \partial_Z^2 \Psi = f^2$ for $0 < Z < H$,
-- $\partial_Z \Psi = b_0$ on $Z = 0$, $\partial_Z \Psi = b_H$ on $Z = H$, and
-- $\partial_X \Psi \to 0$ as $|X| \to \infty$ uniformly in $Z \in [0, H]$.
private def IsSGNeumannSolution (f N2 H : ℝ) (b0 bH : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Ψ p.1 p.2) (univ ×ˢ Icc 0 H) ∧
  (∀ X : ℝ, ∀ Z ∈ Ioo 0 H, partialXX Ψ X Z + f ^ 2 / N2 * partialZZ Ψ X Z = f ^ 2) ∧
  (∀ X : ℝ, partialZSlab H Ψ X 0 = b0 X) ∧
  (∀ X : ℝ, partialZSlab H Ψ X H = bH X) ∧
  (∀ ε > 0, ∃ R : ℝ, ∀ X : ℝ, R ≤ |X| → ∀ Z ∈ Icc 0 H, |partialX Ψ X Z| ≤ ε)

-- Lower-lid data $b(X, 0, T) = \beta_0(X e^{\alpha T})$.
private def hbLowerLid (α : ℝ) (β0 : ℝ → ℝ) (T X : ℝ) : ℝ :=
  β0 (X * Real.exp (α * T))

-- Upper-lid data $b(X, H, T) = N^2 H + \beta_H(X e^{\alpha T})$.
private def hbUpperLid (α N2 H : ℝ) (βH : ℝ → ℝ) (T X : ℝ) : ℝ :=
  N2 * H + βH (X * Real.exp (α * T))

-- Jacobian $J = 1 - f^{-2} \partial_X^2 \Phi$ of the map from geostrophic to physical position.
private def hbJacobian (f : ℝ) (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  1 - partialXX Ψ X Z / f ^ 2

-- Physical cross-front position $x = X - f^{-2} \partial_X \Phi$.
private def hbPhysicalPosition (f : ℝ) (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  X - partialX Ψ X Z / f ^ 2

/-- **Hoskins–Bretherton semigeostrophic frontogenesis.**
Let $f, H, \alpha, q_0 > 0$ and $N^2 = q_0 / f$. Let $\beta_0, \beta_H : \mathbb{R} \to \mathbb{R}$
be $C^\infty$, with every derivative of order $n \ge 1$ bounded on $\mathbb{R}$, with the same
limits $\beta_+$ at $+\infty$ and $\beta_-$ at $-\infty$, where $\beta_+ \ne \beta_-$, with
$\beta_0 - \beta_+$ and $\beta_H - \beta_+$ integrable on $[0, \infty)$, $\beta_0 - \beta_-$ and
$\beta_H - \beta_-$ integrable on $(-\infty, 0]$, and $\int (\beta_H - \beta_0)\, dX = 0$.
For $T \ge 0$ let $b_0(X, T) = \beta_0(X e^{\alpha T})$ and
$b_H(X, T) = N^2 H + \beta_H(X e^{\alpha T})$. Call $\Psi : \mathbb{R}^2 \to \mathbb{R}$ a
solution of the Neumann problem at time $T$ if $\Psi$ is $C^2$ on the closed strip
$S = \mathbb{R} \times [0, H]$, $\partial_X^2 \Psi + (f^2 / N^2)\, \partial_Z^2 \Psi = f^2$ for
$0 < Z < H$, its one-sided derivatives in $Z$ within $[0, H]$ satisfy
$\partial_Z \Psi(X, 0) = b_0(X, T)$ and $\partial_Z \Psi(X, H) = b_H(X, T)$ for every $X$, and
$\partial_X \Psi(X, Z) \to 0$ as $|X| \to \infty$ uniformly in $Z \in [0, H]$. Then there is a
function $\Phi(X, Z, T)$, $C^n$ for every $n$ on $\mathbb{R} \times [0, H] \times [0, \infty)$,
such that, with $\Phi_T = \Phi(\cdot, \cdot, T)$, $J_T = 1 - f^{-2} \partial_X^2 \Phi_T$ and
$x_T = X - f^{-2} \partial_X \Phi_T$:
1. For every $T \ge 0$, $\Phi_T$ solves the Neumann problem at time $T$, and every solution
   $\Psi$ of it equals $\Phi_T + C$ on $S$ for some constant $C$.
2. For every $T \ge 0$: $J_T(X, Z) \to 1$ as $|X| \to \infty$ for each $Z \in [0, H]$;
   $\partial_X^2 J_T + (f^2 / N^2)\, \partial_Z^2 J_T = 0$ for $0 < Z < H$; and for every
   $(X, Z) \in S$ there is $X'$ with $\min(J_T(X', 0), J_T(X', H)) \le J_T(X, Z)$.
3. If $J_0 > 0$ on $S$, then there is $T^* > 0$ such that: for $0 \le T < T^*$, $J_T > 0$ on
   $S$ and, for each $Z \in [0, H]$, $X \mapsto x_T(X, Z)$ is strictly increasing and onto
   $\mathbb{R}$; $J_{T^*}(X_0, Z_0) = 0$ for some $X_0$ and some $Z_0 \in \{0, H\}$; the values
   $f (1 / J_T(X, Z) - 1)$ over $0 \le T < T^*$, $X \in \mathbb{R}$ and $Z \in \{0, H\}$ are
   unbounded above; and the set of all values $|\partial_X b_0(X, T)| / J_T(X, 0)$ and
   $|\partial_X b_H(X, T)| / J_T(X, H)$ over $0 \le T < T^*$ and $X \in \mathbb{R}$ is unbounded
   above.

Sources:
- B. J. Hoskins and F. P. Bretherton, Atmospheric frontogenesis models: mathematical formulation and
  solution, *Journal of the Atmospheric Sciences* 29 (1972), no. 1, pp. 11-37,
  https://doi.org/10.1175/1520-0469(1972)029<0011:afmmfa>2.0.co;2, at the abstract and the section
  on the horizontal deformation-field model of a Boussinesq, uniform-potential-vorticity fluid,
  which gives the geostrophic coordinates and the exact solution of the Neumann problem, for
  item 1, the Jacobian of the map back to physical space, for item 2, and the finite-time surface
  discontinuity, for item 3. The source does not prove the uniqueness up to a constant in item 1
  (not read; unverified). -/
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

-- Gradient $\nabla g(X) = (\partial_1 g(X), \partial_2 g(X), \partial_3 g(X))$ on $\mathbb{R}^3$,
-- obtained by applying the Fréchet derivative to the coordinate vectors.
private def grad3 (g : (Fin 3 → ℝ) → ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ g X (Pi.single i 1)

-- Dual semigeostrophic velocity $w(X) = J(X - \nabla P^*(X))$ with
-- $J(a_1, a_2, a_3) = (-a_2, a_1, 0)$; with coordinates indexed from $0$,
-- $w = (-(X_1 - \partial_1 P^*), X_0 - \partial_0 P^*, 0)$.
private def sgDualVelocity (Pstar : (Fin 3 → ℝ) → ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(X 1 - grad3 Pstar X 1), X 0 - grad3 Pstar X 0, 0]

/-- **Benamou–Brenier–Cullen optimal-transport formulation.**
Let $\Omega \subseteq \mathbb{R}^3$ be a bounded open set of Lebesgue measure $1$, let $p > 1$,
and let $\nu_0 \ge 0$ be a measurable, compactly supported function in $L^p(\mathbb{R}^3)$ with
$\int \nu_0 = 1$. For $g : \mathbb{R}^3 \to \mathbb{R}$ let $\nabla g(X)$ have components
$\partial_i g(X) = Dg(X)\, e_i$, where $Dg(X)$ is the Fréchet derivative, taken as $0$ where $g$
is not differentiable. For $P : \mathbb{R}^3 \to \mathbb{R}$ let
$w_P(X) = J(X - \nabla P(X))$ with $J(a_1, a_2, a_3) = (-a_2, a_1, 0)$. Then for every
$T > 0$ there are functions $\nu_t(X)$, jointly measurable in $(t, X)$ and equal to $\nu_0$ at
$t = 0$, functions $P_t^*$ and constants $R, C$ such that, with $w_t = w_{P_t^*}$:
1. For every $t \in [0, T]$: $\nu_t \ge 0$; $\nu_t(X) = 0$ whenever $\max_i |X_i| > R$;
   $\nu_t \in L^p$ with $\|\nu_t\|_{L^p} \le C$; $P_t^*$ is convex on $\mathbb{R}^3$;
   $\int g(\nabla P_t^*(X))\, \nu_t(X)\, dX = \int_\Omega g$ for every bounded continuous $g$;
   $\nabla P_t^*(X) \in \overline{\Omega}$ for almost every $X$ with $\nu_t(X) > 0$; and
   $\int w_t \cdot \nabla \varphi\, dX = 0$ for every compactly supported $C^1$ function
   $\varphi$ on $\mathbb{R}^3$.
2. For every compactly supported $C^1$ function $\varphi(t, X)$ on
   $\mathbb{R} \times \mathbb{R}^3$ with $\varphi(t, X) = 0$ for $t \ge T$, the sum of
   $\int_0^T \int \nu_t(X) (\partial_t \varphi + w_t \cdot \nabla_X \varphi)\, dX\, dt$ and
   $\int \nu_0(X)\, \varphi(0, X)\, dX$ is $0$.

Sources:
- M. J. P. Cullen and R. J. Purser, An extended Lagrangian theory of semi-geostrophic frontogenesis,
  *Journal of the Atmospheric Sciences* 41 (1984), no. 9, pp. 1477-1497,
  https://doi.org/10.1175/1520-0469(1984)041<1477:aeltos>2.0.co;2, at the sections that set up the
  three-dimensional geostrophic-coordinate formulation and the convexity condition on the modified
  pressure, for the preamble and item 1 (not read; unverified).
- J.-D. Benamou and Y. Brenier, Weak existence for the semigeostrophic equations formulated as a
  coupled Monge–Ampère/transport problem, *SIAM Journal on Applied Mathematics* 58 (1998), no. 5,
  pp. 1450-1461, https://doi.org/10.1137/s0036139995294111, at the abstract, the section deriving
  the coupled Monge–Ampère/transport formulation, and the main existence theorem for compactly
  supported $L^p$ initial densities with $p>1$, for items 1 and 2 (not read; unverified). -/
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

-- Inertial frequency squared $F^2 = f (f - \partial_y U)$.
private def siF2 (f Uy : ℝ) : ℝ := f * (f - Uy)

-- Baroclinicity $S^2 = -f \partial_z U$.
private def siS2 (f Uz : ℝ) : ℝ := -f * Uz

-- Potential vorticity of the basic state, $q = (f - \partial_y U) N^2 - f (\partial_z U)^2$.
private def siErtelPV (f Uy Uz N2 : ℝ) : ℝ := (f - Uy) * N2 + Uz * (-f * Uz)

-- Plane-wave growth rate squared
-- $\sigma^2(l, m) = -(N^2 l^2 - 2 S^2 l m + F^2 m^2) / (l^2 + m^2)$.
private def siGrowthRateSq (N2 F2 S2 l m : ℝ) : ℝ :=
  -(N2 * l ^ 2 - 2 * S2 * l * m + F2 * m ^ 2) / (l ^ 2 + m ^ 2)

-- Smaller eigenvalue of the matrix with rows $(N^2, -S^2)$ and $(-S^2, F^2)$,
-- $\lambda_{\min} = (N^2 + F^2)/2 - \sqrt{((N^2 - F^2)/2)^2 + S^4}$.
private def siLambdaMin (N2 F2 S2 : ℝ) : ℝ :=
  (N2 + F2) / 2 - Real.sqrt (((N2 - F2) / 2) ^ 2 + S2 ^ 2)

-- Maximal growth rate squared $\sigma_{\max}^2 = \sqrt{((N^2 - F^2)/2)^2 + S^4} - (N^2 + F^2)/2$.
private def siSigmaMaxSq (N2 F2 S2 : ℝ) : ℝ :=
  Real.sqrt (((N2 - F2) / 2) ^ 2 + S2 ^ 2) - (N2 + F2) / 2

-- Symmetric plane wave $\psi(t, y, z) = e^{\sigma t} \cos(l y + m z)$.
private def siPlaneWave (σ l m : ℝ) (t y z : ℝ) : ℝ :=
  Real.exp (σ * t) * Real.cos (l * y + m * z)

-- Second meridional derivative $\partial_y^2 \psi(t, y, z)$.
private def siDyy (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun y' => deriv (fun y'' => ψ t y'' z) y') y

-- Second vertical derivative $\partial_z^2 \psi(t, y, z)$.
private def siDzz (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun z' => deriv (fun z'' => ψ t y z'') z') z

-- Mixed derivative $\partial_y \partial_z \psi(t, y, z)$.
private def siDyz (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun y' => deriv (fun z' => ψ t y' z') z) y

-- Linearized symmetric-disturbance operator
-- $\partial_t^2 (\psi_{yy} + \psi_{zz}) + N^2 \psi_{yy} - 2 S^2 \psi_{yz} + F^2 \psi_{zz}$.
private def siOperator (N2 F2 S2 : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun t' => deriv (fun t'' => siDyy ψ t'' y z + siDzz ψ t'' y z) t') t +
    N2 * siDyy ψ t y z - 2 * S2 * siDyz ψ t y z + F2 * siDzz ψ t y z

/-- **Stone–Hoskins symmetric instability criterion.**
Let $f \ne 0$, $N^2 > 0$ and $U_y, U_z \in \mathbb{R}$, and let $F^2 = f (f - U_y)$,
$S^2 = -f U_z$ and $q = (f - U_y) N^2 - f U_z^2$. For $(l, m) \ne (0, 0)$ let
$\sigma^2(l, m) = -(N^2 l^2 - 2 S^2 l m + F^2 m^2) / (l^2 + m^2)$. Let $\mathsf{M}$ be the matrix
with rows $(N^2, -S^2)$ and $(-S^2, F^2)$, let
$\lambda_{\min} = (N^2 + F^2)/2 - \sqrt{((N^2 - F^2)/2)^2 + S^4}$ and let
$\sigma_{\max}^2 = \sqrt{((N^2 - F^2)/2)^2 + S^4} - (N^2 + F^2)/2$. For a function
$\psi(t, y, z)$, with subscripts denoting partial derivatives, let $\mathcal{L}\psi$ be
$\partial_t^2 (\psi_{yy} + \psi_{zz}) + N^2 \psi_{yy} - 2 S^2 \psi_{yz} + F^2 \psi_{zz}$, and for
$\sigma, l, m \in \mathbb{R}$ let $\psi_{\sigma, l, m}(t, y, z) = e^{\sigma t} \cos(l y + m z)$.
Then:
1. $f q = F^2 N^2 - S^4$.
2. For every $\sigma$ and $(l, m) \ne (0, 0)$, $\mathcal{L}\psi_{\sigma, l, m} = 0$ everywhere
   iff $\sigma^2 = \sigma^2(l, m)$.
3. There are $\sigma > 0$ and $(l, m) \ne (0, 0)$ with $\mathcal{L}\psi_{\sigma, l, m} = 0$
   everywhere iff $f q < 0$.
4. $\sigma_{\max}^2$ is the greatest value of $\sigma^2(l, m)$ over $(l, m) \ne (0, 0)$, and for
   $(l, m) \ne (0, 0)$, $\sigma^2(l, m) = \sigma_{\max}^2$ iff
   $\mathsf{M} (l, m)^{\mathsf{T}} = \lambda_{\min} (l, m)^{\mathsf{T}}$.
5. If $U_y = 0$ and $U_z = \Lambda \ne 0$, then, with $\mathrm{Ri} = N^2 / \Lambda^2$,
   $f q = f^2 N^2 (1 - \mathrm{Ri}^{-1})$, and $f q < 0$ iff $\mathrm{Ri} < 1$.
6. For every $\mathrm{Ri} \in (0, 1)$, let $s(n)$ be $\sigma_{\max}^2$ computed with $n$ in place
   of $N^2$, $F^2 = f^2$ and $S^2 = -f \sqrt{n / \mathrm{Ri}}$. Then
   $\sqrt{s(n)} / (|f| (\mathrm{Ri}^{-1} - 1)^{1/2}) \to 1$ as $n \to \infty$.

Sources:
- P. H. Stone, On non-geostrophic baroclinic stability, *Journal of the Atmospheric Sciences* 23
  (1966), no. 4, pp. 390-400, https://doi.org/10.1175/1520-0469(1966)023<0390:ongbs>2.0.co;2, at the
  abstract (baroclinic modes dominate for $\mathrm{Ri}>0.95$, symmetric modes for
  $1/4<\mathrm{Ri}<0.95$, Kelvin–Helmholtz modes for $\mathrm{Ri}<1/4$) and the section on symmetric
  perturbations of the non-geostrophic Eady model, for the growth rate $\sigma^2(l, m)$ and
  item 2, the instability criterion $\mathrm{Ri}<1$ of the uniform-shear case, for item 5, and
  the growth rate of the symmetric modes in that case, for item 6 (not read; unverified).
- B. J. Hoskins, The role of potential vorticity in symmetric stability and instability, *Quarterly
  Journal of the Royal Meteorological Society* 100 (1974), no. 425, pp. 480-482,
  https://doi.org/10.1002/qj.49710042520, at pp. 480-481, the statement of the symmetric instability
  criterion as $fq<0$, for the definition of $q$ and items 1 and 3. Neither source proves item 4,
  the maximal growth rate as the smaller eigenvalue of $\mathsf{M}$ with its eigenvector
  condition (not read; unverified). -/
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
