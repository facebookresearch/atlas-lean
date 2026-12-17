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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mean-field dynamos and rotating convection

Formal target statements for five results on turbulent, rotating, electrically conducting
fluids:

1. The Steenbeck–Krause–Rädler mean-field alpha effect and the alpha-squared dynamo.
2. Taylor's constraint for magnetostrophic dynamos.
3. Busse's columnar convection onset in a rapidly rotating sphere.
4. Chandrasekhar's onset theorems for rotating and hydromagnetic convection.
5. The Howard–Busse and Doering–Constantin Nusselt-number upper bound.

Space is modeled as `Fin 3 → ℝ`, with Euclidean quantities written out through
coordinates. Linear normal modes are complex fields `ℝ³ → ℂ` or `ℝ³ → ℂ³`; derivatives are
real Fréchet derivatives, so the same operators act on real and complex fields.
-/

set_option autoImplicit false

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.MeanFieldDynamosRotatingConvectionWanted

noncomputable section

-- Euclidean space. Points and vectors of $\mathbb{R}^3$, represented as coordinate triples $(x_0,
-- x_1, x_2)$ of real numbers.
private abbrev R3 : Type := Fin 3 → ℝ

-- Euclidean squared length. $|x|^2 = x_0^2 + x_1^2 + x_2^2$.
private def normSq (x : R3) : ℝ := ∑ i : Fin 3, x i ^ 2

-- Euclidean length. $|x| = \sqrt{x_0^2 + x_1^2 + x_2^2}$.
private def eNorm (x : R3) : ℝ := Real.sqrt (normSq x)

-- Bilinear dot product. $u \cdot v = u_0 v_0 + u_1 v_1 + u_2 v_2$ (no complex conjugation).
private def dotK {K : Type*} [CommRing K] (u v : Fin 3 → K) : K := ∑ i : Fin 3, u i * v i

-- Cross product. $u \times v = (u_1 v_2 - u_2 v_1, u_2 v_0 - u_0 v_2, u_0 v_1 - u_1 v_0)$.
private def cross {K : Type*} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

-- Partial derivative. $\partial_j f(x) = Df(x)\, e_j$ along the $j$-th coordinate vector $e_j$
-- (componentwise for vector-valued $f$).
private def pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) (j : Fin 3) (x : R3) : E :=
  fderiv ℝ f x (Pi.single j (1 : ℝ))

-- Gradient. $\nabla f(x) = (\partial_0 f(x), \partial_1 f(x), \partial_2 f(x))$.
private def gradK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) (x : R3) : Fin 3 → E := fun j => pd f j x

-- Divergence. $\nabla \cdot F(x) = \partial_0 F_0 + \partial_1 F_1 + \partial_2 F_2$.
private def divK {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (F : R3 → Fin 3 → K) (x : R3) : K := ∑ i : Fin 3, pd F i x i

-- Curl. $\nabla \times F = (G_0, G_1, G_2)$ with $G_0 = \partial_1 F_2 - \partial_2 F_1$, $G_1 =
-- \partial_2 F_0 - \partial_0 F_2$ and $G_2 = \partial_0 F_1 - \partial_1 F_0$.
private def curlK {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (F : R3 → Fin 3 → K) (x : R3) : Fin 3 → K :=
  ![pd F 1 x 2 - pd F 2 x 1, pd F 2 x 0 - pd F 0 x 2, pd F 0 x 1 - pd F 1 x 0]

-- Laplacian. $\nabla^2 F(x) = \sum_j \partial_j \partial_j F(x)$ (componentwise for vector fields).
private def lap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : R3 → E) (x : R3) : E :=
  ∑ j : Fin 3, pd (fun y => pd F j y) j x

-- Open Euclidean ball. $\{x : |x| < a\}$.
private def ballE (a : ℝ) : Set R3 := {x | normSq x < a ^ 2}

-- Closed Euclidean ball. $\{x : |x| \le a\}$.
private def closedBallE (a : ℝ) : Set R3 := {x | normSq x ≤ a ^ 2}

/-! ### Steenbeck–Krause–Rädler -/

-- First-order-smoothing mean electromotive force. The mean EMF at $(x, t)$ in the perfectly
-- conducting limit. With $b'(x, t) = \int_0^\infty \nabla \times (u'(\cdot, t - \tau) \times
-- \bar{B})(x)\, d\tau$ (the solution of $\partial_t b' = \nabla \times (u' \times \bar{B})$ once
-- $\nabla \times (u' \times b' - \langle u' \times b' \rangle)$ is dropped), the expectation is
-- taken inside the $\tau$-integral: $\mathcal{E}(x, t) = \int_0^\infty \mathbb{E}[c(\tau)]\, d\tau$
-- with $c(\tau) = u'(x, t) \times \nabla \times (u'(\cdot, t - \tau) \times \bar{B})(x)$.
private def fosaEMF {Ωs : Type*} [MeasurableSpace Ωs] (P : Measure Ωs) (u : Ωs → ℝ → R3 → R3)
    (Bbar : R3 → R3) (t : ℝ) (x : R3) : R3 :=
  ∫ τ in Ioi (0 : ℝ),
    ∫ ω, cross (u ω t x) (curlK (fun y => cross (u ω (t - τ) y) (Bbar y)) x) ∂P

-- Alpha coefficient. $\alpha = -\frac{1}{3} \int_0^\infty \mathbb{E}[u'(x, t) \cdot \omega'(x, t -
-- \tau)]\, d\tau$, where $\omega' = \nabla \times u'$.
private def alphaCoef {Ωs : Type*} [MeasurableSpace Ωs] (P : Measure Ωs) (u : Ωs → ℝ → R3 → R3)
    (t : ℝ) (x : R3) : ℝ :=
  -(1 / 3 : ℝ) * ∫ τ in Ioi (0 : ℝ), ∫ ω, dotK (u ω t x) (curlK (u ω (t - τ)) x) ∂P

-- Turbulent diffusivity. $\beta = \frac{1}{3} \int_0^\infty \mathbb{E}[u'(x, t) \cdot u'(x, t -
-- \tau)]\, d\tau$.
private def betaCoef {Ωs : Type*} [MeasurableSpace Ωs] (P : Measure Ωs) (u : Ωs → ℝ → R3 → R3)
    (t : ℝ) (x : R3) : ℝ :=
  (1 / 3 : ℝ) * ∫ τ in Ioi (0 : ℝ), ∫ ω, dotK (u ω t x) (u ω (t - τ) x) ∂P

-- Affine mean field. Slowly varying mean field, taken to first order in the scale separation: the
-- affine field $\bar{B}(x) = B_0 + G x$.
private def affineField (B₀ : R3) (G : Matrix (Fin 3) (Fin 3) ℝ) (x : R3) : R3 :=
  B₀ + G.mulVec x

-- Real helical Fourier mode. $\bar{B}(x, t) = \mathrm{Re}[\hat{B} e^{i k \cdot x + p t}]$ with real
-- growth rate $p$.
private def helicalMode (Bh : Fin 3 → ℂ) (k : R3) (p t : ℝ) (x : R3) : R3 :=
  fun j => (Bh j * Complex.exp (Complex.I * ((dotK k x : ℝ) : ℂ) + ((p * t : ℝ) : ℂ))).re

-- Alpha-squared growth rate. $p = |\alpha| k - \eta_T k^2$ of a helical mode of wavenumber $k$.
private def alphaSquaredGrowth (α ηT k : ℝ) : ℝ := |α| * k - ηT * k ^ 2

/-- **Steenbeck–Krause–Rädler mean-field alpha-effect dynamo theorem.**
Let $u'$ be a zero-mean random velocity field on a probability space, smooth and
incompressible pathwise, statistically homogeneous and stationary (its law is invariant
under space-time translations), isotropic (law invariant under proper rotations
$u \mapsto R\, u(\cdot, R^{\mathsf{T}} \cdot)$, $R^{\mathsf{T}} R = 1$, $\det R = 1$) but not
mirror-symmetric (law not invariant under parity $u \mapsto -u(\cdot, -\cdot)$), with
square-integrable values and gradients and correlations integrable in the time lag. Then:
1. Under first-order smoothing in the perfectly conducting limit, for every affine mean field
   $\bar{B}(x) = B_0 + G x$ with $\operatorname{tr} G = 0$ and every $(x, t)$, the mean EMF
   $\mathcal{E}(x, t) = \int_0^\infty \mathbb{E}\bigl[u'(x, t) \times \nabla \times
   (u'(\cdot, t - \tau) \times \bar{B})(x)\bigr]\, d\tau$ equals
   $\alpha \bar{B}(x) - \beta \nabla \times \bar{B}(x)$ with
   $\alpha = -\frac{1}{3} \int_0^\infty \mathbb{E}[u'(x,t) \cdot \omega'(x,t-\tau)]\, d\tau$,
   where $\omega' = \nabla \times u'$, and
   $\beta = \frac{1}{3} \int_0^\infty \mathbb{E}[u'(x,t) \cdot u'(x,t-\tau)]\, d\tau$.
2. $\alpha$ and $\beta$ are constants (independent of $x$ and $t$).
3. For constant $\alpha$, $\beta$ and solenoidal $\bar{B}$, the field
   $\nabla \times (\alpha \bar{B} - \beta \nabla \times \bar{B})$ equals
   $\alpha \nabla \times \bar{B} + \beta \nabla^2 \bar{B}$, so with $\eta_T = \eta + \beta$ the
   mean induction equation $\partial_t \bar{B} = \nabla \times \mathcal{E} + \eta \nabla^2 \bar{B}$
   becomes $\partial_t \bar{B} = \alpha \nabla \times \bar{B} + \eta_T \nabla^2 \bar{B}$,
   $\nabla \cdot \bar{B} = 0$.
4. (alpha-squared dynamo) For $\alpha \ne 0$, $\eta_T > 0$ and
   $k \in \mathbb{R}^3 \setminus \{0\}$, there are nonzero $\hat{B} \in \mathbb{C}^3$ with
   $i k \times \hat{B} = \operatorname{sgn}(\alpha) |k| \hat{B}$; every such helical mode
   $\mathrm{Re}[\hat{B} e^{i k \cdot x + p t}]$ with $p = |\alpha| |k| - \eta_T |k|^2$ is an
   exact solution, and $p > 0$ whenever $0 < |k| < |\alpha| / \eta_T$.

The conclusions do not use the hypothesis that the law is not mirror-symmetric; it only ensures
that $\alpha$ can be nonzero.

Sources:
- Steenbeck, M., Krause, F. and Rädler, K.-H. (1966). Berechnung der mittleren
  Lorentz-Feldstärke für ein elektrisch leitendes Medium in turbulenter, durch Coriolis-Kräfte
  beeinflußter Bewegung. *Zeitschrift für Naturforschung A* 21(4), pp. 369-376,
  https://doi.org/10.1515/zna-1966-0401 (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge
  University Press, Ch. 7, §7.5 "First-order smoothing" (pp. 195-196) and §7.10 "Lagrangian
  approach to the weak diffusion limit" (pp. 206-209), and Ch. 9, §9.2 "Free modes of the
  α²-dynamo" (pp. 233-236), https://doi.org/10.1017/9781107588691 (not read; unverified). -/
public theorem_wanted steenbeck_krause_radler_mean_field_alpha
    {Ωs : Type*} [MeasurableSpace Ωs] (P : Measure Ωs) [IsProbabilityMeasure P]
    (u : Ωs → ℝ → R3 → R3)
    (hsmooth : ∀ ω, ∀ n : ℕ, ContDiff ℝ n (fun q : ℝ × R3 => u ω q.1 q.2))
    (hmeas : ∀ t x, Measurable (fun ω => u ω t x))
    (hdiv : ∀ ω t x, divK (u ω t) x = 0)
    (hmean : ∀ t x, ∫ ω, u ω t x ∂P = 0)
    (hhom : ∀ (h : R3) (s : ℝ),
      P.map (fun ω => u ω) = P.map (fun ω => fun t x => u ω (t + s) (x + h)))
    (hiso : ∀ R : Matrix (Fin 3) (Fin 3) ℝ, R.transpose * R = 1 → R.det = 1 →
      P.map (fun ω => u ω) =
        P.map (fun ω => fun t x => R.mulVec (u ω t (R.transpose.mulVec x))))
    (hnotMirror : P.map (fun ω => u ω) ≠ P.map (fun ω => fun t x => -(u ω t (-x))))
    (hsq : ∀ (t s : ℝ) (x y : R3) (i j : Fin 3),
      Integrable (fun ω => u ω t x i * u ω s y j) P)
    (hsqd : ∀ (t s : ℝ) (x y : R3) (i j l : Fin 3),
      Integrable (fun ω => u ω t x i * pd (u ω s) l y j) P)
    (hcorr : ∀ (t : ℝ) (x : R3) (i j : Fin 3),
      IntegrableOn (fun τ => ∫ ω, u ω t x i * u ω (t - τ) x j ∂P) (Ioi 0) ∧
      ∀ l : Fin 3,
        IntegrableOn (fun τ => ∫ ω, u ω t x i * pd (u ω (t - τ)) l x j ∂P) (Ioi 0)) :
    (∀ (B₀ : R3) (G : Matrix (Fin 3) (Fin 3) ℝ), G 0 0 + G 1 1 + G 2 2 = 0 →
      ∀ (t : ℝ) (x : R3),
        fosaEMF P u (affineField B₀ G) t x =
          alphaCoef P u t x • affineField B₀ G x -
            betaCoef P u t x • curlK (affineField B₀ G) x) ∧
    (∀ (t s : ℝ) (x y : R3),
      alphaCoef P u t x = alphaCoef P u s y ∧ betaCoef P u t x = betaCoef P u s y) ∧
    (∀ (α β : ℝ) (B : R3 → R3), (∀ n : ℕ, ContDiff ℝ n B) → (∀ x, divK B x = 0) →
      ∀ x, curlK (fun y => α • B y - β • curlK B y) x = α • curlK B x + β • lap B x) ∧
    (∀ α ηT : ℝ, α ≠ 0 → 0 < ηT → ∀ k : R3, k ≠ 0 →
      (∃ Bh : Fin 3 → ℂ, Bh ≠ 0 ∧
        cross (fun j => Complex.I * (k j : ℂ)) Bh = ((|α| / α * eNorm k : ℝ) : ℂ) • Bh) ∧
      (∀ Bh : Fin 3 → ℂ,
        cross (fun j => Complex.I * (k j : ℂ)) Bh = ((|α| / α * eNorm k : ℝ) : ℂ) • Bh →
        ∀ (t : ℝ) (x : R3),
          deriv (fun s => helicalMode Bh k (alphaSquaredGrowth α ηT (eNorm k)) s x) t =
            α • curlK (helicalMode Bh k (alphaSquaredGrowth α ηT (eNorm k)) t) x +
              ηT • lap (helicalMode Bh k (alphaSquaredGrowth α ηT (eNorm k)) t) x ∧
          divK (helicalMode Bh k (alphaSquaredGrowth α ηT (eNorm k)) t) x = 0) ∧
      (eNorm k < |α| / ηT → 0 < alphaSquaredGrowth α ηT (eNorm k)))

/-! ### Taylor's constraint -/

-- Cylindrical point. The point $(s \cos\varphi, s \sin\varphi, z)$ with cylindrical coordinates
-- $(s, \varphi, z)$.
private def cylPoint (s φ z : ℝ) : R3 := ![s * Real.cos φ, s * Real.sin φ, z]

-- Azimuthal component. $v_\varphi = -v_0 \sin\varphi + v_1 \cos\varphi$ of $v$ at azimuth
-- $\varphi$.
private def azimuthal (v : R3) (φ : ℝ) : ℝ := -(Real.sin φ * v 0) + Real.cos φ * v 1

-- Geostrophic cylinder integral. Integral of the azimuthal component of $F$ over the geostrophic
-- cylinder $C(s) = \{s' = s,\ 0 \le \varphi < 2\pi,\ |z| < \sqrt{a^2 - s^2}\}$ with area element
-- $dS = s\, d\varphi\, dz$.
private def geostrophicCylinderIntegral (a s : ℝ) (F : R3 → R3) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ∫ z in (-Real.sqrt (a ^ 2 - s ^ 2))..(Real.sqrt (a ^ 2 - s ^ 2)),
      azimuthal (F (cylPoint s φ z)) φ * s

-- Lorentz force density. $J \times B$ with current $J = \mu_0^{-1} \nabla \times B$.
private def lorentzForce (μ₀ : ℝ) (B : R3 → R3) (x : R3) : R3 :=
  cross (μ₀⁻¹ • curlK B x) (B x)

/-- **Taylor's constraint for magnetostrophic dynamos.**
A Boussinesq conducting fluid of uniform reference density $\rho_0 > 0$ fills $|x| < a$,
rotating with angular velocity $\Omega \hat{z}$. Let $u$, $B$, the reduced pressure $p$ and
buoyancy $\Theta$ be smooth on $|x| \le a$ at every time, with $\nabla \cdot u = 0$ in the ball
and $u \cdot n = 0$ on $|x| = a$; let $J = \mu_0^{-1} \nabla \times B$ and gravity be central,
$g = -g(r) \hat{r}$. If the magnetostrophic balance
$2 \rho_0 \Omega \hat{z} \times u = -\nabla p + J \times B + \rho_0 \Theta g(r) \hat{r}$ holds in
the ball (away from the origin, where $\hat{r}$ is undefined), then
$\int_{C(s)} (J \times B)_\varphi \, dS = 0$ for every $0 < s < a$ and every time, where
$C(s) = \{(s \cos\varphi, s \sin\varphi, z) : 0 \le \varphi < 2\pi,\ |z| < \sqrt{a^2 - s^2}\}$ is
the geostrophic cylinder, $dS = s\, d\varphi\, dz$, and $(J \times B)_\varphi$ is the azimuthal
component $-\sin\varphi\, (J \times B)_x + \cos\varphi\, (J \times B)_y$ at
$(s \cos\varphi, s \sin\varphi, z)$.

Sources:
- Taylor, J. B. (1963). The magneto-hydrodynamics of a rotating fluid and the earth's dynamo
  problem. *Proceedings of the Royal Society of London A* 274(1357), pp. 274-283,
  https://doi.org/10.1098/rspa.1963.0130 (not read; unverified).
- Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*, 1st edition.
  Cambridge University Press, Ch. 6, §6.6.1 "The Taylor Theorem", pp. 285-286 (not read;
  unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge
  University Press, Ch. 13, §13.6.1 "Necessary condition for a steady solution U(x)", pp.
  384-385, https://doi.org/10.1017/9781107588691 (not read; unverified). -/
public theorem_wanted taylor_constraint_geostrophic_dynamos
    (a ρ₀ Ω μ₀ : ℝ) (g : ℝ → ℝ) (u B : ℝ → R3 → R3) (p Θ : ℝ → R3 → ℝ)
    (ha : 0 < a) (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀)
    (hu : ∀ (t : ℝ) (n : ℕ), ContDiffOn ℝ n (u t) (closedBallE a))
    (hB : ∀ (t : ℝ) (n : ℕ), ContDiffOn ℝ n (B t) (closedBallE a))
    (hp : ∀ (t : ℝ) (n : ℕ), ContDiffOn ℝ n (p t) (closedBallE a))
    (hΘ : ∀ (t : ℝ) (n : ℕ), ContDiffOn ℝ n (Θ t) (closedBallE a))
    (hdiv : ∀ t, ∀ x ∈ ballE a, divK (u t) x = 0)
    (htan : ∀ t x, normSq x = a ^ 2 → dotK (u t x) x = 0)
    (hbal : ∀ t, ∀ x ∈ ballE a, x ≠ 0 →
      (2 * ρ₀) • cross ![0, 0, Ω] (u t x) =
        -gradK (p t) x + lorentzForce μ₀ (B t) x +
          (ρ₀ * Θ t x * g (eNorm x) / eNorm x) • x) :
    ∀ t, ∀ s ∈ Ioo 0 a, geostrophicCylinderIntegral a s (lorentzForce μ₀ (B t)) = 0

/-! ### Busse's columnar convection -/

-- Rotation about the vertical axis. Rotation by angle $\alpha$ about the $z$-axis acting on points
-- of $\mathbb{R}^3$.
private def rotZ (α : ℝ) (x : R3) : R3 :=
  ![Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1, x 2]

-- Complex rotation about the vertical axis. Rotation by angle $\alpha$ about the $z$-axis acting on
-- complex vectors in $\mathbb{C}^3$.
private def rotZC (α : ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(Real.cos α : ℂ) * v 0 - (Real.sin α : ℂ) * v 1,
    (Real.sin α : ℂ) * v 0 + (Real.cos α : ℂ) * v 1, v 2]

-- Azimuthal phase factor. $e^{i m \alpha}$.
private def azPhase (m : ℤ) (α : ℝ) : ℂ := Complex.exp (Complex.I * (((m : ℝ) * α : ℝ) : ℂ))

-- Complexification of a point. A real point $x \in \mathbb{R}^3$ viewed as a complex vector in
-- $\mathbb{C}^3$.
private def toC3 (x : R3) : Fin 3 → ℂ := fun i => (x i : ℂ)

-- Vertical unit vector. The unit vector $\hat{z}$ in $\mathbb{C}^3$.
private def ezC : Fin 3 → ℂ := ![0, 0, 1]

-- Tangential traction. $S x - (x \cdot S x)\, x$ for a velocity field $U$ at a point $x$ of the
-- unit sphere, with strain $S_{ij} = (\partial_j U_i + \partial_i U_j)/2$; it vanishes on a
-- stress-free boundary.
private def tangentialTraction (U : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  let Sx : Fin 3 → ℂ := fun i => ∑ j : Fin 3, (1 / 2 : ℂ) * (pd U j x i + pd U i x j) * (x j : ℂ)
  Sx - dotK (toC3 x) Sx • toC3 x

-- Busse marginal mode. Marginal normal mode of rotating internally heated convection in the unit
-- sphere, in units of length $r_o$ and time $r_o^2 / \nu$ (temperature scaled by $\beta r_o^2$):
-- smooth fields $(U, \Theta, P) \propto e^{i m \varphi}$ (that is, $F(R_\alpha x) = e^{i m \alpha}
-- R_\alpha F(x)$) with nonzero temperature perturbation $\Theta$ and growth rate $\sigma = i
-- \omega$ ($\mathrm{Re}\, \sigma = 0$) solving, in $|x| < 1$, $\sigma U + (2/E)\, \hat{z} \times U
-- = -\nabla P + \nabla^2 U + (\mathrm{Ra}/\mathrm{Pr})\, \Theta x$, $\nabla \cdot U = 0$, $\sigma
-- \Theta - x \cdot U = \mathrm{Pr}^{-1} \nabla^2 \Theta$ (the linearization about $T_0 = -\beta
-- r^2/2$ with gravity $-g_0 (r/r_o) \hat{r}$), and on $|x| = 1$ the impermeable isothermal
-- conditions $x \cdot U = 0$, $\Theta = 0$ together with no-slip $U = 0$ (in the no-slip case) or
-- zero tangential traction (in the stress-free case).
private def IsBusseMarginalMode (noSlip : Bool) (E Pr Ra : ℝ) (m : ℤ) (ω : ℝ) : Prop :=
  ∃ (U : R3 → Fin 3 → ℂ) (Θ Pp : R3 → ℂ),
    (∀ n : ℕ, ContDiff ℝ n U) ∧ (∀ n : ℕ, ContDiff ℝ n Θ) ∧ (∀ n : ℕ, ContDiff ℝ n Pp) ∧
    (∃ x ∈ ballE 1, Θ x ≠ 0) ∧
    (∀ (α : ℝ) (x : R3), U (rotZ α x) = azPhase m α • rotZC α (U x) ∧
      Θ (rotZ α x) = azPhase m α * Θ x ∧ Pp (rotZ α x) = azPhase m α * Pp x) ∧
    (∀ x ∈ ballE 1,
      ((ω : ℂ) * Complex.I) • U x + ((2 / E : ℝ) : ℂ) • cross ezC (U x) =
        -gradK Pp x + lap U x + ((Ra / Pr : ℝ) : ℂ) • (Θ x • toC3 x) ∧
      divK U x = 0 ∧
      (ω : ℂ) * Complex.I * Θ x - dotK (toC3 x) (U x) = ((1 / Pr : ℝ) : ℂ) * lap Θ x) ∧
    (∀ x : R3, normSq x = 1 →
      dotK (toC3 x) (U x) = 0 ∧ Θ x = 0 ∧
      (noSlip = true → U x = 0) ∧ (noSlip = false → tangentialTraction U x = 0))

-- Busse critical Rayleigh number. $\mathrm{Ra}_c(E, \mathrm{Pr})$, the smallest positive
-- $\mathrm{Ra}$ at which some normal mode $e^{i m \varphi + \sigma t}$ has $\mathrm{Re}\, \sigma =
-- 0$.
private def busseCriticalRayleigh (noSlip : Bool) (E Pr : ℝ) : ℝ :=
  sInf {Ra : ℝ | 0 < Ra ∧ ∃ (m : ℤ) (ω : ℝ), IsBusseMarginalMode noSlip E Pr Ra m ω}

/-- **Busse's columnar convection onset in a rapidly rotating sphere.**
For a Boussinesq fluid in $r < r_o$ rotating with $\Omega \hat{z}$, gravity
$-g_0 (r/r_o) \hat{r}$, uniform internal heating ($T_0 = -\beta r^2/2$, $\beta > 0$),
impermeable isothermal boundary, either no-slip or stress-free, with $E = \nu/(\Omega r_o^2)$,
$\mathrm{Pr} = \nu/\kappa$, $\mathrm{Ra} = \alpha \beta g_0 r_o^5/(\nu \kappa)$, work in units of
length $r_o$, time $r_o^2/\nu$ and temperature $\beta r_o^2$. A marginal mode with azimuthal
wavenumber $m \in \mathbb{Z}$ and frequency $\omega \in \mathbb{R}$ at $\mathrm{Ra}$ consists of
smooth complex fields $U : \mathbb{R}^3 \to \mathbb{C}^3$ and
$\Theta, P : \mathbb{R}^3 \to \mathbb{C}$ with $U(R_\alpha x) = e^{i m \alpha} R_\alpha U(x)$,
$\Theta(R_\alpha x) = e^{i m \alpha} \Theta(x)$ and $P(R_\alpha x) = e^{i m \alpha} P(x)$ for all
$x$ and all rotations $R_\alpha$ about $\hat{z}$, with $\Theta \ne 0$ somewhere in $|x| < 1$,
which, with $\sigma = i \omega$, solve
$\sigma U + (2/E)\, \hat{z} \times U
= -\nabla P + \nabla^2 U + (\mathrm{Ra}/\mathrm{Pr})\, \Theta x$,
$\nabla \cdot U = 0$ and $\sigma \Theta - x \cdot U = \mathrm{Pr}^{-1} \nabla^2 \Theta$ in
$|x| < 1$, with $x \cdot U = 0$, $\Theta = 0$ and either $U = 0$ (no-slip) or zero tangential
traction $S x - (x \cdot S x)\, x = 0$, $S_{ij} = (\partial_i U_j + \partial_j U_i)/2$
(stress-free) on $|x| = 1$; here $x \cdot U = \sum_i x_i U_i$ (no complex conjugation). Let
$\mathrm{Ra}_c(E)$ be the infimum of the $\mathrm{Ra} > 0$ that have a marginal mode. At fixed
$\mathrm{Pr} > 0$ there are positive constants $C_R(\mathrm{Pr})$, $C_m(\mathrm{Pr})$,
$C_\omega(\mathrm{Pr})$ such that, as $E \to 0^+$: for all small $E$ some marginal mode exists at
$\mathrm{Ra}_c(E)$; $\mathrm{Ra}_c E^{4/3} \to C_R$; and for every choice of marginal modes
$(m_c(E), \omega_c(E))$ at $\mathrm{Ra}_c(E)$ for all small $E$, $|m_c| E^{1/3} \to C_m$,
$|\omega_c| E^{2/3} \to C_\omega$, and $m_c \omega_c < 0$ for all small $E$, so the critical
mode drifts prograde (phase speed $-\omega_c/m_c > 0$). The $E^{-1/3}$ azimuthal wavenumber is
the $E^{1/3} r_o$ column width.

Sources:
- Busse, F. H. (1970). Thermal instabilities in rapidly rotating systems. *Journal of Fluid
  Mechanics* 44(3), pp. 441-460, https://doi.org/10.1017/s0022112070001921 (not read;
  unverified).
- Jones, C. A., Soward, A. M. and Mussa, A. I. (2000). The onset of thermal convection in a
  rapidly rotating sphere. *Journal of Fluid Mechanics* 405, pp. 157-179,
  https://doi.org/10.1017/s0022112099007235 (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge
  University Press, Ch. 13, §13.2 "Onset of thermal convection in a rotating spherical shell"
  (§13.2.1 "The Roberts–Busse localised asymptotic theory for small E" and §13.2.2 "The
  Soward–Jones global theory for the onset of spherical convection"), pp. 357-363,
  https://doi.org/10.1017/9781107588691 (not read; unverified). -/
public theorem_wanted busse_columnar_rotating_sphere_convection
    (noSlip : Bool) (Pr : ℝ) (hPr : 0 < Pr) :
    ∃ CR Cm Cω : ℝ, 0 < CR ∧ 0 < Cm ∧ 0 < Cω ∧
      (∀ᶠ E in nhdsWithin 0 (Ioi 0), ∃ (m : ℤ) (ω : ℝ),
        IsBusseMarginalMode noSlip E Pr (busseCriticalRayleigh noSlip E Pr) m ω) ∧
      Tendsto (fun E => busseCriticalRayleigh noSlip E Pr * E ^ ((4 : ℝ) / 3))
        (nhdsWithin 0 (Ioi 0)) (nhds CR) ∧
      ∀ (mc : ℝ → ℤ) (ωc : ℝ → ℝ),
        (∀ᶠ E in nhdsWithin 0 (Ioi 0),
          IsBusseMarginalMode noSlip E Pr (busseCriticalRayleigh noSlip E Pr) (mc E) (ωc E)) →
        Tendsto (fun E => |((mc E : ℤ) : ℝ)| * E ^ ((1 : ℝ) / 3))
          (nhdsWithin 0 (Ioi 0)) (nhds Cm) ∧
        Tendsto (fun E => |ωc E| * E ^ ((2 : ℝ) / 3)) (nhdsWithin 0 (Ioi 0)) (nhds Cω) ∧
        (∀ᶠ E in nhdsWithin 0 (Ioi 0), ((mc E : ℤ) : ℝ) * ωc E < 0)

/-! ### Chandrasekhar's onset theorems -/

-- Horizontal layer mode. The normal mode $F(z)\, e^{i(k_x x + k_y y)}$ on the layer.
private def layerMode {E : Type*} [AddCommGroup E] [Module ℂ E] (F : ℝ → E) (kx ky : ℝ)
    (x : R3) : E :=
  Complex.exp (Complex.I * ((kx * x 0 + ky * x 1 : ℝ) : ℂ)) • F (x 2)

-- Stationary rotating normal mode. A mode of horizontal wavenumber $a$, in units of depth $d$,
-- velocity $\kappa/d$ and temperature $\Delta T$: smooth nonzero profiles with $\mathrm{Ta}^{1/2}
-- \hat{z} \times u = -\nabla p + \nabla^2 u + \mathrm{Ra}\, \theta \hat{z}$, $\nabla \cdot u = 0$,
-- $\nabla^2 \theta + w = 0$ in $0 < z < 1$, and stress-free isothermal boundaries $w = \partial_z
-- u_x = \partial_z u_y = \theta = 0$ at $z = 0, 1$.
private def RotatingStationaryMode (Ta a Ra : ℝ) : Prop :=
  ∃ kx ky : ℝ, kx ^ 2 + ky ^ 2 = a ^ 2 ∧
  ∃ (Uh : ℝ → Fin 3 → ℂ) (Th Ph : ℝ → ℂ),
    (∀ n : ℕ, ContDiff ℝ n Uh) ∧ (∀ n : ℕ, ContDiff ℝ n Th) ∧ (∀ n : ℕ, ContDiff ℝ n Ph) ∧
    (∃ z ∈ Ioo (0 : ℝ) 1, Uh z ≠ 0 ∨ Th z ≠ 0) ∧
    (∀ x : R3, x 2 ∈ Ioo (0 : ℝ) 1 →
      ((Real.sqrt Ta : ℝ) : ℂ) • cross ezC (layerMode Uh kx ky x) =
        -gradK (layerMode Ph kx ky) x + lap (layerMode Uh kx ky) x +
          (Ra : ℂ) • (layerMode Th kx ky x • ezC) ∧
      divK (layerMode Uh kx ky) x = 0 ∧
      lap (layerMode Th kx ky) x + layerMode Uh kx ky x 2 = 0) ∧
    (∀ z : ℝ, z = 0 ∨ z = 1 →
      Uh z 2 = 0 ∧ deriv (fun w => Uh w 0) z = 0 ∧ deriv (fun w => Uh w 1) z = 0 ∧
      Th z = 0)

-- Stationary hydromagnetic normal mode. A mode of horizontal wavenumber $a$ (field perturbation
-- scaled by $B_0 \kappa/\eta$): smooth profiles with nonzero vertical velocity and $0 = -\nabla p +
-- \nabla^2 u + \mathrm{Ra}\, \theta \hat{z} + Q \partial_z b$, $\nabla^2 b + \partial_z u = 0$,
-- $\nabla \cdot u = \nabla \cdot b = 0$, $\nabla^2 \theta + w = 0$ in $0 < z < 1$; stress-free
-- isothermal boundaries and the idealized condition $\partial_z b_z = 0$ at $z = 0, 1$.
private def HydromagneticStationaryMode (Q a Ra : ℝ) : Prop :=
  ∃ kx ky : ℝ, kx ^ 2 + ky ^ 2 = a ^ 2 ∧
  ∃ (Uh Bh : ℝ → Fin 3 → ℂ) (Th Ph : ℝ → ℂ),
    (∀ n : ℕ, ContDiff ℝ n Uh) ∧ (∀ n : ℕ, ContDiff ℝ n Bh) ∧
    (∀ n : ℕ, ContDiff ℝ n Th) ∧ (∀ n : ℕ, ContDiff ℝ n Ph) ∧
    (∃ z ∈ Ioo (0 : ℝ) 1, Uh z 2 ≠ 0) ∧
    (∀ x : R3, x 2 ∈ Ioo (0 : ℝ) 1 →
      -gradK (layerMode Ph kx ky) x + lap (layerMode Uh kx ky) x +
          (Ra : ℂ) • (layerMode Th kx ky x • ezC) +
          (Q : ℂ) • pd (layerMode Bh kx ky) 2 x = 0 ∧
      lap (layerMode Bh kx ky) x + pd (layerMode Uh kx ky) 2 x = 0 ∧
      divK (layerMode Uh kx ky) x = 0 ∧ divK (layerMode Bh kx ky) x = 0 ∧
      lap (layerMode Th kx ky) x + layerMode Uh kx ky x 2 = 0) ∧
    (∀ z : ℝ, z = 0 ∨ z = 1 →
      Uh z 2 = 0 ∧ deriv (fun w => Uh w 0) z = 0 ∧ deriv (fun w => Uh w 1) z = 0 ∧
      Th z = 0 ∧ deriv (fun w => Bh w 2) z = 0)

-- Rotating marginal curve. $\mathrm{Ra}(a) = ((\pi^2 + a^2)^3 + \pi^2 \mathrm{Ta}) / a^2$.
private def rotatingMarginal (Ta a : ℝ) : ℝ :=
  ((Real.pi ^ 2 + a ^ 2) ^ 3 + Real.pi ^ 2 * Ta) / a ^ 2

-- Hydromagnetic marginal curve. $\mathrm{Ra}(a) = (\pi^2 + a^2)((\pi^2 + a^2)^2 + \pi^2 Q) / a^2$.
private def hydromagneticMarginal (Q a : ℝ) : ℝ :=
  (Real.pi ^ 2 + a ^ 2) * ((Real.pi ^ 2 + a ^ 2) ^ 2 + Real.pi ^ 2 * Q) / a ^ 2

-- Rotating critical Rayleigh number. $\mathrm{Ra}_c(\mathrm{Ta}) = \inf_{a > 0} \mathrm{Ra}(a)$.
private def rotatingCritical (Ta : ℝ) : ℝ := sInf (rotatingMarginal Ta '' Ioi 0)

-- Hydromagnetic critical Rayleigh number. $\mathrm{Ra}_c(Q) = \inf_{a > 0} \mathrm{Ra}(a)$.
private def hydromagneticCritical (Q : ℝ) : ℝ := sInf (hydromagneticMarginal Q '' Ioi 0)

/-- **Chandrasekhar's onset theorems for rotating and hydromagnetic convection.**
For a horizontally unbounded Boussinesq layer $0 < z < 1$ heated from below, in units of depth
$d$, velocity $\kappa/d$ and temperature $\Delta T$, let
$\mathrm{Ra} = g \alpha \Delta T d^3/(\nu \kappa)$, $\mathrm{Ta} = 4 \Omega^2 d^4/\nu^2$ and
$Q = B_0^2 d^2/(\mu_0 \rho \nu \eta)$. A stationary mode of wavenumber $a > 0$ is a normal
mode, each field of the form $f(z)\, e^{i(k_x x + k_y y)}$ with $k_x^2 + k_y^2 = a^2$ and a
smooth complex profile $f$; write $u = (u_x, u_y, w)$. In the rotating case it consists of
$(u, \theta, p)$ with $(u, \theta) \ne 0$ at some $0 < z < 1$, solving
$\mathrm{Ta}^{1/2} \hat{z} \times u = -\nabla p + \nabla^2 u + \mathrm{Ra}\, \theta \hat{z}$,
$\nabla \cdot u = 0$ and $\nabla^2 \theta + w = 0$ in $0 < z < 1$,
with the stress-free isothermal conditions $w = \partial_z u_x = \partial_z u_y = \theta = 0$ at
$z = 0, 1$. In the magnetic case it consists of $(u, b, \theta, p)$, with the field perturbation
$b$ scaled by $B_0 \kappa/\eta$ and $w \ne 0$ at some $0 < z < 1$, solving
$0 = -\nabla p + \nabla^2 u + \mathrm{Ra}\, \theta \hat{z} + Q\, \partial_z b$,
$\nabla^2 b + \partial_z u = 0$, $\nabla \cdot u = \nabla \cdot b = 0$ and
$\nabla^2 \theta + w = 0$ in $0 < z < 1$, with the same wall conditions and $\partial_z b_z = 0$
at $z = 0, 1$. Only stationary modes are considered (exchange of stabilities). Then:
1. Rotation ($\mathrm{Ta} \ge 0$): for each wavenumber $a > 0$, the least $\mathrm{Ra}$ with a
   stationary mode is $\mathrm{Ra}(a) = ((\pi^2 + a^2)^3 + \pi^2 \mathrm{Ta})/a^2$;
   $\mathrm{Ra}_c = \min_{a>0} \mathrm{Ra}(a)$ is attained,
   $\mathrm{Ra}_c \sim 3 (\pi^2/2)^{2/3} \mathrm{Ta}^{2/3}$, and every choice of minimizer
   $a_c(\mathrm{Ta})$ has $a_c \sim (\pi^2 \mathrm{Ta} / 2)^{1/6}$ as $\mathrm{Ta} \to \infty$.
2. Vertical field ($Q \ge 0$): the least such $\mathrm{Ra}$ is
   $\mathrm{Ra}(a) = (\pi^2 + a^2)((\pi^2 + a^2)^2 + \pi^2 Q)/a^2$; $\mathrm{Ra}_c$ is attained,
   $\mathrm{Ra}_c / (\pi^2 Q) \to 1$, and every choice of minimizer $a_c(Q)$ has
   $a_c \sim (\pi^4 Q / 2)^{1/6}$ as $Q \to \infty$.
3. $\mathrm{Ta} = Q = 0$ gives $\mathrm{Ra}_c = 27 \pi^4 / 4$.

Sources:
- Chandrasekhar, S. (1961). *Hydrodynamic and Hydromagnetic Stability*, 1st edition. Clarendon
  Press, Oxford, Ch. III (Bénard convection in a rotating layer; large-Taylor-number onset on
  p. 97) and Ch. IV (Bénard convection in a vertical magnetic field) (not read; unverified). -/
public theorem_wanted chandrasekhar_rotating_hydromagnetic_convection :
    (∀ Ta : ℝ, 0 ≤ Ta → ∀ a : ℝ, 0 < a →
      IsLeast {Ra : ℝ | RotatingStationaryMode Ta a Ra} (rotatingMarginal Ta a)) ∧
    (∀ Q : ℝ, 0 ≤ Q → ∀ a : ℝ, 0 < a →
      IsLeast {Ra : ℝ | HydromagneticStationaryMode Q a Ra} (hydromagneticMarginal Q a)) ∧
    (∀ Ta : ℝ, 0 ≤ Ta → IsLeast (rotatingMarginal Ta '' Ioi 0) (rotatingCritical Ta)) ∧
    (∀ Q : ℝ, 0 ≤ Q → IsLeast (hydromagneticMarginal Q '' Ioi 0) (hydromagneticCritical Q)) ∧
    rotatingCritical 0 = 27 * Real.pi ^ 4 / 4 ∧
    hydromagneticCritical 0 = 27 * Real.pi ^ 4 / 4 ∧
    Tendsto (fun Ta => rotatingCritical Ta /
        (3 * (Real.pi ^ 2 / 2) ^ ((2 : ℝ) / 3) * Ta ^ ((2 : ℝ) / 3))) atTop (nhds 1) ∧
    (∀ ac : ℝ → ℝ, (∀ Ta : ℝ, 0 ≤ Ta →
        0 < ac Ta ∧ rotatingMarginal Ta (ac Ta) = rotatingCritical Ta) →
      Tendsto (fun Ta => ac Ta / (Real.pi ^ 2 * Ta / 2) ^ ((1 : ℝ) / 6)) atTop (nhds 1)) ∧
    Tendsto (fun Q => hydromagneticCritical Q / (Real.pi ^ 2 * Q)) atTop (nhds 1) ∧
    (∀ ac : ℝ → ℝ, (∀ Q : ℝ, 0 ≤ Q →
        0 < ac Q ∧ hydromagneticMarginal Q (ac Q) = hydromagneticCritical Q) →
      Tendsto (fun Q => ac Q / (Real.pi ^ 4 * Q / 2) ^ ((1 : ℝ) / 6)) atTop (nhds 1))

/-! ### Nusselt-number upper bound -/

-- Periodicity cell. $\mathcal{D} = [0, L_x] \times [0, L_y] \times [0, 1]$.
private def periodicCell (Lx Ly : ℝ) : Set R3 :=
  {x | x 0 ∈ Icc 0 Lx ∧ x 1 ∈ Icc 0 Ly ∧ x 2 ∈ Icc (0 : ℝ) 1}

-- Horizontally periodic slab. $\mathbb{R}^2 \times [0, 1]$.
private def slab : Set R3 := {x | x 2 ∈ Icc (0 : ℝ) 1}

-- Volume average. $\langle f \rangle = (L_x L_y)^{-1} \int_{\mathcal{D}} f$.
private def cellAverage (Lx Ly : ℝ) (f : R3 → ℝ) : ℝ :=
  (Lx * Ly)⁻¹ * ∫ x in periodicCell Lx Ly, f x

-- Nusselt number. $\mathrm{Nu} = 1 + \limsup_{\tau \to \infty} \tau^{-1} \int_0^\tau \langle w T
-- \rangle \, dt$.
private def nusselt (Lx Ly : ℝ) (u : ℝ → R3 → R3) (T : ℝ → R3 → ℝ) : ℝ :=
  1 + limsup
    (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ, cellAverage Lx Ly (fun x => u t x 2 * T t x))
    atTop

-- Vertical unit vector. The unit vector $\hat{z}$.
private def ez : R3 := ![0, 0, 1]

/-- **Howard–Busse and Doering–Constantin Nusselt-number upper bound.**
For nondimensional Boussinesq convection in the slab $\mathbb{R}^2 \times [0, 1]$, let $(u, p, T)$
be smooth on $[0, \infty) \times \mathbb{R}^2 \times [0, 1]$, periodic in $x$ and $y$ with periods
$L_x, L_y > 0$, and governed for $t > 0$ and $0 < z < 1$ by
$\mathrm{Pr}^{-1} (\partial_t u + u \cdot \nabla u) + \nabla p
= \nabla^2 u + \mathrm{Ra}\, T \hat{z}$,
$\nabla \cdot u = 0$ and $\partial_t T + u \cdot \nabla T = \nabla^2 T$, with $u = 0$ at
$z = 0, 1$, $T = 1$ at $z = 0$, $T = 0$ at $z = 1$. There is an absolute constant $c$
(independent of $\mathrm{Pr} > 0$, $L_x$, $L_y$ and the solution) with
$\mathrm{Nu} \le c\, \mathrm{Ra}^{1/2}$ for every $\mathrm{Ra} \ge 1$, where
$\mathrm{Nu} = 1 + \limsup_{\tau \to \infty} \tau^{-1} \int_0^\tau \langle w T \rangle \, dt$,
$w = u_z$, and $\langle f \rangle = (L_x L_y)^{-1} \int_{[0, L_x] \times [0, L_y] \times [0, 1]} f$
is the average over the cell. By Lean's convention this $\limsup$ is $0$ when the time averages
are unbounded, which can only weaken the target.

Sources:
- Howard, L. N. (1963). Heat transport by turbulent convection. *Journal of Fluid Mechanics*
  17(3), pp. 405-432, https://doi.org/10.1017/s0022112063001427, credited for the bound through
  Goluskin (2016), Ch. 2 (not read; unverified).
- Busse, F. H. (1969). On Howard's upper bound for heat transport by turbulent convection.
  *Journal of Fluid Mechanics* 37(3), pp. 457-477, https://doi.org/10.1017/s0022112069000668,
  credited for the bound through Goluskin (2016), Ch. 2 (not read; unverified).
- Doering, C. R. and Constantin, P. (1996). Variational bounds on energy dissipation in
  incompressible flows. III. Convection. *Physical Review E* 53(6), pp. 5957-5981,
  https://doi.org/10.1103/physreve.53.5957, credited for the bound through Goluskin (2016),
  Ch. 2 (not read; unverified).
- Goluskin, D. (2016). *Internally Heated Convection and Rayleigh–Bénard Convection*. Springer
  International Publishing, Ch. 2 "Stabilities and Bounds", pp. 27-48,
  https://doi.org/10.1007/978-3-319-23941-5 (not read; unverified). -/
public theorem_wanted howard_busse_constantin_doering_nusselt_bound :
    ∃ c : ℝ, ∀ (Pr Lx Ly Ra : ℝ) (u : ℝ → R3 → R3) (p T : ℝ → R3 → ℝ),
      0 < Pr → 0 < Lx → 0 < Ly → 1 ≤ Ra →
      (∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × R3 => u q.1 q.2) (Ici 0 ×ˢ slab)) →
      (∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × R3 => p q.1 q.2) (Ici 0 ×ˢ slab)) →
      (∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × R3 => T q.1 q.2) (Ici 0 ×ˢ slab)) →
      (∀ t x, u t (x + Pi.single 0 Lx) = u t x ∧ u t (x + Pi.single 1 Ly) = u t x ∧
        p t (x + Pi.single 0 Lx) = p t x ∧ p t (x + Pi.single 1 Ly) = p t x ∧
        T t (x + Pi.single 0 Lx) = T t x ∧ T t (x + Pi.single 1 Ly) = T t x) →
      (∀ t > (0 : ℝ), ∀ x : R3, x 2 ∈ Ioo (0 : ℝ) 1 →
        Pr⁻¹ • (deriv (fun s => u s x) t + ∑ j : Fin 3, u t x j • pd (u t) j x) +
            gradK (p t) x = lap (u t) x + (Ra * T t x) • ez ∧
        divK (u t) x = 0 ∧
        deriv (fun s => T s x) t + dotK (u t x) (gradK (T t) x) = lap (T t) x) →
      (∀ t ≥ (0 : ℝ), ∀ x : R3, x 2 = 0 ∨ x 2 = 1 → u t x = 0) →
      (∀ t ≥ (0 : ℝ), ∀ x : R3, x 2 = 0 → T t x = 1) →
      (∀ t ≥ (0 : ℝ), ∀ x : R3, x 2 = 1 → T t x = 0) →
      nusselt Lx Ly u T ≤ c * Real.sqrt Ra

end

end WantedExt.EarthScience.MeanFieldDynamosRotatingConvectionWanted
