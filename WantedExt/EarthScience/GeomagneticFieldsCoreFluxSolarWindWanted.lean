/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Geomagnetic fields, core flux and the solar wind

Formal target statements for four results on representing, inverting and transporting
planetary magnetic fields:

1. The Mie–Elsasser poloidal–toroidal decomposition on spherical shells.
2. Backus's non-uniqueness theorem for geomagnetic scalar intensity.
3. The Roberts–Scott–Backus frozen-flux null-flux theorem.
4. Parker's transonic solar-wind critical-point theorem.

Space is modeled as `Fin 3 → ℝ`, with Euclidean quantities written out through
coordinates. Integrals over a sphere `|x| = r` use the spherical parametrization
`x = (r sin θ cos φ, r sin θ sin φ, r cos θ)` with area element `r² sin θ dθ dφ`.
-/

set_option autoImplicit false

open Filter Set

namespace WantedExt.EarthScience.GeomagneticFieldsCoreFluxSolarWindWanted

noncomputable section

-- Euclidean space. Points and vectors of $\mathbb{R}^3$, represented as coordinate triples $(x_0,
-- x_1, x_2)$ of real numbers.
private abbrev R3 : Type := Fin 3 → ℝ

-- Euclidean squared length. $|x|^2 = x_0^2 + x_1^2 + x_2^2$.
private def normSq (x : R3) : ℝ := ∑ i : Fin 3, x i ^ 2

-- Euclidean length. $|x| = \sqrt{x_0^2 + x_1^2 + x_2^2}$.
private def eNorm (x : R3) : ℝ := Real.sqrt (normSq x)

-- Euclidean dot product. $u \cdot v = u_0 v_0 + u_1 v_1 + u_2 v_2$.
private def dot (u v : R3) : ℝ := ∑ i : Fin 3, u i * v i

-- Cross product. $u \times v = (u_1 v_2 - u_2 v_1, u_2 v_0 - u_0 v_2, u_0 v_1 - u_1 v_0)$.
private def cross (u v : R3) : R3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

-- Partial derivative. $\partial_j f(x) = Df(x)\, e_j$ along the $j$-th coordinate vector $e_j$
-- (componentwise for vector-valued $f$).
private def pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) (j : Fin 3) (x : R3) : E :=
  fderiv ℝ f x (Pi.single j (1 : ℝ))

-- Gradient. $\nabla f(x) = (\partial_0 f(x), \partial_1 f(x), \partial_2 f(x))$.
private def grad (f : R3 → ℝ) (x : R3) : R3 := fun j => pd f j x

-- Divergence. $\nabla \cdot F(x) = \partial_0 F_0 + \partial_1 F_1 + \partial_2 F_2$.
private def div (F : R3 → R3) (x : R3) : ℝ := ∑ i : Fin 3, pd F i x i

-- Curl. $\nabla \times F = (G_0, G_1, G_2)$ with $G_0 = \partial_1 F_2 - \partial_2 F_1$, $G_1 =
-- \partial_2 F_0 - \partial_0 F_2$ and $G_2 = \partial_0 F_1 - \partial_1 F_0$.
private def curl (F : R3 → R3) (x : R3) : R3 :=
  ![pd F 1 x 2 - pd F 2 x 1, pd F 2 x 0 - pd F 0 x 2, pd F 0 x 1 - pd F 1 x 0]

-- Laplacian. $\nabla^2 f(x) = \sum_j \partial_j \partial_j f(x)$ of a scalar field.
private def lap (f : R3 → ℝ) (x : R3) : ℝ := ∑ j : Fin 3, pd (fun y => pd f j y) j x

-- Open Euclidean ball. $\{x : |x| < a\}$.
private def ballE (a : ℝ) : Set R3 := {x | normSq x < a ^ 2}

-- Closed Euclidean ball. $\{x : |x| \le a\}$.
private def closedBallE (a : ℝ) : Set R3 := {x | normSq x ≤ a ^ 2}

-- Open exterior. $\{x : |x| > a\}$.
private def extE (a : ℝ) : Set R3 := {x | a ^ 2 < normSq x}

-- Closed exterior. $\{x : |x| \ge a\}$.
private def extClosedE (a : ℝ) : Set R3 := {x | a ^ 2 ≤ normSq x}

-- Sphere. $S_a = \{x : |x| = a\}$.
private def sphereE (a : ℝ) : Set R3 := {x | normSq x = a ^ 2}

-- Spherical point. $(r \sin\theta \cos\varphi, r \sin\theta \sin\varphi, r \cos\theta)$.
private def sphPoint (r θ φ : ℝ) : R3 :=
  ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

-- Surface integral over a sphere. $\int_{S_r} f \, dS = \int_0^\pi \int_0^{2\pi} f\, r^2 \sin\theta
-- \, d\varphi \, d\theta$, with $f$ evaluated at the spherical point $x(r, \theta, \varphi)$.
private def sphereIntegral (r : ℝ) (f : R3 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    f (sphPoint r θ φ) * (r ^ 2 * Real.sin θ)

/-! ### Mie–Elsasser decomposition -/

-- Spherical shell. The shell $\{r_1 < |x| < r_2\}$ for $r_1 > 0$, or the ball $\{|x| < r_2\}$
-- (origin included) for $r_1 = 0$; the value $r_2 = \top$ encodes $r_2 = \infty$.
private def shellE (r₁ : ℝ) (r₂ : WithTop ℝ) : Set R3 :=
  {x | (r₁ = 0 ∨ r₁ < eNorm x) ∧ ((eNorm x : ℝ) : WithTop ℝ) < r₂}

-- Euler radial derivative. $D f(x) = x \cdot \nabla f(x) = r \partial_r f$.
private def eulerOp (f : R3 → ℝ) (x : R3) : ℝ := dot x (grad f x)

-- Angular Laplacian. $\mathcal{L}^2 f = -r^2 \nabla_H^2 f$, through the identity $r^2 \nabla^2 =
-- D^2 + D - \mathcal{L}^2$ with $D = r \partial_r$: $\mathcal{L}^2 f = D(D f) + D f - |x|^2
-- \nabla^2 f$; its eigenvalues on spherical harmonics of degree $l$ are $l (l + 1)$.
private def angularLaplacian (f : R3 → ℝ) (x : R3) : ℝ :=
  eulerOp (eulerOp f) x + eulerOp f x - normSq x * lap f x

-- Poloidal field. $\nabla \times \nabla \times (P x)$.
private def poloidal (P : R3 → ℝ) (x : R3) : R3 := curl (fun y => curl (fun z => P z • z) y) x

-- Toroidal field. $\nabla \times (T x)$.
private def toroidal (T : R3 → ℝ) (x : R3) : R3 := curl (fun y => T y • y) x

/-- **Mie–Elsasser poloidal–toroidal decomposition on spherical shells.**
Let $0 \le r_1 < r_2 \le \infty$ and $V$ the shell $r_1 < |x| < r_2$ (the ball $|x| < r_2$,
origin included, if $r_1 = 0$). Let $B \in C^\infty(V; \mathbb{R}^3)$ with $\nabla \cdot B = 0$
and, if $r_1 > 0$, zero flux $\int_{S_r} B \cdot \hat{r} \, dS = 0$ through every sphere
$r_1 < r < r_2$. Then there are $P, T \in C^\infty(V)$ with
$B = \nabla \times \nabla \times (P x) + \nabla \times (T x)$ and
$\int_{S_r} P = \int_{S_r} T = 0$ for each $r$; they satisfy $\mathcal{L}^2 P = x \cdot B$ and
$\mathcal{L}^2 T = x \cdot (\nabla \times B)$, where
$\mathcal{L}^2 f = D(Df) + Df - |x|^2 \nabla^2 f$ with $D = x \cdot \nabla$, that is
$\mathcal{L}^2 = -r^2 \nabla_H^2$; under the zero-mean normalization they are unique, and
without it they are unique up to adding functions of $r$ alone; the toroidal part is tangent to
the spheres and the poloidal part carries all of $x \cdot B$.

Sources:
- Mie, G. (1908). Beiträge zur Optik trüber Medien, speziell kolloidaler Metallösungen. *Annalen
  der Physik* 330(3), pp. 377-445, https://doi.org/10.1002/andp.19083300302, credited for the
  representation through Backus, Parker and Constable (1996), Ch. 5, §5.2 (not read;
  unverified).
- Elsasser, W. M. (1946). Induction effects in terrestrial magnetism. Part I. Theory. *Physical
  Review* 69(3-4), pp. 106-116, https://doi.org/10.1103/physrev.69.106 (not read; unverified).
- Backus, G. (1986). Poloidal and toroidal fields in geomagnetic field modeling. *Reviews of
  Geophysics* 24(1), pp. 75-109, https://doi.org/10.1029/rg024i001p00075 (not read; unverified).
- Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*, 1st edition.
  Cambridge University Press, Ch. 5, §5.2 "The Mie Representation of Vector Fields" (§5.2.1
  "Solenoidal Vector Fields" and §5.2.2 "Poloidal and Toroidal Fields"), pp. 173-182 (not read;
  unverified). -/
public theorem_wanted mie_elsasser_poloidal_toroidal_decomposition
    (r₁ : ℝ) (r₂ : WithTop ℝ) (B : R3 → R3) (hr₁ : 0 ≤ r₁) (hr : (r₁ : WithTop ℝ) < r₂)
    (hB : ∀ n : ℕ, ContDiffOn ℝ n B (shellE r₁ r₂))
    (hdiv : ∀ x ∈ shellE r₁ r₂, div B x = 0)
    (hflux : 0 < r₁ → ∀ r : ℝ, r₁ < r → (r : WithTop ℝ) < r₂ →
      sphereIntegral r (fun x => dot (B x) x / r) = 0) :
    ∃ P T : R3 → ℝ,
      (∀ n : ℕ, ContDiffOn ℝ n P (shellE r₁ r₂)) ∧
      (∀ n : ℕ, ContDiffOn ℝ n T (shellE r₁ r₂)) ∧
      (∀ x ∈ shellE r₁ r₂, B x = poloidal P x + toroidal T x) ∧
      (∀ r : ℝ, r₁ < r → (r : WithTop ℝ) < r₂ →
        sphereIntegral r P = 0 ∧ sphereIntegral r T = 0) ∧
      (∀ x ∈ shellE r₁ r₂,
        angularLaplacian P x = dot x (B x) ∧ angularLaplacian T x = dot x (curl B x)) ∧
      (∀ P' T' : R3 → ℝ,
        (∀ n : ℕ, ContDiffOn ℝ n P' (shellE r₁ r₂)) →
        (∀ n : ℕ, ContDiffOn ℝ n T' (shellE r₁ r₂)) →
        (∀ x ∈ shellE r₁ r₂, B x = poloidal P' x + toroidal T' x) →
        (∀ r : ℝ, r₁ < r → (r : WithTop ℝ) < r₂ →
          sphereIntegral r P' = 0 ∧ sphereIntegral r T' = 0) →
        ∀ x ∈ shellE r₁ r₂, P' x = P x ∧ T' x = T x) ∧
      (∀ P' T' : R3 → ℝ,
        (∀ n : ℕ, ContDiffOn ℝ n P' (shellE r₁ r₂)) →
        (∀ n : ℕ, ContDiffOn ℝ n T' (shellE r₁ r₂)) →
        (∀ x ∈ shellE r₁ r₂, B x = poloidal P' x + toroidal T' x) →
        ∃ f g : ℝ → ℝ, ∀ x ∈ shellE r₁ r₂,
          P' x = P x + f (eNorm x) ∧ T' x = T x + g (eNorm x)) ∧
      (∀ x ∈ shellE r₁ r₂,
        dot x (toroidal T x) = 0 ∧ dot x (poloidal P x) = dot x (B x))

/-! ### Backus's scalar-intensity non-uniqueness -/

-- Internal-source potential. $U$ is an internal-source potential outside the sphere $|x| = a$ with
-- no monopole: $U$ is $C^\infty$ and harmonic in $|x| > a$, $U = O(|x|^{-2})$ as $|x| \to \infty$,
-- and its gradient is continuous on $|x| \ge a$.
private def IsInternalPotential (a : ℝ) (U : R3 → ℝ) : Prop :=
  (∀ n : ℕ, ContDiffOn ℝ n U (extE a)) ∧
  (∀ x ∈ extE a, lap U x = 0) ∧
  (∃ C R : ℝ, ∀ x, R ≤ eNorm x → |U x| ≤ C / eNorm x ^ 2) ∧
  ContinuousOn (grad U) (extClosedE a)

-- Internal field space. Membership in $\mathcal{H}$: $B = -\nabla U$ on $|x| \ge a$ for an
-- internal-source potential $U$.
private def InInternalFieldSpace (a : ℝ) (B : R3 → R3) : Prop :=
  ∃ U : R3 → ℝ, IsInternalPotential a U ∧ ∀ x ∈ extClosedE a, B x = -grad U x

-- Legendre polynomial. Rodrigues' formula $P_n(x) = (2^n n!)^{-1} \frac{d^n}{dx^n} (x^2 - 1)^n$.
private def legendreP (n : ℕ) (x : ℝ) : ℝ :=
  (1 / (2 ^ n * (Nat.factorial n : ℝ))) * (deriv^[n] (fun y : ℝ => (y ^ 2 - 1) ^ n)) x

-- Associated Legendre function of order one. The unnormalized function $P_n^1(x) = (1 - x^2)^{1/2}
-- P_n'(x)$.
private def assocLegendre1 (n : ℕ) (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2) * deriv (legendreP n) x

-- Backus coefficients. Indexed by $k$ with odd degree $n = 2k + 1$: $c_1 = 1$ and $c_{n+2} =
-- -\frac{n (n + 2)(2n + 5)}{3 (n + 3)^2 (2n + 1)} c_n$.
private def backusCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    -(((2 * k + 1 : ℝ)) * ((2 * k + 1 : ℝ) + 2) * (2 * (2 * k + 1 : ℝ) + 5)) /
      (3 * ((2 * k + 1 : ℝ) + 3) ^ 2 * (2 * (2 * k + 1 : ℝ) + 1)) * backusCoeff k

-- Axial dipole potential. $U_M = a (a/r)^2 \cos\theta = a (a/r)^2 x_2 / r$.
private def axialDipolePotential (a : ℝ) (x : R3) : ℝ := a * (a / eNorm x) ^ 2 * (x 2 / eNorm x)

-- Backus series term. The $k$-th term $c_n (a/r)^{n+1} P_n^1(\cos\theta) \cos\varphi$, $n = 2k +
-- 1$, of Backus's series, with $\cos\theta = x_2 / r$ and $\cos\varphi = x_0 / \sqrt{x_0^2 +
-- x_1^2}$.
private def backusTerm (a : ℝ) (k : ℕ) (x : R3) : ℝ :=
  backusCoeff k * (a / eNorm x) ^ (2 * k + 2) * assocLegendre1 (2 * k + 1) (x 2 / eNorm x) *
    (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2))

-- Backus companion potential. $U_N = a \sum_{n \text{ odd}} c_n (a/r)^{n+1} P_n^1(\cos\theta)
-- \cos\varphi$.
private def backusCompanionPotential (a : ℝ) (x : R3) : ℝ := a * ∑' k : ℕ, backusTerm a k x

/-- **Backus's non-uniqueness theorem for geomagnetic scalar intensity.**
Let $a > 0$, $S = \{|x| = a\}$, and $\mathcal{H}$ the fields $B = -\nabla U$ of internal sources
with no monopole ($U$ harmonic in $|x| > a$, $U = O(|x|^{-2})$, $B$ continuous on $|x| \ge a$).
Then:
1. There are $B, B' \in \mathcal{H}$ with $B' \ne B$, $B' \ne -B$, but $|B| = |B'|$ on $S$.
2. If $M, N \in \mathcal{H}$ are nonzero with $M \cdot N = 0$ on $S$, then $B = M + N$,
   $B' = M - N$ is such a pair (by $|M \pm N|^2 = |M|^2 + |N|^2 \pm 2 M \cdot N$).
3. For the axial dipole $U_M = a (a/r)^2 \cos\theta$, the series
   $U_N = a \sum_{n \text{ odd}} c_n (a/r)^{n+1} P_n^1(\cos\theta) \cos\varphi$ with $c_1 = 1$,
   $c_{n+2} = -\frac{n(n+2)(2n+5)}{3(n+3)^2(2n+1)} c_n$ has $|c_{n+2}/c_n| \to 1/3$, converges
   for $r > a/\sqrt{3}$, is real-analytic on $|x| \ge a$, and gives a nonzero
   $N = -\nabla U_N \in \mathcal{H}$ with $M \cdot N = 0$ on $S$.

Sources:
- Backus, G. E. (1970). Non-uniqueness of the external geomagnetic field determined by surface
  intensity measurements. *Journal of Geophysical Research* 75(31), pp. 6339-6341,
  https://doi.org/10.1029/ja075i031p06339 (not read; unverified).
- Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*, 1st edition.
  Cambridge University Press, Ch. 4, §4.4.1 "Nonuniqueness of Fields Based on Total Field
  Observations", p. 138 (not read; unverified). -/
public theorem_wanted backus_scalar_intensity_nonuniqueness (a : ℝ) (ha : 0 < a) :
    (∃ B B' : R3 → R3, InInternalFieldSpace a B ∧ InInternalFieldSpace a B' ∧
      (∃ x ∈ extClosedE a, B' x ≠ B x) ∧ (∃ x ∈ extClosedE a, B' x ≠ -B x) ∧
      ∀ x ∈ sphereE a, normSq (B x) = normSq (B' x)) ∧
    (∀ M N : R3 → R3, InInternalFieldSpace a M → InInternalFieldSpace a N →
      (∃ x ∈ extClosedE a, M x ≠ 0) → (∃ x ∈ extClosedE a, N x ≠ 0) →
      (∀ x ∈ sphereE a, dot (M x) (N x) = 0) →
      InInternalFieldSpace a (fun x => M x + N x) ∧
      InInternalFieldSpace a (fun x => M x - N x) ∧
      (∃ x ∈ extClosedE a, M x - N x ≠ M x + N x) ∧
      (∃ x ∈ extClosedE a, M x - N x ≠ -(M x + N x)) ∧
      ∀ x ∈ sphereE a, normSq (M x + N x) = normSq (M x - N x)) ∧
    Tendsto (fun k => |backusCoeff (k + 1) / backusCoeff k|) atTop (nhds (1 / 3)) ∧
    (∀ x : R3, a ^ 2 / 3 < normSq x → Summable (fun k => backusTerm a k x)) ∧
    AnalyticOnNhd ℝ (backusCompanionPotential a) (extClosedE a) ∧
    IsInternalPotential a (axialDipolePotential a) ∧
    IsInternalPotential a (backusCompanionPotential a) ∧
    (∃ x ∈ sphereE a, grad (backusCompanionPotential a) x ≠ 0) ∧
    ∀ x ∈ sphereE a,
      dot (grad (axialDipolePotential a) x) (grad (backusCompanionPotential a) x) = 0

/-! ### Roberts–Scott–Backus null-flux theorem -/

-- Radial projection. $y \mapsto (c / |y|)\, y$ onto the sphere $|x| = c$.
private def radialProj (c : ℝ) (y : R3) : R3 := (c / eNorm y) • y

-- Surface divergence. $\nabla_H \cdot F$ on $|x| = c$ of a tangent field $F$, computed as the
-- divergence of its $0$-homogeneous radial extension $y \mapsto F(c y / |y|)$.
private def surfaceDiv (c : ℝ) (F : R3 → R3) (x : R3) : ℝ := div (fun y => F (radialProj c y)) x

-- Surface gradient. $\nabla_H f$ on $|x| = c$, the gradient of the radial extension of $f$.
private def surfaceGrad (c : ℝ) (f : R3 → ℝ) (x : R3) : R3 := grad (fun y => f (radialProj c y)) x

-- Relative boundary. The boundary of $A$ relative to the surface $S$: $\overline{A} \cap
-- \overline{S \setminus A}$.
private def relFrontier (S A : Set R3) : Set R3 := closure A ∩ closure (S \ A)

-- Radial field. $B_r = B \cdot x / c$ on the core–mantle boundary $|x| = c$.
private def radialField (c : ℝ) (B : ℝ → R3 → R3) (t : ℝ) (x : R3) : ℝ := dot (B t x) x / c

/-- **Roberts–Scott–Backus frozen-flux null-flux theorem.**
The core $|x| < c$ is a perfectly conducting fluid with smooth velocity $u$,
$u \cdot \hat{r} = 0$ on $S = \{|x| = c\}$; the field $B$ is smooth up to $S$ from inside and
satisfies $\partial_t B = \nabla \times (u \times B)$ in the core, and $B_r = B \cdot x / c$ on
$S$. Let $Y$ be the flow of $u_H = u|_S$ on $S$. Then:
1. $\partial_t B_r + \nabla_H \cdot (u_H B_r) = 0$ on $S$;
2. for a closed region $S_0 \subseteq S$ bounded by a curve on which $B_r = 0$ and
   $\nabla_H B_r \ne 0$, $S(t) = Y(S_0, t)$ is again bounded by a null-flux curve and
   $\int_{S(t)} B_r \, dS$ is constant;
3. if every zero of $B_r$ on $S$ is regular at all times, the flow carries the null-flux
   curves onto the null-flux curves (so their number and topology are invariant) and the
   total unsigned flux $\int_S |B_r| \, dS$ is constant.

Sources:
- Roberts, P. H. and Scott, S. (1965). On analysis of the secular variation. 1. A hydromagnetic
  constraint: theory. *Journal of Geomagnetism and Geoelectricity* 17(2), pp. 137-151,
  https://doi.org/10.5636/jgg.17.137 (not read; unverified).
- Backus, G. E. (1968). Kinematics of geomagnetic secular variation in a perfectly conducting
  core. *Philosophical Transactions of the Royal Society of London A* 263(1141), pp. 239-266,
  https://doi.org/10.1098/rsta.1968.0014 (not read; unverified).
- Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*, 1st edition.
  Cambridge University Press, Ch. 6, §6.4.1 "The Hypothesis of Roberts and Scott" and §6.4.2
  "Null-Flux Curves", pp. 247-260 (not read; unverified). -/
public theorem_wanted roberts_scott_backus_null_flux_theorem
    (c : ℝ) (u B Y : ℝ → R3 → R3) (hc : 0 < c)
    (hu : ∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × R3 => u q.1 q.2) (Ici 0 ×ˢ closedBallE c))
    (hB : ∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × R3 => B q.1 q.2) (Ici 0 ×ˢ closedBallE c))
    (htan : ∀ t ≥ (0 : ℝ), ∀ x ∈ sphereE c, dot (u t x) x = 0)
    (hind : ∀ t > (0 : ℝ), ∀ x ∈ ballE c,
      deriv (fun s => B s x) t = curl (fun y => cross (u t y) (B t y)) x)
    (hY0 : ∀ x ∈ sphereE c, Y 0 x = x)
    (hYS : ∀ t ≥ (0 : ℝ), ∀ x ∈ sphereE c, Y t x ∈ sphereE c)
    (hYode : ∀ t ≥ (0 : ℝ), ∀ x ∈ sphereE c,
      HasDerivWithinAt (fun s => Y s x) (u t (Y t x)) (Ici 0) t) :
    (∀ t > (0 : ℝ), ∀ x ∈ sphereE c,
      deriv (fun s => radialField c B s x) t +
        surfaceDiv c (fun y => radialField c B t y • u t y) x = 0) ∧
    (∀ S₀ : Set R3, S₀ ⊆ sphereE c → IsClosed S₀ →
      (∀ x ∈ relFrontier (sphereE c) S₀,
        radialField c B 0 x = 0 ∧ surfaceGrad c (radialField c B 0) x ≠ 0) →
      ∀ t ≥ (0 : ℝ),
        (∀ y ∈ relFrontier (sphereE c) (Y t '' S₀), radialField c B t y = 0) ∧
        sphereIntegral c ((Y t '' S₀).indicator (radialField c B t)) =
          sphereIntegral c (S₀.indicator (radialField c B 0))) ∧
    ((∀ t ≥ (0 : ℝ), ∀ x ∈ sphereE c,
        radialField c B t x = 0 → surfaceGrad c (radialField c B t) x ≠ 0) →
      (∀ t ≥ (0 : ℝ), Y t '' {x | x ∈ sphereE c ∧ radialField c B 0 x = 0} =
        {y | y ∈ sphereE c ∧ radialField c B t y = 0}) ∧
      ∀ t ≥ (0 : ℝ), sphereIntegral c (fun x => |radialField c B t x|) =
        sphereIntegral c (fun x => |radialField c B 0 x|))

/-! ### Parker's transonic solar wind -/

-- Parker integral. $H(r, v) = v^2/c^2 - \ln(v^2/c^2) - 4 \ln(r/r_c) - 4 r_c/r$.
private def parkerH (c rc r v : ℝ) : ℝ :=
  v ^ 2 / c ^ 2 - Real.log (v ^ 2 / c ^ 2) - 4 * Real.log (r / rc) - 4 * rc / r

-- Isothermal wind solution. A smooth positive solution on $r > r_0$ of the isothermal wind velocity
-- equation $(v - c^2/v)\, v' = 2c^2/r - GM/r^2$.
private def IsWindSolution (G M c r₀ : ℝ) (v : ℝ → ℝ) : Prop :=
  (∀ r > r₀, 0 < v r) ∧ (∀ n : ℕ, ContDiffOn ℝ n v (Ioi r₀)) ∧
  ∀ r > r₀, (v r - c ^ 2 / v r) * deriv v r = 2 * c ^ 2 / r - G * M / r ^ 2

/-- **Parker's transonic solar-wind critical-point theorem.**
Let $G, M, c > 0$, $p = c^2 \rho$, and consider smooth steady flows $v, \rho > 0$ on
$r > r_0 > 0$ with $(\rho v r^2)' = 0$ and $\rho v v' = -c^2 \rho' - GM \rho/r^2$; let
$r_c = GM/(2c^2) > r_0$, and
$H(r, v) = v^2/c^2 - \ln(v^2/c^2) - 4 \ln(r/r_c) - 4 r_c/r$. Then:
1. $(v - c^2/v)\, v' = 2c^2/r - GM/r^2$, and its smooth positive solutions are exactly the
   curves on which $H(r, v)$ is constant;
2. the only singular point in $r, v > 0$ is $(r_c, c)$, where $H = -3$; the level set
   $H = -3$ consists of two smooth curves (graphs over $r > 0$) crossing transversally
   there, one accelerating everywhere;
3. exactly one solution is subsonic on $(r_0, r_c)$, smooth through $r_c$ and supersonic on
   $r > r_c$; it lies on $H = -3$, has $v' > 0$, $v \sim 2c \sqrt{\ln(r/r_c)}$, and
   $\rho, p \to 0$; every other smooth solution on $(r_0, \infty)$ is everywhere subsonic,
   everywhere supersonic, or the decelerating branch of $H = -3$ (double-valued solution
   curves are not functions of $r$ and do not arise); everywhere-subsonic breezes have
   $p \to L > 0$.

Sources:
- Parker, E. N. (1958). Dynamics of the interplanetary gas and magnetic fields. *The
  Astrophysical Journal* 128, pp. 664-676, https://doi.org/10.1086/146579 (not read;
  unverified).
- Priest, E. (2014). *Magnetohydrodynamics of the Sun*. Cambridge University Press, Ch. 13 "The
  Solar Wind", §13.3 "Parker's Isothermal Solution", pp. 453-455, and §13.4 "Breeze, Wind or
  Accretion?", pp. 455-457, https://doi.org/10.1017/CBO9781139020732 (not read; unverified). -/
public theorem_wanted parker_transonic_solar_wind_critical_point
    (G M c r₀ : ℝ) (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hr₀ : 0 < r₀)
    (hr₀c : r₀ < G * M / (2 * c ^ 2)) :
    (∀ v ρ : ℝ → ℝ, (∀ r > r₀, 0 < v r ∧ 0 < ρ r) →
      (∀ n : ℕ, ContDiffOn ℝ n v (Ioi r₀)) → (∀ n : ℕ, ContDiffOn ℝ n ρ (Ioi r₀)) →
      (∀ r > r₀, deriv (fun s => ρ s * v s * s ^ 2) r = 0) →
      (∀ r > r₀, ρ r * v r * deriv v r = -(c ^ 2 * deriv ρ r) - G * M * ρ r / r ^ 2) →
      ∀ r > r₀, (v r - c ^ 2 / v r) * deriv v r = 2 * c ^ 2 / r - G * M / r ^ 2) ∧
    (∀ v : ℝ → ℝ, (∀ r > r₀, 0 < v r) → (∀ n : ℕ, ContDiffOn ℝ n v (Ioi r₀)) →
      ((∀ r > r₀, (v r - c ^ 2 / v r) * deriv v r = 2 * c ^ 2 / r - G * M / r ^ 2) ↔
        ∃ C : ℝ, ∀ r > r₀, parkerH c (G * M / (2 * c ^ 2)) r (v r) = C)) ∧
    (∀ r v : ℝ, 0 < r → 0 < v →
      ((v - c ^ 2 / v = 0 ∧ 2 * c ^ 2 / r - G * M / r ^ 2 = 0) ↔
        (r = G * M / (2 * c ^ 2) ∧ v = c))) ∧
    parkerH c (G * M / (2 * c ^ 2)) (G * M / (2 * c ^ 2)) c = -3 ∧
    (∃ vp vm : ℝ → ℝ,
      (∀ n : ℕ, ContDiffOn ℝ n vp (Ioi 0)) ∧ (∀ n : ℕ, ContDiffOn ℝ n vm (Ioi 0)) ∧
      (∀ r > (0 : ℝ), 0 < vp r ∧ 0 < vm r) ∧
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ parkerH c (G * M / (2 * c ^ 2)) q.1 q.2 = -3} =
        {q : ℝ × ℝ | 0 < q.1 ∧ q.2 = vp q.1} ∪ {q : ℝ × ℝ | 0 < q.1 ∧ q.2 = vm q.1} ∧
      vp (G * M / (2 * c ^ 2)) = c ∧ vm (G * M / (2 * c ^ 2)) = c ∧
      deriv vp (G * M / (2 * c ^ 2)) ≠ deriv vm (G * M / (2 * c ^ 2)) ∧
      ∀ r > (0 : ℝ), 0 < deriv vp r) ∧
    (∃ v : ℝ → ℝ, IsWindSolution G M c r₀ v ∧
      (∀ r ∈ Ioo r₀ (G * M / (2 * c ^ 2)), v r < c) ∧
      (∀ r > G * M / (2 * c ^ 2), c < v r) ∧
      (∀ w : ℝ → ℝ, IsWindSolution G M c r₀ w →
        (∀ r ∈ Ioo r₀ (G * M / (2 * c ^ 2)), w r < c) →
        (∀ r > G * M / (2 * c ^ 2), c < w r) → EqOn w v (Ioi r₀)) ∧
      (∀ r > r₀, parkerH c (G * M / (2 * c ^ 2)) r (v r) = -3) ∧
      (∀ r > r₀, 0 < deriv v r) ∧
      Tendsto (fun r => v r / (2 * c * Real.sqrt (Real.log (r / (G * M / (2 * c ^ 2))))))
        atTop (nhds 1) ∧
      (∀ ρ : ℝ → ℝ, (∀ r > r₀, 0 < ρ r) → (∀ n : ℕ, ContDiffOn ℝ n ρ (Ioi r₀)) →
        (∀ r > r₀, deriv (fun s => ρ s * v s * s ^ 2) r = 0) →
        Tendsto ρ atTop (nhds 0) ∧ Tendsto (fun r => c ^ 2 * ρ r) atTop (nhds 0)) ∧
      (∀ w : ℝ → ℝ, IsWindSolution G M c r₀ w →
        EqOn w v (Ioi r₀) ∨ (∀ r > r₀, w r < c) ∨ (∀ r > r₀, c < w r) ∨
        ((∀ r ∈ Ioo r₀ (G * M / (2 * c ^ 2)), c < w r) ∧
          ∀ r > G * M / (2 * c ^ 2), w r < c))) ∧
    (∀ w ρ : ℝ → ℝ, IsWindSolution G M c r₀ w → (∀ r > r₀, w r < c) →
      (∀ r > r₀, 0 < ρ r) → (∀ n : ℕ, ContDiffOn ℝ n ρ (Ioi r₀)) →
      (∀ r > r₀, deriv (fun s => ρ s * w s * s ^ 2) r = 0) →
      ∃ L : ℝ, 0 < L ∧ Tendsto (fun r => c ^ 2 * ρ r) atTop (nhds L))

end

end WantedExt.EarthScience.GeomagneticFieldsCoreFluxSolarWindWanted
