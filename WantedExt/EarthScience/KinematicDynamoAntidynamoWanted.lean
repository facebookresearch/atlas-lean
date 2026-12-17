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
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Kinematic dynamo and anti-dynamo theorems

Formal target statements for six results on the magnetic induction equation
`∂_t B = ∇ × (u × B) + η ∇² B` with a prescribed velocity field `u`:

1. Alfvén's frozen-in flux theorem and the Cauchy solution (ideal limit `η = 0`).
2. Cowling's axisymmetric anti-dynamo theorem.
3. Zel'dovich's planar anti-dynamo theorem.
4. The Elsasser–Bullard–Gellman toroidal-velocity anti-dynamo theorem.
5. Backus's (and Childress's) magnetic Reynolds number lower bounds.
6. Ponomarenko's kinematic screw dynamo.

Space is modeled as `Fin 3 → ℝ`. Every Euclidean quantity (length, ball, dot product) is
written out explicitly through coordinates, so the sup norm of the pi type is never used
for geometry; it only enters through the norm-independent notions of derivative,
smoothness and Lebesgue measure.
-/

set_option autoImplicit false

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.KinematicDynamoAntidynamoWanted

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

-- Gradient. $\nabla f(x) = (\partial_0 f(x), \partial_1 f(x), \partial_2 f(x))$ of a scalar field.
private def grad (f : R3 → ℝ) (x : R3) : R3 := fun j => pd f j x

-- Divergence. $\nabla \cdot F(x) = \partial_0 F_0 + \partial_1 F_1 + \partial_2 F_2$.
private def div (F : R3 → R3) (x : R3) : ℝ := ∑ i : Fin 3, pd F i x i

-- Curl. $\nabla \times F = (G_0, G_1, G_2)$ with $G_0 = \partial_1 F_2 - \partial_2 F_1$, $G_1 =
-- \partial_2 F_0 - \partial_0 F_2$ and $G_2 = \partial_0 F_1 - \partial_1 F_0$.
private def curl (F : R3 → R3) (x : R3) : R3 :=
  ![pd F 1 x 2 - pd F 2 x 1, pd F 2 x 0 - pd F 0 x 2, pd F 0 x 1 - pd F 1 x 0]

-- Laplacian. $\nabla^2 F(x) = \sum_j \partial_j \partial_j F(x)$, of a scalar field or
-- (componentwise) of a vector field.
private def lap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : R3 → E) (x : R3) : E :=
  ∑ j : Fin 3, pd (fun y => pd F j y) j x

-- Open Euclidean ball. $V = \{x : |x| < a\}$.
private def ballE (a : ℝ) : Set R3 := {x | normSq x < a ^ 2}

-- Closed Euclidean ball. $\bar{V} = \{x : |x| \le a\}$.
private def closedBallE (a : ℝ) : Set R3 := {x | normSq x ≤ a ^ 2}

-- Open exterior. $\hat{V} = \{x : |x| > a\}$.
private def extE (a : ℝ) : Set R3 := {x | a ^ 2 < normSq x}

-- Closed exterior. $\overline{\hat{V}} = \{x : |x| \ge a\}$.
private def extClosedE (a : ℝ) : Set R3 := {x | a ^ 2 ≤ normSq x}

-- Flux through a surface patch. $\int_D b(\psi(q)) \cdot (\partial_1 \psi(q) \times \partial_2
-- \psi(q))\, dq$, the flux of $b$ through the oriented surface patch parametrized by $\psi :
-- \mathbb{R}^2 \to \mathbb{R}^3$ over the parameter region $D$.
private def patchFlux (b : R3 → R3) (ψ : ℝ × ℝ → R3) (D : Set (ℝ × ℝ)) : ℝ :=
  ∫ q in D, dot (b (ψ q)) (cross (fderiv ℝ ψ q (1, 0)) (fderiv ℝ ψ q (0, 1)))

/-- **Alfvén's frozen-in magnetic flux theorem.**
Let $\Omega \subseteq \mathbb{R}^3$ be open, $T > 0$, and $u$ a $C^1$ velocity field on
$\Omega \times [0, T]$ with flow map $X(a, t)$: $\partial_t X = u(X, t)$, $X(a, 0) = a$. The flow
is given on an open set $\Omega_0$ with $K \subseteq \Omega_0 \subseteq \Omega$. Let $B$ be $C^1$
on $\Omega \times [0, T]$ with $\partial_t B = \nabla \times (u \times B)$ and
$\nabla \cdot B = 0$. Then:
1. For every compact oriented $C^1$ surface patch $S_0 = \varphi(D) \subseteq K$, the flux of
   $B(\cdot, t)$ through the material surface $S(t) = X(S_0, t)$ equals its flux at $t = 0$ for
   all $0 \le t \le T$, i.e. $\frac{d}{dt} \int_{S(t)} B \cdot dS = 0$.
2. (Cauchy solution) If $\rho > 0$ is a $C^1$ density with
   $\partial_t \rho + \nabla \cdot (\rho u) = 0$, then
   $B_i(X(a,t),t)/\rho(X(a,t),t) = F_{ij}(a,t)\, B_j(a,0)/\rho(a,0)$ for all $a \in K$, where
   $F_{ij} = \partial X_i / \partial a_j$; in particular the flow carries every field line of
   $B(\cdot, 0)$ in $K$ onto a field line of $B(\cdot, t)$: if $\gamma' = B(\gamma, 0)$ then
   $(X(\gamma, t))' = (\rho(\gamma, 0)/\rho(X(\gamma, t), t))\, B(X(\gamma, t), t)$.

Sources:
- Alfvén, H. (1942). Existence of electromagnetic-hydrodynamic waves. *Nature* 150(3805), pp.
  405-406, https://doi.org/10.1038/150405d0 (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge
  University Press, Ch. 2, §2.6 "Lagrangian variables and magnetic field evolution", pp. 43-47,
  and Ch. 3, §3.1 "Alfvén's theorem and related results", pp. 59-62,
  https://doi.org/10.1017/9781107588691 (not read; unverified). -/
public theorem_wanted alfven_frozen_in_magnetic_flux
    (Ω Ω₀ K : Set R3) (T : ℝ) (u B X : ℝ → R3 → R3)
    (hΩ : IsOpen Ω) (hT : 0 < T)
    (hu : ContDiffOn ℝ 1 (fun p : ℝ × R3 => u p.1 p.2) (Icc 0 T ×ˢ Ω))
    (hΩ₀ : IsOpen Ω₀) (hK : IsCompact K) (hKΩ₀ : K ⊆ Ω₀) (hΩ₀Ω : Ω₀ ⊆ Ω)
    (hXΩ : ∀ t ∈ Icc 0 T, X t '' Ω₀ ⊆ Ω)
    (hX0 : ∀ a ∈ Ω₀, X 0 a = a)
    (hXode : ∀ a ∈ Ω₀, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => X s a) (u t (X t a)) (Icc 0 T) t)
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × R3 => B p.1 p.2) (Icc 0 T ×ˢ Ω))
    (hind : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => B s x) t = curl (fun y => cross (u t y) (B t y)) x)
    (hdiv : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, div (B t) x = 0) :
    (∀ (φ : ℝ × ℝ → R3) (D U : Set (ℝ × ℝ)), IsCompact D → IsOpen U → D ⊆ U →
      ContDiffOn ℝ 1 φ U → φ '' D ⊆ K →
      ∀ t ∈ Icc 0 T, patchFlux (B t) (fun q => X t (φ q)) D = patchFlux (B 0) φ D) ∧
    (∀ ρ : ℝ → R3 → ℝ,
      ContDiffOn ℝ 1 (fun p : ℝ × R3 => ρ p.1 p.2) (Icc 0 T ×ˢ Ω) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 < ρ t x) →
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        deriv (fun s => ρ s x) t + div (fun y => ρ t y • u t y) x = 0) →
      (∀ a ∈ K, ∀ t ∈ Icc 0 T, ∀ i : Fin 3,
        B t (X t a) i / ρ t (X t a) =
          ∑ j : Fin 3, pd (X t) j a i * (B 0 a j / ρ 0 a)) ∧
      (∀ t ∈ Icc 0 T, ∀ (γ : ℝ → R3) (s : ℝ), γ s ∈ K →
        HasDerivAt γ (B 0 (γ s)) s →
        HasDerivAt (fun r => X t (γ r))
          ((ρ 0 (γ s) / ρ t (X t (γ s))) • B t (X t (γ s))) s))

-- Admissible magnetic field. A field $b$ admissible for a conducting ball $|x| < a$ in an
-- insulating exterior: $b$ is $C^\infty$ on $|x| \le a$ and on $|x| \ge a$, continuous on
-- $\mathbb{R}^3$ (so continuous across $|x| = a$), $\nabla \cdot b = 0$ in $|x| < a$ and in $|x| >
-- a$, $\nabla \times b = 0$ in $|x| > a$, and $|b(x)| = O(|x|^{-3})$ as $|x| \to \infty$.
private def IsAdmissibleField (a : ℝ) (b : R3 → R3) : Prop :=
  (∀ k : ℕ, ContDiffOn ℝ k b (closedBallE a)) ∧
  (∀ k : ℕ, ContDiffOn ℝ k b (extClosedE a)) ∧
  Continuous b ∧
  (∀ x, normSq x ≠ a ^ 2 → div b x = 0) ∧
  (∀ x ∈ extE a, curl b x = 0) ∧
  (∃ C R : ℝ, ∀ x, R ≤ eNorm x → eNorm (b x) ≤ C / eNorm x ^ 3)

-- Spherical kinematic induction problem. The setting of Cowling's theorem, without any symmetry
-- assumption: $a > 0$, constant diffusivity $\eta > 0$; $u$ is $C^\infty$ on $\bar{V} \times [0,
-- \infty)$, with $u$ and $\nabla u$ bounded uniformly in $t$, $\nabla \cdot u = 0$ in $V$ and $u
-- \cdot n = 0$ on $|x| = a$; $B$ is $C^\infty$ jointly in $(t, x)$ on $[0, \infty) \times \bar{V}$
-- and on $[0, \infty) \times \overline{\hat{V}}$, admissible at every time, and satisfies
-- $\partial_t B = \nabla \times (u \times B) + \eta \nabla^2 B$ in $V$.
private structure CowlingInductionProblem (a η : ℝ) (u B : ℝ → R3 → R3) : Prop where
  -- Positive radius. The conducting ball has positive radius $a > 0$.
  ha : 0 < a
  -- Positive diffusivity. The magnetic diffusivity is positive, $\eta > 0$.
  hη : 0 < η
  -- Smooth velocity. The velocity $u$ is smooth on $[0, \infty) \times \bar{V}$.
  u_smooth : ∀ k : ℕ,
    ContDiffOn ℝ k (fun p : ℝ × R3 => u p.1 p.2) (Ici 0 ×ˢ closedBallE a)
  -- Bounded velocity. $u$ and its first spatial derivatives are bounded uniformly in time.
  u_bdd : ∃ M : ℝ, ∀ t ≥ (0 : ℝ), ∀ x ∈ ballE a,
    eNorm (u t x) ≤ M ∧ ∀ j : Fin 3, eNorm (pd (u t) j x) ≤ M
  -- Incompressibility. $\nabla \cdot u = 0$ in $V$.
  u_div : ∀ t ≥ (0 : ℝ), ∀ x ∈ ballE a, div (u t) x = 0
  -- Impermeability. $u \cdot n = 0$ on $|x| = a$.
  u_tangent : ∀ t ≥ (0 : ℝ), ∀ x, normSq x = a ^ 2 → dot (u t x) x = 0
  -- Smooth field inside. $B$ is jointly smooth on $[0, \infty) \times \bar{V}$.
  B_smooth_in : ∀ k : ℕ,
    ContDiffOn ℝ k (fun p : ℝ × R3 => B p.1 p.2) (Ici 0 ×ˢ closedBallE a)
  -- Smooth field outside. $B$ is jointly smooth on $[0, \infty) \times \overline{\hat{V}}$.
  B_smooth_out : ∀ k : ℕ,
    ContDiffOn ℝ k (fun p : ℝ × R3 => B p.1 p.2) (Ici 0 ×ˢ extClosedE a)
  -- Admissibility. At every time, $B$ is admissible (insulating exterior, decay $O(|x|^{-3})$).
  B_admissible : ∀ t ≥ (0 : ℝ), IsAdmissibleField a (B t)
  -- Induction equation. $\partial_t B = \nabla \times (u \times B) + \eta \nabla^2 B$ holds in $V$.
  induction : ∀ t > (0 : ℝ), ∀ x ∈ ballE a,
    deriv (fun s => B s x) t = curl (fun y => cross (u t y) (B t y)) x + η • lap (B t) x

-- Rotation about the vertical axis. Rotation by angle $\alpha$ about the $z$-axis: $R_\alpha x =
-- (x_0 \cos\alpha - x_1 \sin\alpha, x_0 \sin\alpha + x_1 \cos\alpha, x_2)$.
private def rotZ (α : ℝ) (x : R3) : R3 :=
  ![Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1, x 2]

-- Axisymmetric vector field. A vector field $F$ is axisymmetric on a rotation-invariant set $S$
-- (its cylindrical components $F_s, F_\varphi, F_z$ do not depend on $\varphi$) iff $F(R_\alpha x)
-- = R_\alpha F(x)$ for all $x \in S$ and all angles $\alpha$.
private def IsAxisymmetricOn (S : Set R3) (F : R3 → R3) : Prop :=
  ∀ (α : ℝ) (x : R3), x ∈ S → F (rotZ α x) = rotZ α (F x)

/-- **Cowling's axisymmetric anti-dynamo theorem.**
Consider the spherical kinematic induction problem: a conducting ball $V = \{|x| < a\}$,
$a > 0$, of constant diffusivity $\eta > 0$ in an insulating exterior $\hat{V} = \{|x| > a\}$; a
velocity $u$, smooth on $[0, \infty) \times \bar{V}$, with $u$ and $\nabla u$ bounded uniformly in
$t$, $\nabla \cdot u = 0$ in $V$ and $u \cdot n = 0$ on $|x| = a$; and a field $B$, jointly smooth
on $[0, \infty) \times \bar{V}$ and on $[0, \infty) \times \overline{\hat{V}}$, continuous on
$\mathbb{R}^3$, solenoidal off $|x| = a$, curl-free in $\hat{V}$, $O(|x|^{-3})$ at infinity, with
$\partial_t B = \nabla \times (u \times B) + \eta \nabla^2 B$ in $V$. Suppose that for every
$t \ge 0$ the fields $F = u(\cdot, t)$ on $\bar{V}$ and $F = B(\cdot, t)$ on $\mathbb{R}^3$ are
axisymmetric about the $z$-axis, i.e. $F(R_\alpha x) = R_\alpha F(x)$ for all $x$ in that set and
all rotations $R_\alpha$ about $\hat{z}$. Then
$\int_{\mathbb{R}^3} |B(x, t)|^2 \, d^3x \to 0$ as $t \to \infty$. In particular, when $u$
is steady, the only steady axisymmetric solution is $B \equiv 0$ (Cowling's original form).

Sources:
- Cowling, T. G. (1933). The magnetic field of sunspots. *Monthly Notices of the Royal
  Astronomical Society* 94(1), pp. 39-48, https://doi.org/10.1093/mnras/94.1.39 (not read;
  unverified).
- Backus, G. and Chandrasekhar, S. (1956). On Cowling's theorem on the impossibility of
  self-maintained axisymmetric homogeneous dynamos. *Proceedings of the National Academy of
  Sciences of the USA* 42(3), pp. 105-109, https://doi.org/10.1073/pnas.42.3.105 (not read;
  unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge
  University Press, Ch. 6, §6.4 "The impossibility of axisymmetric dynamo action" (with §6.4.1
  "Ultimate decay of the toroidal field"), pp. 149-151, and §6.5 "Cowling's neutral point
  argument", pp. 151-153, https://doi.org/10.1017/9781107588691 (not read; unverified). -/
public theorem_wanted cowling_axisymmetric_antidynamo_theorem
    (a η : ℝ) (u B : ℝ → R3 → R3) (hP : CowlingInductionProblem a η u B)
    (hu_axi : ∀ t ≥ (0 : ℝ), IsAxisymmetricOn (closedBallE a) (u t))
    (hB_axi : ∀ t ≥ (0 : ℝ), IsAxisymmetricOn univ (B t)) :
    Tendsto (fun t => ∫ x, normSq (B t x)) atTop (nhds 0) ∧
    ((∀ t ≥ (0 : ℝ), u t = u 0) → (∀ t ≥ (0 : ℝ), B t = B 0) → B 0 = 0)

/-- **Zel'dovich's planar anti-dynamo theorem.**
Let $\eta > 0$. Let $u = (u_x, u_y, 0)$ be smooth on $[0, \infty) \times \mathbb{R}^3$ (depending
on all of $x, y, z, t$) with $\nabla \cdot u = 0$, and with $u$ and its first spatial derivatives
bounded. Let $B$ be a smooth solution of
$\partial_t B = \nabla \times (u \times B) + \eta \nabla^2 B$, $\nabla \cdot B = 0$, with
$B(\cdot, 0)$ smooth and compactly supported, and $B(\cdot, t)$, $\nabla B(\cdot, t)$ square
integrable for every $t \ge 0$. Then $\int_{\mathbb{R}^3} |B(x, t)|^2 \, d^3x \to 0$ as
$t \to \infty$.

Sources:
- Zel'dovich, Ya. B. (1956). The magnetic field in the two-dimensional motion of a conducting
  turbulent liquid. *Zhurnal Eksperimental'noi i Teoreticheskoi Fiziki*, English translation in
  *Soviet Physics JETP*, credited for the theorem through Moffatt and Dormy (2019), Ch. 6, §6.8
  (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge
  University Press, Ch. 6, §6.8 "The impossibility of dynamo action with plane two-dimensional
  motion", p. 156, https://doi.org/10.1017/9781107588691 (not read; unverified). -/
public theorem_wanted zeldovich_planar_antidynamo_theorem
    (η : ℝ) (u B : ℝ → R3 → R3) (hη : 0 < η)
    (hu_smooth : ∀ k : ℕ, ContDiffOn ℝ k (fun p : ℝ × R3 => u p.1 p.2) (Ici 0 ×ˢ univ))
    (hu_planar : ∀ t ≥ (0 : ℝ), ∀ x, u t x 2 = 0)
    (hu_div : ∀ t ≥ (0 : ℝ), ∀ x, div (u t) x = 0)
    (hu_bdd : ∃ M : ℝ, ∀ t ≥ (0 : ℝ), ∀ x,
      eNorm (u t x) ≤ M ∧ ∀ j : Fin 3, eNorm (pd (u t) j x) ≤ M)
    (hB_smooth : ∀ k : ℕ, ContDiffOn ℝ k (fun p : ℝ × R3 => B p.1 p.2) (Ici 0 ×ˢ univ))
    (hind : ∀ t > (0 : ℝ), ∀ x,
      deriv (fun s => B s x) t = curl (fun y => cross (u t y) (B t y)) x + η • lap (B t) x)
    (hB_div : ∀ t ≥ (0 : ℝ), ∀ x, div (B t) x = 0)
    (hB0 : HasCompactSupport (B 0))
    (hB_L2 : ∀ t ≥ (0 : ℝ), Integrable (fun x => normSq (B t x)))
    (hgradB_L2 : ∀ t ≥ (0 : ℝ), ∀ j : Fin 3, Integrable (fun x => normSq (pd (B t) j x))) :
    Tendsto (fun t => ∫ x, normSq (B t x)) atTop (nhds 0)

/-- **Elsasser–Bullard–Gellman toroidal-velocity anti-dynamo theorem.**
Consider a conducting ball $V = \{|x| < a\}$, $a > 0$, of constant diffusivity $\eta > 0$ in an
insulating exterior $\hat{V} = \{|x| > a\}$; a velocity $u$, smooth on $[0, \infty) \times \bar{V}$,
with $u$ and $\nabla u$ bounded uniformly in $t$, $\nabla \cdot u = 0$ in $V$ and $u \cdot n = 0$
on $|x| = a$; and a field $B$, jointly smooth on $[0, \infty) \times \bar{V}$ and on
$[0, \infty) \times \overline{\hat{V}}$, continuous on $\mathbb{R}^3$, solenoidal off $|x| = a$,
curl-free in $\hat{V}$, $O(|x|^{-3})$ at infinity, with
$\partial_t B = \nabla \times (u \times B) + \eta \nabla^2 B$ in $V$. No symmetry is assumed.
Suppose the velocity is purely toroidal, $x \cdot u \equiv 0$ on $\bar{V}$. Then the
radial scalar $P = x \cdot B$ satisfies the passive scalar equation
$\partial_t P + u \cdot \nabla P = \eta \nabla^2 P$ in $V$, $P$ is harmonic in $\hat{V}$, and
$\int_{\mathbb{R}^3} |B(x, t)|^2 \, d^3x \to 0$ as $t \to \infty$.

Sources:
- Elsasser, W. M. (1946). Induction effects in terrestrial magnetism. Part I. Theory. *Physical
  Review* 69(3-4), pp. 106-116, https://doi.org/10.1103/physrev.69.106 (not read; unverified).
- Bullard, E. and Gellman, H. (1954). Homogeneous dynamos and terrestrial magnetism.
  *Philosophical Transactions of the Royal Society of London A* 247(928), pp. 213-278,
  https://doi.org/10.1098/rsta.1954.0018 (not read; unverified).
- Backus, G., Parker, R. and Constable, C. (1996). *Foundations of Geomagnetism*, 1st edition.
  Cambridge University Press, Ch. 6, §6.5.2 "Elsasser; Blackett and Runcorn; Bullard and
  Gellman", pp. 267-272 (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge
  University Press, Ch. 6, §6.7 "The impossibility of dynamo action with purely toroidal
  motion", pp. 153-156, https://doi.org/10.1017/9781107588691 (not read; unverified). -/
public theorem_wanted elsasser_bullard_toroidal_antidynamo
    (a η : ℝ) (u B : ℝ → R3 → R3) (hP : CowlingInductionProblem a η u B)
    (htor : ∀ t ≥ (0 : ℝ), ∀ x ∈ closedBallE a, dot x (u t x) = 0) :
    (∀ t > (0 : ℝ), ∀ x ∈ ballE a,
      deriv (fun s => dot x (B s x)) t + dot (u t x) (grad (fun y => dot y (B t y)) x) =
        η * lap (fun y => dot y (B t y)) x) ∧
    (∀ t ≥ (0 : ℝ), ∀ x ∈ extE a, lap (fun y => dot y (B t y)) x = 0) ∧
    Tendsto (fun t => ∫ x, normSq (B t x)) atTop (nhds 0)

-- Strain-rate tensor applied to a vector. $(S v)_i = \sum_j S_{ij} v_j$ with $S_{ij} = (\partial_i
-- u_j + \partial_j u_i)/2$.
private def strainApply (F : R3 → R3) (x v : R3) : R3 :=
  fun i => ∑ j : Fin 3, (1 / 2 : ℝ) * (pd F i x j + pd F j x i) * v j

-- Magnetic energy. $E(t) = \frac{1}{2} \int_{\mathbb{R}^3} |B(x, t)|^2 \, d^3x$.
private def magneticEnergy (B : ℝ → R3 → R3) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, normSq (B t x)

/-- **Backus's magnetic Reynolds number lower-bound theorem.**
Consider a conducting ball $V = \{|x| < a\}$, $a > 0$, of constant diffusivity $\eta > 0$ in an
insulating exterior $\hat{V} = \{|x| > a\}$; a velocity $u$, smooth on $[0, \infty) \times \bar{V}$,
with $u$ and $\nabla u$ bounded uniformly in $t$, $\nabla \cdot u = 0$ in $V$ and $u \cdot n = 0$
on $|x| = a$; and a field $B$, jointly smooth on $[0, \infty) \times \bar{V}$ and on
$[0, \infty) \times \overline{\hat{V}}$, continuous on $\mathbb{R}^3$, solenoidal off $|x| = a$,
curl-free in $\hat{V}$, $O(|x|^{-3})$ at infinity, with
$\partial_t B = \nabla \times (u \times B) + \eta \nabla^2 B$ in $V$. No symmetry is assumed.
Let $U$ bound $|u|$ and let $e$ bound the largest eigenvalue $\lambda_{\max}(S)$ of the strain
$S_{ij} = (\partial_i u_j + \partial_j u_i)/2$ ($v \cdot S v \le e |v|^2$ for all $v$) on
$V \times [0, \infty)$. With $R_m = a U / \eta$, $R_{m,\mathrm{strain}} = a^2 e / \eta$, and
$E(t) = \frac{1}{2} \int_{\mathbb{R}^3} |B(x, t)|^2 \, d^3x$:
1. (variational inequality) every field $b$ that is $C^\infty$ on $|x| \le a$ and on $|x| \ge a$,
   continuous on $\mathbb{R}^3$, solenoidal in $|x| < a$ and in $|x| > a$, curl-free in $|x| > a$
   and $O(|x|^{-3})$ as $|x| \to \infty$ satisfies
   $\int_V |\nabla \times b|^2 \ge (\pi^2 / a^2) \int_{\mathbb{R}^3} |b|^2$;
2. (strain bound) $E(t) \le E(0) \exp(-(2\eta/a^2)(\pi^2 - R_{m,\mathrm{strain}}) t)$;
3. (speed bound) if $R_m \le \pi$, $E(t) \le E(0) \exp(-(2\pi\eta/a^2)(\pi - R_m) t)$;
4. hence a solution whose energy does not decay to zero requires $R_m \ge \pi$ and
   $R_{m,\mathrm{strain}} \ge \pi^2$.

Sources:
- Backus, G. (1958). A class of self-sustaining dissipative spherical dynamos. *Annals of
  Physics* 4(4), pp. 372-447, https://doi.org/10.1016/0003-4916(58)90054-x (not read;
  unverified).
- Proctor, M. R. E. (1977). On Backus' necessary condition for dynamo action in a conducting
  sphere. *Geophysical and Astrophysical Fluid Dynamics* 9(1), pp. 89-93,
  https://doi.org/10.1080/03091927708242317 (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge
  University Press, Ch. 6, §6.2 "Rate-of-strain criterion", pp. 146-148,
  https://doi.org/10.1017/9781107588691 (not read; unverified). -/
public theorem_wanted backus_magnetic_reynolds_lower_bound
    (a η U e : ℝ) (u B : ℝ → R3 → R3) (hP : CowlingInductionProblem a η u B)
    (hU : ∀ t ≥ (0 : ℝ), ∀ x ∈ ballE a, eNorm (u t x) ≤ U)
    (he : ∀ t ≥ (0 : ℝ), ∀ x ∈ ballE a, ∀ v : R3,
      dot v (strainApply (u t) x v) ≤ e * normSq v) :
    (∀ b : R3 → R3, IsAdmissibleField a b →
      Real.pi ^ 2 / a ^ 2 * ∫ x, normSq (b x) ≤ ∫ x in ballE a, normSq (curl b x)) ∧
    (∀ t ≥ (0 : ℝ), magneticEnergy B t ≤
      magneticEnergy B 0 * Real.exp (-(2 * η / a ^ 2) * (Real.pi ^ 2 - a ^ 2 * e / η) * t)) ∧
    (a * U / η ≤ Real.pi → ∀ t ≥ (0 : ℝ), magneticEnergy B t ≤
      magneticEnergy B 0 *
        Real.exp (-(2 * Real.pi * η / a ^ 2) * (Real.pi - a * U / η) * t)) ∧
    (¬ Tendsto (magneticEnergy B) atTop (nhds 0) →
      Real.pi ≤ a * U / η ∧ Real.pi ^ 2 ≤ a ^ 2 * e / η)

-- Cylindrical radius. $s = \sqrt{x_0^2 + x_1^2}$.
private def cylR (x : R3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

-- Ponomarenko screw velocity. Helical rigid-body velocity inside the cylinder, $(u_s, u_\varphi,
-- u_z) = (0, \Omega s, W)$, in Cartesian components $u = (-\Omega x_1, \Omega x_0, W)$.
private def screwVelocity (Ω W : ℝ) (x : R3) : R3 := ![-(Ω * x 1), Ω * x 0, W]

-- Ponomarenko normal mode. The mode $B = \mathrm{Re}[\hat{b}(s)\, e^{i(m\varphi + kz) + pt}]$ with
-- $m = 1$: cylindrical components $B_c = \mathrm{Re}[\hat{b}_c(s)\, ((x_0 + i x_1)/s)\, e^{i k x_2
-- + p t}]$ for $c = s, \varphi, z$ (indices $0, 1, 2$), using $e^{i\varphi} = (x_0 + i x_1)/s$,
-- converted to Cartesian components $B_0 = B_s x_0/s - B_\varphi x_1/s$, $B_1 = B_s x_1/s +
-- B_\varphi x_0/s$, $B_2 = B_z$ (for $s > 0$).
private def ponomarenkoMode (bhat : ℝ → Fin 3 → ℂ) (k : ℝ) (p : ℂ) (t : ℝ) (x : R3) : R3 :=
  let s := cylR x
  let ph : ℂ := ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) / (s : ℂ) *
    Complex.exp (Complex.I * ((k * x 2 : ℝ) : ℂ) + p * (t : ℂ))
  let Bs := (bhat s 0 * ph).re
  let Bφ := (bhat s 1 * ph).re
  let Bz := (bhat s 2 * ph).re
  ![Bs * (x 0 / s) - Bφ * (x 1 / s), Bs * (x 1 / s) + Bφ * (x 0 / s), Bz]

-- Tangential cylinder components. The components $(v_\varphi, v_z) = ((-x_1 v_0 + x_0 v_1)/s, v_2)$
-- of a vector $v$ at a point $x$ of a cylinder, where $s = \sqrt{x_0^2 + x_1^2} > 0$ is the
-- cylindrical radius.
private def cylTangential (x v : R3) : ℝ × ℝ := ((-(x 1 * v 0) + x 0 * v 1) / cylR x, v 2)

/-- **Ponomarenko's kinematic screw-dynamo theorem.**
Let $a, \eta > 0$. All of space is a conductor of diffusivity $\eta$; the steady velocity is
$(0, \Omega s, W)$ for $s < a$ and $0$ for $s > a$, with $\Omega \ne 0$, $W \ne 0$, and
$R_m = a \sqrt{a^2 \Omega^2 + W^2} / \eta$. For every fixed ratio $\zeta = W / (a \Omega)$ there
is a finite threshold $R_m^{\ast}$ such that for every $R_m > R_m^{\ast}$ there exist $k \ne 0$
and, with $m = 1$, a growth rate $p \in \mathbb{C}$ with $\mathrm{Re}\, p > 0$ and a nonzero
normal mode $B = \mathrm{Re}[\hat{b}(s)\, e^{i(\varphi + kz) + pt}]$ which satisfies
$\partial_t B = \nabla \times (u \times B) + \eta \nabla^2 B$ and $\nabla \cdot B = 0$ in
$s < a$ and in $s > a$, is regular on the axis (the inner field $B_{\mathrm{in}}$ extends
smoothly across $s = 0$), decays as $s \to \infty$ ($\hat{b}(s) \to 0$), and has $B$ and the
tangential electric field $E = \eta \nabla \times B - u \times B$ continuous across $s = a$.

Sources:
- Ponomarenko, Yu. B. (1973). Theory of the hydromagnetic generator. *Journal of Applied
  Mechanics and Technical Physics* 14(6), pp. 775-778, https://doi.org/10.1007/bf00853190 (not
  read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge
  University Press, Ch. 6, §6.12 "The Ponomarenko dynamo", pp. 171-176,
  https://doi.org/10.1017/9781107588691 (not read; unverified). -/
public theorem_wanted ponomarenko_kinematic_screw_dynamo
    (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ∀ ζ : ℝ, ζ ≠ 0 → ∃ Rstar : ℝ, ∀ Ω W : ℝ, Ω ≠ 0 → W ≠ 0 → W = ζ * (a * Ω) →
      Rstar < a * Real.sqrt (a ^ 2 * Ω ^ 2 + W ^ 2) / η →
      ∃ (k : ℝ) (p : ℂ) (bhat : ℝ → Fin 3 → ℂ) (Bin Bout : ℝ → R3 → R3),
        k ≠ 0 ∧ 0 < p.re ∧ (∃ s ∈ Ioo 0 a, bhat s ≠ 0) ∧
        (∀ n : ℕ, ContDiff ℝ n (fun q : ℝ × R3 => Bin q.1 q.2)) ∧
        (∀ n : ℕ, ContDiffOn ℝ n (fun q : ℝ × R3 => Bout q.1 q.2)
          (univ ×ˢ {x | 0 < cylR x})) ∧
        (∀ t x, 0 < cylR x → cylR x < a → Bin t x = ponomarenkoMode bhat k p t x) ∧
        (∀ t x, a < cylR x → Bout t x = ponomarenkoMode bhat k p t x) ∧
        (∀ t x, cylR x < a →
          deriv (fun s => Bin s x) t =
            curl (fun y => cross (screwVelocity Ω W y) (Bin t y)) x + η • lap (Bin t) x ∧
          div (Bin t) x = 0) ∧
        (∀ t x, a < cylR x →
          deriv (fun s => Bout s x) t = η • lap (Bout t) x ∧ div (Bout t) x = 0) ∧
        Tendsto bhat atTop (nhds 0) ∧
        (∀ t x, cylR x = a →
          Bin t x = Bout t x ∧
          cylTangential x (η • curl (Bin t) x - cross (screwVelocity Ω W x) (Bin t x)) =
            cylTangential x (η • curl (Bout t) x))

end

end WantedExt.EarthScience.KinematicDynamoAntidynamoWanted
