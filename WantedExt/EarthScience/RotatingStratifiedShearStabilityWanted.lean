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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Rotating and stratified shear stability

Formal target statements for six classical results of geophysical fluid dynamics: the
Taylor–Proudman theorem, Bjerknes's baroclinic circulation theorem, the Miles–Howard stability
theorem, Howard's semicircle theorem, Kuo's barotropic instability criterion and Fjørtoft's
shear instability theorem. Vectors of $\mathbb{R}^3$ are coordinate vectors with the Euclidean
dot and cross products written out, so the sup norm of the coordinate space never enters a
statement.
-/

set_option autoImplicit false

open Set

namespace WantedExt.EarthScience.RotatingStratifiedShearStabilityWanted

noncomputable section

-- Euclidean dot product.
-- The dot product $a \cdot b = a_0 b_0 + a_1 b_1 + a_2 b_2$ of two vectors of $\mathbb{R}^3$,
-- with coordinates indexed by $0, 1, 2$.
private def dot3 (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, a i * b i

-- Cross product.
-- The cross product $a \times b = (a_1 b_2 - a_2 b_1, a_2 b_0 - a_0 b_2, a_0 b_1 - a_1 b_0)$ of two
-- vectors of $\mathbb{R}^3$.
private def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

-- Euclidean length.
-- The Euclidean length $|a| = \sqrt{a \cdot a}$ of a vector $a \in \mathbb{R}^3$.
private def euclLength3 (a : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (dot3 a a)

-- Gradient in three dimensions.
-- The gradient $\nabla f(x) = (\partial_0 f(x), \partial_1 f(x), \partial_2 f(x))$ of a scalar
-- field $f$ on $\mathbb{R}^3$, where $\partial_i f(x) = Df(x)\, e_i$ is the derivative of $f$ in
-- the $i$-th coordinate direction.
private def grad3 (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ f x (Pi.single i 1)

-- Divergence in three dimensions.
-- The divergence $\nabla \cdot u(x) = \sum_i \partial_i u_i(x)$ of a vector field $u$ on
-- $\mathbb{R}^3$.
private def div3 (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ u x (Pi.single i 1) i

/-- **Taylor–Proudman theorem.**
For vectors of $\mathbb{R}^3$ with coordinates indexed by $0, 1, 2$, write $a \cdot b = a_0
b_0 + a_1 b_1 + a_2 b_2$ and $a \times b = (a_1 b_2 - a_2 b_1, a_2 b_0 - a_0 b_2, a_0 b_1 - a_1
b_0)$; for a scalar field $f$ write $\nabla f(x) = (\partial_0 f(x), \partial_1 f(x), \partial_2
f(x))$ with $\partial_i f(x) = Df(x)\, e_i$, and for a vector field $u$ write $\nabla \cdot u(x)
= \sum_i \partial_i u_i(x)$.
Let $\Omega \in \mathbb{R}^3$, $D \subseteq \mathbb{R}^3$ open, $u : \mathbb{R}^3 \to
\mathbb{R}^3$ of class $C^1$ on $D$, $p$ and $\Phi$ real functions of class $C^2$ on $D$, and
$\rho$ a real function. Assume:
1.  $\nabla \cdot u = 0$ on $D$;
2.  there are an open interval $I \subseteq \mathbb{R}$ (an open order-connected set) and a
   function $F$ of class $C^1$ on $I$ with $F > 0$ on $I$, such that $p(x) \in I$ and $\rho(x) =
   F(p(x))$ for every $x \in D$;
3.  $2\, \Omega \times u(x) = -\rho(x)^{-1} \nabla p(x) - \nabla \Phi(x)$ for every $x \in D$.

Then $Du(x)\, \Omega = 0$ for every $x \in D$, and $u(x + \tau \Omega) = u(x)$ for all $x \in
\mathbb{R}^3$ and $\tau \in \mathbb{R}$ such that $x + \sigma \tau \Omega \in D$ for every
$\sigma \in [0, 1]$.

Sources:
-  J. Proudman, On the motion of solids in a liquid possessing vorticity, *Proceedings of the
  Royal Society of London A* 92(642) (1916), pp. 408–424, DOI: 10.1098/rspa.1916.0026, Section 2
  (not read; unverified).
-  G. I. Taylor, Motion of solids in fluids when the flow is not irrotational, *Proceedings of
  the Royal Society of London A* 93(648) (1917), pp. 99–113, DOI: 10.1098/rspa.1917.0007, pp.
  100–103 (not read; unverified).
-  J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), DOI:
  10.1007/978-1-4612-4650-3, Chapter 2 (Fundamentals), pp. 22–56, Section 2.8 (not read;
  unverified).
-  G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press
  (2017), DOI: 10.1017/9781107588417, Chapter 2 (Effects of Rotation and Stratification), pp.
  55–104, Section 2.8.1 (not read; unverified). -/
public theorem_wanted taylor_proudman_theorem
    (Ω : Fin 3 → ℝ) (D : Set (Fin 3 → ℝ)) (hD : IsOpen D)
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (p ρ Φ : (Fin 3 → ℝ) → ℝ)
    (hu : ContDiffOn ℝ 1 u D) (hp : ContDiffOn ℝ 2 p D) (hΦ : ContDiffOn ℝ 2 Φ D)
    (hdiv : ∀ x ∈ D, div3 u x = 0)
    (I : Set ℝ) (hI : IsOpen I) (hIc : I.OrdConnected) (F : ℝ → ℝ)
    (hF : ContDiffOn ℝ 1 F I) (hFpos : ∀ s ∈ I, 0 < F s)
    (hpI : ∀ x ∈ D, p x ∈ I) (hρF : ∀ x ∈ D, ρ x = F (p x))
    (hbal : ∀ x ∈ D, (2 : ℝ) • cross3 Ω (u x) = -((ρ x)⁻¹ • grad3 p x) - grad3 Φ x) :
    (∀ x ∈ D, fderiv ℝ u x Ω = 0) ∧
    (∀ (x : Fin 3 → ℝ) (τ : ℝ), (∀ σ ∈ Icc (0 : ℝ) 1, x + (σ * τ) • Ω ∈ D) →
      u (x + τ • Ω) = u x)

-- Line integral along a loop.
-- The line integral $\oint_\gamma w \cdot dx = \int_0^1 w(\gamma(s)) \cdot \gamma'(s)\, ds$ of a
-- vector field $w$ on $\mathbb{R}^3$ along a parametrized loop $\gamma : [0, 1] \to \mathbb{R}^3$.
private def loopIntegral (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, dot3 (w (γ s)) (deriv γ s)

-- Material loop.
-- The loop $\gamma_t(s) = X(\gamma_0(s), t)$ obtained by transporting the loop $\gamma_0$ with a
-- flow map $X(a, t)$.
private def materialLoop (X : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (γ₀ : ℝ → Fin 3 → ℝ) (t : ℝ) :
    ℝ → Fin 3 → ℝ :=
  fun s => X (γ₀ s) t

-- Relative circulation.
-- The relative circulation $C(t) = \oint_{\gamma_t} u(\cdot, t) \cdot dx$ of the material loop
-- $\gamma_t$.
private def relativeCirculation (u : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (X : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (γ₀ : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  loopIntegral (fun x => u x t) (materialLoop X γ₀ t)

-- Equatorial projected area.
-- The signed area $A_e(t) = \frac{1}{2} \hat\Omega \cdot \oint_{\gamma_t} x \times dx$, with
-- $\hat\Omega = \Omega / |\Omega|$, of the projection of the material loop $\gamma_t$ onto the
-- equatorial plane (any plane orthogonal to $\Omega$).
private def equatorialArea (Ω : Fin 3 → ℝ) (X : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (γ₀ : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
    dot3 ((euclLength3 Ω)⁻¹ • Ω)
      (cross3 (materialLoop X γ₀ t s) (deriv (materialLoop X γ₀ t) s))

/-- **Bjerknes's baroclinic circulation theorem.**
For vectors of $\mathbb{R}^3$ write $a \cdot b = \sum_i a_i b_i$, $|a| = \sqrt{a \cdot a}$ and
$a \times b = (a_1 b_2 - a_2 b_1, a_2 b_0 - a_0 b_2, a_0 b_1 - a_1 b_0)$, and for a scalar field
$f$ write $\nabla f(x) = (Df(x)\, e_0, Df(x)\, e_1, Df(x)\, e_2)$. For a vector field $w$ and a
curve $\gamma$ put $\oint_\gamma w \cdot dx = \int_0^1 w(\gamma(s)) \cdot \gamma'(s)\, ds$.
Let $\Omega \in \mathbb{R}^3$ with $\Omega \neq 0$, $V \subseteq \mathbb{R}^3$ open, $J
\subseteq \mathbb{R}$ an open interval, and let $u(x, t) \in \mathbb{R}^3$ and the real
functions $p(x, t)$, $\rho(x, t)$, $\Phi(x, t)$ be jointly of class $C^1$ on $V \times J$, with
$\rho > 0$ on $V \times J$ and, for $x \in V$ and $t \in J$,
$\partial_t u + Du(\cdot, t)(x)\, u + 2\, \Omega \times u = -\rho^{-1} \nabla p(\cdot, t) -
\nabla \Phi(\cdot, t)$,
all evaluated at $(x, t)$, where $D$ and $\nabla$ act on the space variable.
Let $J' \subseteq J$ be an open interval, $t_0 \in J'$, $\gamma_0 : \mathbb{R} \to \mathbb{R}^3$
of class $C^1$ on $[0, 1]$ with $\gamma_0([0, 1]) \subseteq V$ and $\gamma_0(0) = \gamma_0(1)$,
and $X : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ such that for all $s \in [0, 1]$ and
$t \in J'$: $X(\gamma_0(s), t_0) = \gamma_0(s)$, the derivative of $\tau \mapsto X(\gamma_0(s),
\tau)$ at $t$ is $u(X(\gamma_0(s), t), t)$, and $X(\gamma_0(s), t) \in V$. Put $\gamma_t(s) =
X(\gamma_0(s), t)$, $C(t) = \oint_{\gamma_t} u(\cdot, t) \cdot dx$ and $A_e(t) = \frac{1}{2}
\int_0^1 (|\Omega|^{-1} \Omega) \cdot (\gamma_t(s) \times \gamma_t'(s))\, ds$. Then:
1.  $C$ and $A_e$ are of class $C^1$ on $J'$;
2.  $C'(t) = -\oint_{\gamma_t} \rho(\cdot, t)^{-1} \nabla p(\cdot, t) \cdot dx - 2 |\Omega|
   A_e'(t)$ for every $t \in J'$;
3.  for $t \in J'$ such that $p(\cdot, t)$ is of class $C^2$ on $V$, and every $S : \mathbb{R}^2
   \to \mathbb{R}^3$ of class $C^1$ on $[0, 1]^2$ with $S([0, 1]^2) \subseteq V$, $S(s, 0) =
   \gamma_t(s)$ and $S(s, 1) = S(0, 1)$ for $s \in [0, 1]$, and $S(0, r) = S(1, r)$ for $r \in
   [0, 1]$:
   $-\oint_{\gamma_t} \rho(\cdot, t)^{-1} \nabla p(\cdot, t) \cdot dx = \int_0^1 \int_0^1
   \rho^{-2} (\nabla \rho \times \nabla p) \cdot (\partial_s S \times \partial_r S)\, dr\, ds$,
   with $\rho$, $\nabla \rho$ and $\nabla p$ taken at time $t$ and at the point $S(s, r)$, and
   $\partial_s S$, $\partial_r S$ at $(s, r)$;
4.  if $I \subseteq \mathbb{R}$ is an open interval and $F$ is continuous and positive on $I$,
   with $p(x, t) \in I$ and $\rho(x, t) = F(p(x, t))$ for all $x \in V$ and $t \in J$, then
   $\oint_{\gamma_t} \rho(\cdot, t)^{-1} \nabla p(\cdot, t) \cdot dx = 0$ for every $t \in J'$,
   and $C + 2 |\Omega| A_e$ is constant on $J'$.

Sources:
-  V. Bjerknes, Über einen hydrodynamischen Fundamentalsatz und seine Anwendung besonders auf
  die Mechanik der Atmosphäre und des Weltmeeres, *Kongl. Svenska Vetenskaps-Akademiens
  Handlingar* 31(4) (1898), pp. 1–35, Sections 1–5 (not read; unverified).
-  J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), DOI:
  10.1007/978-1-4612-4650-3, Chapter 2 (Fundamentals), pp. 22–56, Section 2.2 (not read;
  unverified).
-  G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press
  (2017), DOI: 10.1017/9781107588417, Chapter 4 (Vorticity and Potential Vorticity), pp.
  143–170, Section 4.1 (not read; unverified).
-  J. R. Holton and G. J. Hakim, *An Introduction to Dynamic Meteorology*, 5th ed., Academic
  Press (2013), DOI: 10.1016/C2009-0-63394-8, Section 4.1 (not read; unverified). -/
public theorem_wanted bjerknes_baroclinic_circulation_theorem
    (Ω : Fin 3 → ℝ) (hΩ : Ω ≠ 0) (V : Set (Fin 3 → ℝ)) (J : Set ℝ)
    (hV : IsOpen V) (hJ : IsOpen J) (hJc : J.OrdConnected)
    (u : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (p ρ Φ : (Fin 3 → ℝ) → ℝ → ℝ)
    (hu : ContDiffOn ℝ 1 (fun z : (Fin 3 → ℝ) × ℝ => u z.1 z.2) (V ×ˢ J))
    (hp : ContDiffOn ℝ 1 (fun z : (Fin 3 → ℝ) × ℝ => p z.1 z.2) (V ×ˢ J))
    (hρ : ContDiffOn ℝ 1 (fun z : (Fin 3 → ℝ) × ℝ => ρ z.1 z.2) (V ×ˢ J))
    (hΦ : ContDiffOn ℝ 1 (fun z : (Fin 3 → ℝ) × ℝ => Φ z.1 z.2) (V ×ˢ J))
    (hρpos : ∀ x ∈ V, ∀ t ∈ J, 0 < ρ x t)
    (hmom : ∀ x ∈ V, ∀ t ∈ J,
      deriv (fun τ => u x τ) t + fderiv ℝ (fun y => u y t) x (u x t) +
          (2 : ℝ) • cross3 Ω (u x t) =
        -((ρ x t)⁻¹ • grad3 (fun y => p y t) x) - grad3 (fun y => Φ y t) x)
    (J' : Set ℝ) (hJ' : IsOpen J') (hJ'c : J'.OrdConnected) (hJ'J : J' ⊆ J)
    (t₀ : ℝ) (ht₀ : t₀ ∈ J')
    (γ₀ : ℝ → Fin 3 → ℝ) (hγ₀ : ContDiffOn ℝ 1 γ₀ (Icc 0 1))
    (hγ₀V : MapsTo γ₀ (Icc 0 1) V) (hγ₀c : γ₀ 0 = γ₀ 1)
    (X : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (hX₀ : ∀ s ∈ Icc (0 : ℝ) 1, X (γ₀ s) t₀ = γ₀ s)
    (hXode : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ J',
      HasDerivAt (fun τ => X (γ₀ s) τ) (u (X (γ₀ s) t) t) t)
    (hXV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ J', X (γ₀ s) t ∈ V) :
    ContDiffOn ℝ 1 (relativeCirculation u X γ₀) J' ∧
    ContDiffOn ℝ 1 (equatorialArea Ω X γ₀) J' ∧
    (∀ t ∈ J', deriv (relativeCirculation u X γ₀) t =
      -loopIntegral (fun x => (ρ x t)⁻¹ • grad3 (fun y => p y t) x) (materialLoop X γ₀ t) -
        2 * euclLength3 Ω * deriv (equatorialArea Ω X γ₀) t) ∧
    (∀ t ∈ J', ContDiffOn ℝ 2 (fun y => p y t) V →
      ∀ S : ℝ × ℝ → Fin 3 → ℝ,
        ContDiffOn ℝ 1 S (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
        MapsTo S (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) V →
        (∀ s ∈ Icc (0 : ℝ) 1, S (s, 0) = materialLoop X γ₀ t s) →
        (∀ r ∈ Icc (0 : ℝ) 1, S (0, r) = S (1, r)) →
        (∀ s ∈ Icc (0 : ℝ) 1, S (s, 1) = S (0, 1)) →
        -loopIntegral (fun x => (ρ x t)⁻¹ • grad3 (fun y => p y t) x) (materialLoop X γ₀ t) =
          ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1,
            dot3
              ((ρ (S (s, r)) t ^ 2)⁻¹ •
                cross3 (grad3 (fun y => ρ y t) (S (s, r))) (grad3 (fun y => p y t) (S (s, r))))
              (cross3 (fderiv ℝ S (s, r) (1, 0)) (fderiv ℝ S (s, r) (0, 1)))) ∧
    (∀ (I : Set ℝ) (F : ℝ → ℝ), IsOpen I → I.OrdConnected → ContinuousOn F I →
      (∀ σ ∈ I, 0 < F σ) → (∀ x ∈ V, ∀ t ∈ J, p x t ∈ I ∧ ρ x t = F (p x t)) →
      (∀ t ∈ J',
        loopIntegral (fun x => (ρ x t)⁻¹ • grad3 (fun y => p y t) x)
          (materialLoop X γ₀ t) = 0) ∧
      ∃ K : ℝ, ∀ t ∈ J',
        relativeCirculation u X γ₀ t + 2 * euclLength3 Ω * equatorialArea Ω X γ₀ t = K)

-- Taylor–Goldstein normal-mode problem.
-- The normal-mode problem on $[z_1, z_2]$: $\phi \in C^2([z_1, z_2]; \mathbb{C})$,
-- $\phi(z_1) = \phi(z_2) = 0$, and
-- $(U - c)(\phi'' - k^2 \phi) - U'' \phi + N^2 \phi / (U - c) = 0$ for the basic velocity $U$,
-- squared buoyancy frequency $N^2$, wavenumber $k$ and complex phase speed $c$. The equation is
-- imposed on the open interval; since $\phi \in C^2$ up to the endpoints and $U - c \neq 0$ when
-- $\operatorname{Im} c \neq 0$, this is equivalent to imposing it on the closed interval.
private def IsTaylorGoldsteinMode (U N2 : ℝ → ℝ) (z₁ z₂ k : ℝ) (c : ℂ) (φ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 φ (Icc z₁ z₂) ∧ φ z₁ = 0 ∧ φ z₂ = 0 ∧
    ∀ z ∈ Ioo z₁ z₂,
      ((U z : ℂ) - c) * (deriv (deriv φ) z - (k : ℂ) ^ 2 * φ z) -
          ((deriv (deriv U) z : ℝ) : ℂ) * φ z + (N2 z : ℂ) / ((U z : ℂ) - c) * φ z = 0

/-- **Miles–Howard stability theorem.**
For real functions $U, N^2$, reals $z_1 < z_2$ and $k$, and $c \in \mathbb{C}$, a
Taylor–Goldstein mode is a function $\phi : \mathbb{R} \to \mathbb{C}$ of class $C^2$ on $[z_1,
z_2]$ with $\phi(z_1) = \phi(z_2) = 0$ and $(U - c)(\phi'' - k^2 \phi) - U'' \phi + N^2 \phi /
(U - c) = 0$ at every point of $(z_1, z_2)$.
Let $z_1 < z_2$, $\rho_0 > 0$, $g > 0$, $U$ of class $C^2$ and $\bar\rho$ of class $C^1$ on
$[z_1, z_2]$, and $N^2(z) = -(g / \rho_0)\, \bar\rho'(z)$ for $z \in [z_1, z_2]$, where
$\bar\rho'$ and $U'$ below are derivatives within $[z_1, z_2]$ (one-sided at the endpoints). If
$U'(z)^2 / 4 \le N^2(z)$ for every $z \in [z_1, z_2]$, then for every $k > 0$ and every $c \in
\mathbb{C}$ with $\operatorname{Im} c \neq 0$, every Taylor–Goldstein mode vanishes on $[z_1,
z_2]$.

Sources:
-  L. N. Howard, Note on a paper of John W. Miles, *Journal of Fluid Mechanics* 10(4) (1961),
  pp. 509–512, DOI: 10.1017/S0022112061000317, pp. 509–512 (not read; unverified).
-  J. W. Miles, On the stability of heterogeneous shear flows, *Journal of Fluid Mechanics*
  10(4) (1961), pp. 496–508, DOI: 10.1017/S0022112061000305, pp. 496–508 (not read; unverified). -/
public theorem_wanted miles_howard_stability_theorem
    (z₁ z₂ : ℝ) (hz : z₁ < z₂) (U ρbar N2 : ℝ → ℝ) (ρ₀ g : ℝ) (hρ₀ : 0 < ρ₀) (hg : 0 < g)
    (hU : ContDiffOn ℝ 2 U (Icc z₁ z₂)) (hρbar : ContDiffOn ℝ 1 ρbar (Icc z₁ z₂))
    (hN2 : ∀ z ∈ Icc z₁ z₂, N2 z = -(g / ρ₀) * derivWithin ρbar (Icc z₁ z₂) z)
    (hMH : ∀ z ∈ Icc z₁ z₂, (1 / 4 : ℝ) * derivWithin U (Icc z₁ z₂) z ^ 2 ≤ N2 z) :
    ∀ (k : ℝ) (c : ℂ) (φ : ℝ → ℂ), 0 < k → c.im ≠ 0 →
      IsTaylorGoldsteinMode U N2 z₁ z₂ k c φ → ∀ z ∈ Icc z₁ z₂, φ z = 0

/-- **Howard's semicircle theorem.**
For real functions $U, N^2$, reals $z_1 < z_2$ and $k$, and $c \in \mathbb{C}$, a
Taylor–Goldstein mode is a function $\phi : \mathbb{R} \to \mathbb{C}$ of class $C^2$ on $[z_1,
z_2]$ with $\phi(z_1) = \phi(z_2) = 0$ and $(U - c)(\phi'' - k^2 \phi) - U'' \phi + N^2 \phi /
(U - c) = 0$ at every point of $(z_1, z_2)$.
Let $z_1 < z_2$, $U$ of class $C^2$ on $[z_1, z_2]$, $N^2$ continuous with $N^2 \ge 0$ on $[z_1,
z_2]$, and $U_{\min}$, $U_{\max}$ the least and greatest values of $U$ on $[z_1, z_2]$. If $k >
0$, $\operatorname{Im} c > 0$ and $\phi$ is a Taylor–Goldstein mode with $\phi(z) \neq 0$ for
some $z \in [z_1, z_2]$, then $(\operatorname{Re} c - (U_{\min} + U_{\max})/2)^2 +
(\operatorname{Im} c)^2 \le ((U_{\max} - U_{\min})/2)^2$, $U_{\min} < \operatorname{Re} c <
U_{\max}$ and $\operatorname{Im} c \le (U_{\max} - U_{\min})/2$.

Sources:
-  L. N. Howard, Note on a paper of John W. Miles, *Journal of Fluid Mechanics* 10(4) (1961),
  pp. 509–512, DOI: 10.1017/S0022112061000317, pp. 509–512 (not read; unverified). -/
public theorem_wanted howard_semicircle_theorem
    (z₁ z₂ : ℝ) (hz : z₁ < z₂) (U N2 : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 U (Icc z₁ z₂)) (hN2c : ContinuousOn N2 (Icc z₁ z₂))
    (hN2 : ∀ z ∈ Icc z₁ z₂, 0 ≤ N2 z) (Umin Umax : ℝ)
    (hmin : IsLeast (U '' Icc z₁ z₂) Umin) (hmax : IsGreatest (U '' Icc z₁ z₂) Umax)
    (k : ℝ) (hk : 0 < k) (c : ℂ) (hc : 0 < c.im) (φ : ℝ → ℂ)
    (hφ : IsTaylorGoldsteinMode U N2 z₁ z₂ k c φ) (hφ0 : ∃ z ∈ Icc z₁ z₂, φ z ≠ 0) :
    (c.re - (Umin + Umax) / 2) ^ 2 + c.im ^ 2 ≤ ((Umax - Umin) / 2) ^ 2 ∧
      Umin < c.re ∧ c.re < Umax ∧ c.im ≤ (Umax - Umin) / 2

-- Rayleigh–Kuo normal-mode problem.
-- The normal-mode problem on the $\beta$-plane channel $[y_1, y_2]$:
-- $\phi \in C^2([y_1, y_2]; \mathbb{C})$, $\phi(y_1) = \phi(y_2) = 0$, and
-- $(U - c)(\phi'' - k^2 \phi) + (\beta - U'') \phi = 0$ for the basic zonal flow $U$, wavenumber
-- $k$ and complex phase speed $c$. The equation is imposed on the open interval, which is
-- equivalent to the closed interval since $\phi \in C^2$ up to the walls.
private def IsRayleighKuoMode (U : ℝ → ℝ) (β y₁ y₂ k : ℝ) (c : ℂ) (φ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 φ (Icc y₁ y₂) ∧ φ y₁ = 0 ∧ φ y₂ = 0 ∧
    ∀ y ∈ Ioo y₁ y₂,
      ((U y : ℂ) - c) * (deriv (deriv φ) y - (k : ℂ) ^ 2 * φ y) +
          ((β - deriv (deriv U) y : ℝ) : ℂ) * φ y = 0

/-- **Kuo's beta-plane barotropic instability criterion.**
For a real function $U$, reals $\beta$, $y_1 < y_2$ and $k$, and $c \in \mathbb{C}$, a
Rayleigh–Kuo mode is a function $\phi : \mathbb{R} \to \mathbb{C}$ of class $C^2$ on $[y_1,
y_2]$ with $\phi(y_1) = \phi(y_2) = 0$ and $(U - c)(\phi'' - k^2 \phi) + (\beta - U'') \phi = 0$
at every point of $(y_1, y_2)$.
Let $y_1 < y_2$, $\beta \in \mathbb{R}$ and $U$ of class $C^2$ on $[y_1, y_2]$. If $k > 0$,
$\operatorname{Im} c \neq 0$ and $\phi$ is a Rayleigh–Kuo mode with $\phi(y) \neq 0$ for some $y
\in [y_1, y_2]$, then there are $y_+, y_- \in (y_1, y_2)$ with $\beta - U''(y_+) > 0$ and
$\beta - U''(y_-) < 0$, and there is $y_s \in (y_1, y_2)$ with $\beta - U''(y_s) = 0$.

Sources:
-  H.-L. Kuo, Dynamic instability of two-dimensional nondivergent flow in a barotropic
  atmosphere, *Journal of Meteorology* 6(2) (1949), pp. 105–122, DOI:
  10.1175/1520-0469(1949)006<0105:DIOTDN>2.0.CO;2, Section 3, eqs. (8)–(11) (not read;
  unverified).
-  J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), DOI:
  10.1007/978-1-4612-4650-3, Chapter 7 (Instability Theory), pp. 490–623, Section 7.4 (not read;
  unverified). -/
public theorem_wanted kuo_barotropic_instability_criterion
    (y₁ y₂ β : ℝ) (hy : y₁ < y₂) (U : ℝ → ℝ) (hU : ContDiffOn ℝ 2 U (Icc y₁ y₂))
    (k : ℝ) (hk : 0 < k) (c : ℂ) (hc : c.im ≠ 0) (φ : ℝ → ℂ)
    (hφ : IsRayleighKuoMode U β y₁ y₂ k c φ) (hφ0 : ∃ y ∈ Icc y₁ y₂, φ y ≠ 0) :
    (∃ yp ∈ Ioo y₁ y₂, ∃ ym ∈ Ioo y₁ y₂,
      0 < β - deriv (deriv U) yp ∧ β - deriv (deriv U) ym < 0) ∧
    ∃ ys ∈ Ioo y₁ y₂, β - deriv (deriv U) ys = 0

/-- **Fjørtoft's shear instability theorem.**
For a real function $U$, reals $\beta$, $y_1 < y_2$ and $k$, and $c \in \mathbb{C}$, a
Rayleigh–Kuo mode is a function $\phi : \mathbb{R} \to \mathbb{C}$ of class $C^2$ on $[y_1,
y_2]$ with $\phi(y_1) = \phi(y_2) = 0$ and $(U - c)(\phi'' - k^2 \phi) + (\beta - U'') \phi = 0$
at every point of $(y_1, y_2)$.
Let $y_1 < y_2$, $\beta \in \mathbb{R}$ and $U$ of class $C^2$ on $[y_1, y_2]$. If $k > 0$,
$\operatorname{Im} c \neq 0$ and $\phi$ is a Rayleigh–Kuo mode with $\phi(y) \neq 0$ for some $y
\in [y_1, y_2]$, then:
1.  for every $\gamma \in \mathbb{R}$ there is $y \in (y_1, y_2)$ with $(U(y) - \gamma)(\beta -
   U''(y)) > 0$;
2.  for every $y_s \in (y_1, y_2)$ with $\beta - U''(y_s) = 0$ there is $y \in (y_1, y_2)$ with
   $(U(y) - U(y_s))(\beta - U''(y)) > 0$.

Sources:
-  R. Fjørtoft, Application of integral theorems in deriving criteria of stability for laminar
  flows and for the baroclinic circular vortex, *Geofysiske Publikasjoner* 17(6) (1950), pp.
  1–52, Section 3 (not read; unverified).
-  P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press
  (2004), DOI: 10.1017/CBO9780511616938, Chapter 4 (Parallel shear flows), pp. 124–250, Section
  22, pp. 132–134 (not read; unverified).
-  J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), DOI:
  10.1007/978-1-4612-4650-3, Chapter 7 (Instability Theory), pp. 490–623, Section 7.4 (not read;
  unverified). -/
public theorem_wanted fjortoft_shear_instability_theorem
    (y₁ y₂ β : ℝ) (hy : y₁ < y₂) (U : ℝ → ℝ) (hU : ContDiffOn ℝ 2 U (Icc y₁ y₂))
    (k : ℝ) (hk : 0 < k) (c : ℂ) (hc : c.im ≠ 0) (φ : ℝ → ℂ)
    (hφ : IsRayleighKuoMode U β y₁ y₂ k c φ) (hφ0 : ∃ y ∈ Icc y₁ y₂, φ y ≠ 0) :
    (∀ γ : ℝ, ∃ y ∈ Ioo y₁ y₂, 0 < (U y - γ) * (β - deriv (deriv U) y)) ∧
    ∀ ys ∈ Ioo y₁ y₂, β - deriv (deriv U) ys = 0 →
      ∃ y ∈ Ioo y₁ y₂, 0 < (U y - U ys) * (β - deriv (deriv U) y)

end

end WantedExt.EarthScience.RotatingStratifiedShearStabilityWanted
