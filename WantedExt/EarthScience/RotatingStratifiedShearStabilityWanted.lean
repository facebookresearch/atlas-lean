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

Formal target statements for six classical results of geophysical fluid dynamics:

1. **Taylor–Proudman theorem** (Hough 1897; Proudman 1916; Taylor 1917): in steady
   geostrophic–hydrostatic balance of a barotropic incompressible fluid in uniform rotation,
   `(Ω · ∇) u = 0`.
2. **Bjerknes's baroclinic circulation theorem** (Bjerknes 1898): the relative circulation of a
   material loop changes at the rate of the solenoidal integral minus `2 |Ω|` times the rate of
   change of the equatorial projected area.
3. **Miles–Howard stability theorem** (Miles 1961; Howard 1961): no growing Taylor–Goldstein
   normal mode when `N² ≥ U'² / 4`.
4. **Howard's semicircle theorem** (Howard 1961): unstable eigenvalues lie in the semicircle
   on the range of `U`.
5. **Kuo's barotropic instability criterion** (Kuo 1949): `β - U''` must change sign.
6. **Fjørtoft's shear instability theorem** (Fjørtoft 1950): `(U - γ)(β - U'')` must be
   positive somewhere for every real `γ`.

Vectors of `ℝ³` are modelled as `Fin 3 → ℝ`; the Euclidean dot and cross products are written
out explicitly, so the (sup) norm of `Fin 3 → ℝ` never enters a statement.
-/

set_option autoImplicit false

@[expose] public section

open Set

namespace WantedExt.EarthScience.RotatingStratifiedShearStabilityWanted

noncomputable section

/-- **Euclidean dot product.**
The dot product $a \cdot b = a_0 b_0 + a_1 b_1 + a_2 b_2$ of two vectors of $\mathbb{R}^3$,
with coordinates indexed by $0, 1, 2$. -/
def dot3 (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, a i * b i

/-- **Cross product.**
The cross product $a \times b = (a_1 b_2 - a_2 b_1, a_2 b_0 - a_0 b_2, a_0 b_1 - a_1 b_0)$ of two
vectors of $\mathbb{R}^3$. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- **Euclidean length.**
The Euclidean length $|a| = \sqrt{a \cdot a}$ of a vector $a \in \mathbb{R}^3$. -/
def euclLength3 (a : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (dot3 a a)

/-- **Gradient in three dimensions.**
The gradient $\nabla f(x) = (\partial_0 f(x), \partial_1 f(x), \partial_2 f(x))$ of a scalar
field $f$ on $\mathbb{R}^3$, where $\partial_i f(x) = Df(x)\, e_i$ is the derivative of $f$ in
the $i$-th coordinate direction. -/
def grad3 (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ f x (Pi.single i 1)

/-- **Divergence in three dimensions.**
The divergence $\nabla \cdot u(x) = \sum_i \partial_i u_i(x)$ of a vector field $u$ on
$\mathbb{R}^3$. -/
def div3 (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ u x (Pi.single i 1) i

/-- **Taylor–Proudman theorem.**
Let $D \subseteq \mathbb{R}^3$ be open (coordinates of a frame rotating with constant angular
velocity $\Omega \in \mathbb{R}^3$), $u \in C^1(D; \mathbb{R}^3)$ the relative velocity,
$p \in C^2(D)$ the pressure, $\Phi \in C^2(D)$ the geopotential and $\rho$ the density. Assume
1. incompressibility $\nabla \cdot u = 0$ in $D$;
2. barotropy: there are an open interval $I \supseteq p(D)$ and $F \in C^1(I; (0, \infty))$
   with $\rho = F \circ p$ in $D$ (so $\rho > 0$; constant density is the case of constant $F$);
3. the steady inviscid rotating balance with advection neglected (the leading-order balance
   of the steady Euler equations as the Rossby number tends to $0$):
   $2\, \Omega \times u = -\frac{1}{\rho} \nabla p - \nabla \Phi$ in $D$.

Then $(\Omega \cdot \nabla) u = Du(x)\, \Omega = 0$ at every $x \in D$. Consequently every
component of $u$ is constant along each segment
$\{x + \sigma \tau \Omega : \sigma \in [0, 1]\}$ parallel to the rotation axis contained in $D$;
for $\Omega = \Omega_0 e_z$ with $\Omega_0 \neq 0$ this is $\partial u / \partial z = 0$.

Sources: S. S. Hough, *On the application of harmonic analysis to the dynamical theory of the
tides. Part I*, Philosophical Transactions of the Royal Society of London A 189 (1897);
J. Proudman, *On the motion of solids in a liquid possessing vorticity*, Proceedings of the
Royal Society of London A 92 (1916); G. I. Taylor, *Motion of solids in fluids when the flow is
not irrotational*, Proceedings of the Royal Society of London A 93 (1917); J. Pedlosky,
*Geophysical Fluid Dynamics*, 2nd ed., Springer (1987); G. K. Vallis, *Atmospheric and Oceanic
Fluid Dynamics*, 2nd ed., Cambridge University Press (2017). -/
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

/-- **Line integral along a loop.**
The line integral $\oint_\gamma w \cdot dx = \int_0^1 w(\gamma(s)) \cdot \gamma'(s)\, ds$ of a
vector field $w$ on $\mathbb{R}^3$ along a parametrized loop $\gamma : [0, 1] \to \mathbb{R}^3$. -/
def loopIntegral (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, dot3 (w (γ s)) (deriv γ s)

/-- **Material loop.**
The loop $\gamma_t(s) = X(\gamma_0(s), t)$ obtained by transporting the loop $\gamma_0$ with a
flow map $X(a, t)$. -/
def materialLoop (X : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (γ₀ : ℝ → Fin 3 → ℝ) (t : ℝ) :
    ℝ → Fin 3 → ℝ :=
  fun s => X (γ₀ s) t

/-- **Relative circulation.**
The relative circulation $C(t) = \oint_{\gamma_t} u(\cdot, t) \cdot dx$ of the material loop
$\gamma_t$. -/
def relativeCirculation (u : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (X : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) (γ₀ : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  loopIntegral (fun x => u x t) (materialLoop X γ₀ t)

/-- **Equatorial projected area.**
The signed area $A_e(t) = \frac{1}{2} \hat\Omega \cdot \oint_{\gamma_t} x \times dx$, with
$\hat\Omega = \Omega / |\Omega|$, of the projection of the material loop $\gamma_t$ onto the
equatorial plane (any plane orthogonal to $\Omega$). -/
def equatorialArea (Ω : Fin 3 → ℝ) (X : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (γ₀ : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
    dot3 ((euclLength3 Ω)⁻¹ • Ω)
      (cross3 (materialLoop X γ₀ t s) (deriv (materialLoop X γ₀ t) s))

/-- **Bjerknes's baroclinic circulation theorem.**
Let the frame rotate with constant angular velocity $\Omega \neq 0$, $|\Omega|$ its Euclidean
length. Let $V \subseteq \mathbb{R}^3$ be open, $J \subseteq \mathbb{R}$ an open interval, and let
$u \in C^1(V \times J; \mathbb{R}^3)$, $p \in C^1$, $\rho \in C^1(V \times J; (0, \infty))$ and
$\Phi \in C^1$ satisfy the inviscid rotating momentum equation
$\partial_t u + (u \cdot \nabla) u + 2\, \Omega \times u = -\frac{1}{\rho} \nabla p - \nabla \Phi$
in $V \times J$. Fix an open interval $J' \subseteq J$, a time $t_0 \in J'$, a $C^1$ closed curve
$\gamma_0 : [0, 1] \to V$ with $\gamma_0(0) = \gamma_0(1)$, and the flow map $X$ of $u$ along it
($\partial_t X(\gamma_0(s), t) = u(X(\gamma_0(s), t), t)$, $X(\gamma_0(s), t_0) = \gamma_0(s)$)
with the material loop $\gamma_t = X(\gamma_0(\cdot), t)$ in $V$ for $t \in J'$. Then:
1. $C(t) = \oint_{\gamma_t} u \cdot dx$ and
   $A_e(t) = \frac{1}{2} \hat\Omega \cdot \oint_{\gamma_t} x \times dx$ are $C^1$ on $J'$;
2. $\frac{dC}{dt} = -\oint_{\gamma_t} \frac{1}{\rho} \nabla p \cdot dx - 2 |\Omega| \frac{dA_e}{dt}$
   on $J'$;
3. (Stokes form) if $p(\cdot, t) \in C^2(V)$ and $\gamma_t$ is the positively oriented boundary
   of the oriented surface $S : [0, 1]^2 \to V$ (of class $C^1$, with $S(s, 0) = \gamma_t(s)$,
   $S(0, r) = S(1, r)$, $S(\cdot, 1)$ constant, and normal
   $n\, dS = \partial_s S \times \partial_r S\, ds\, dr$), then
   $-\oint_{\gamma_t} \frac{1}{\rho} \nabla p \cdot dx =
   \iint \frac{\nabla \rho \times \nabla p}{\rho^2} \cdot n\, dS$;
4. (barotropic case) if $\rho = F(p)$ for a positive continuous $F$ on an open interval
   containing the values of $p$, the solenoidal term vanishes and the absolute circulation
   $C + 2 |\Omega| A_e$ is constant on $J'$.

Sources: V. Bjerknes, *Über einen hydrodynamischen Fundamentalsatz und seine Anwendung
besonders auf die Mechanik der Atmosphäre und des Weltmeeres*, Kongliga Svenska
Vetenskaps-Akademiens Handlingar 31 (1898); J. R. Holton and G. J. Hakim, *An Introduction to
Dynamic Meteorology*, 5th ed., Academic Press (2013); J. Pedlosky, *Geophysical Fluid
Dynamics*, 2nd ed., Springer (1987); G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*,
2nd ed., Cambridge University Press (2017). -/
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

/-- **Taylor–Goldstein normal-mode problem.**
The normal-mode problem on $[z_1, z_2]$: $\phi \in C^2([z_1, z_2]; \mathbb{C})$,
$\phi(z_1) = \phi(z_2) = 0$, and
$(U - c)(\phi'' - k^2 \phi) - U'' \phi + N^2 \phi / (U - c) = 0$ for the basic velocity $U$,
squared buoyancy frequency $N^2$, wavenumber $k$ and complex phase speed $c$. The equation is
imposed on the open interval; since $\phi \in C^2$ up to the endpoints and $U - c \neq 0$ when
$\operatorname{Im} c \neq 0$, this is equivalent to imposing it on the closed interval. -/
def IsTaylorGoldsteinMode (U N2 : ℝ → ℝ) (z₁ z₂ k : ℝ) (c : ℂ) (φ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 φ (Icc z₁ z₂) ∧ φ z₁ = 0 ∧ φ z₂ = 0 ∧
    ∀ z ∈ Ioo z₁ z₂,
      ((U z : ℂ) - c) * (deriv (deriv φ) z - (k : ℂ) ^ 2 * φ z) -
          ((deriv (deriv U) z : ℝ) : ℂ) * φ z + (N2 z : ℂ) / ((U z : ℂ) - c) * φ z = 0

/-- **Miles–Howard stability theorem.**
Let $z_1 < z_2$, $U \in C^2([z_1, z_2])$ the basic velocity of an inviscid, non-diffusive
Boussinesq fluid between rigid plates, $\bar\rho \in C^1([z_1, z_2])$ the basic density,
$\rho_0 > 0$, $g > 0$, and $N^2 = -(g / \rho_0)\, d\bar\rho / dz$. If the Miles–Howard condition
$N(z)^2 \ge U'(z)^2 / 4$ holds for all $z \in [z_1, z_2]$ (so $N^2 \ge 0$ and
$\mathrm{Ri} \ge 1/4$ wherever $U' \neq 0$), then for every $k > 0$ and every $c \in \mathbb{C}$
with $\operatorname{Im} c \neq 0$, the only solution of the Taylor–Goldstein problem is
$\phi \equiv 0$; hence there is no exponentially growing normal mode. Derivatives at the
endpoints are one-sided, taken within $[z_1, z_2]$.

Sources: J. W. Miles, *On the stability of heterogeneous shear flows*, Journal of Fluid
Mechanics 10 (1961); L. N. Howard, *Note on a paper of John W. Miles*, Journal of Fluid
Mechanics 10 (1961); G. I. Taylor, Proceedings of the Royal Society of London A 132 (1931);
S. Goldstein, Proceedings of the Royal Society of London A 132 (1931); P. G. Drazin and
W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press (2004). -/
public theorem_wanted miles_howard_stability_theorem
    (z₁ z₂ : ℝ) (hz : z₁ < z₂) (U ρbar N2 : ℝ → ℝ) (ρ₀ g : ℝ) (hρ₀ : 0 < ρ₀) (hg : 0 < g)
    (hU : ContDiffOn ℝ 2 U (Icc z₁ z₂)) (hρbar : ContDiffOn ℝ 1 ρbar (Icc z₁ z₂))
    (hN2 : ∀ z ∈ Icc z₁ z₂, N2 z = -(g / ρ₀) * derivWithin ρbar (Icc z₁ z₂) z)
    (hMH : ∀ z ∈ Icc z₁ z₂, (1 / 4 : ℝ) * derivWithin U (Icc z₁ z₂) z ^ 2 ≤ N2 z) :
    ∀ (k : ℝ) (c : ℂ) (φ : ℝ → ℂ), 0 < k → c.im ≠ 0 →
      IsTaylorGoldsteinMode U N2 z₁ z₂ k c φ → ∀ z ∈ Icc z₁ z₂, φ z = 0

/-- **Howard's semicircle theorem.**
Let $z_1 < z_2$, $U \in C^2([z_1, z_2])$, $N^2 \in C([z_1, z_2])$ with static stability
$N^2 \ge 0$, and $U_{\min} = \min U$, $U_{\max} = \max U$ on $[z_1, z_2]$. If $k > 0$,
$c = c_r + i c_i \in \mathbb{C}$ with $c_i > 0$, and $\phi \not\equiv 0$ solves the
Taylor–Goldstein problem, then
$(c_r - (U_{\min} + U_{\max})/2)^2 + c_i^2 \le ((U_{\max} - U_{\min})/2)^2$; consequently
$U_{\min} < c_r < U_{\max}$ and $c_i \le (U_{\max} - U_{\min})/2$. The case $N^2 \equiv 0$ is
the Rayleigh equation.

Sources: L. N. Howard, *Note on a paper of John W. Miles*, Journal of Fluid Mechanics 10
(1961); J. W. Miles, *On the stability of heterogeneous shear flows*, Journal of Fluid
Mechanics 10 (1961); P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge
University Press (2004). -/
public theorem_wanted howard_semicircle_theorem
    (z₁ z₂ : ℝ) (hz : z₁ < z₂) (U N2 : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 U (Icc z₁ z₂)) (hN2c : ContinuousOn N2 (Icc z₁ z₂))
    (hN2 : ∀ z ∈ Icc z₁ z₂, 0 ≤ N2 z) (Umin Umax : ℝ)
    (hmin : IsLeast (U '' Icc z₁ z₂) Umin) (hmax : IsGreatest (U '' Icc z₁ z₂) Umax)
    (k : ℝ) (hk : 0 < k) (c : ℂ) (hc : 0 < c.im) (φ : ℝ → ℂ)
    (hφ : IsTaylorGoldsteinMode U N2 z₁ z₂ k c φ) (hφ0 : ∃ z ∈ Icc z₁ z₂, φ z ≠ 0) :
    (c.re - (Umin + Umax) / 2) ^ 2 + c.im ^ 2 ≤ ((Umax - Umin) / 2) ^ 2 ∧
      Umin < c.re ∧ c.re < Umax ∧ c.im ≤ (Umax - Umin) / 2

/-- **Rayleigh–Kuo normal-mode problem.**
The normal-mode problem on the $\beta$-plane channel $[y_1, y_2]$:
$\phi \in C^2([y_1, y_2]; \mathbb{C})$, $\phi(y_1) = \phi(y_2) = 0$, and
$(U - c)(\phi'' - k^2 \phi) + (\beta - U'') \phi = 0$ for the basic zonal flow $U$, wavenumber
$k$ and complex phase speed $c$. The equation is imposed on the open interval, which is
equivalent to the closed interval since $\phi \in C^2$ up to the walls. -/
def IsRayleighKuoMode (U : ℝ → ℝ) (β y₁ y₂ k : ℝ) (c : ℂ) (φ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 φ (Icc y₁ y₂) ∧ φ y₁ = 0 ∧ φ y₂ = 0 ∧
    ∀ y ∈ Ioo y₁ y₂,
      ((U y : ℂ) - c) * (deriv (deriv φ) y - (k : ℂ) ^ 2 * φ y) +
          ((β - deriv (deriv U) y : ℝ) : ℂ) * φ y = 0

/-- **Kuo's beta-plane barotropic instability criterion.**
Let $y_1 < y_2$, $\beta \in \mathbb{R}$ (Coriolis parameter $f = f_0 + \beta y$; $f_0$ does not
enter the problem), and $U \in C^2([y_1, y_2])$ a basic zonal flow of inviscid nondivergent
barotropic flow between rigid walls; $\beta - U''$ is the meridional gradient of basic absolute
vorticity. If for some $k > 0$ there are $c$ with $\operatorname{Im} c \neq 0$ and a solution
$\phi \not\equiv 0$ of the Rayleigh–Kuo problem, then there are $y_+, y_- \in (y_1, y_2)$ with
$\beta - U''(y_+) > 0 > \beta - U''(y_-)$, hence $\beta - U''(y_s) = 0$ for some
$y_s \in (y_1, y_2)$. For $\beta = 0$ this is Rayleigh's inflection-point criterion.

Sources: H.-L. Kuo, *Dynamic instability of two-dimensional nondivergent flow in a barotropic
atmosphere*, Journal of Meteorology 6 (1949); Lord Rayleigh, *On the stability, or
instability, of certain fluid motions*, Proceedings of the London Mathematical Society 11
(1880); J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987); G. K. Vallis,
*Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017). -/
public theorem_wanted kuo_barotropic_instability_criterion
    (y₁ y₂ β : ℝ) (hy : y₁ < y₂) (U : ℝ → ℝ) (hU : ContDiffOn ℝ 2 U (Icc y₁ y₂))
    (k : ℝ) (hk : 0 < k) (c : ℂ) (hc : c.im ≠ 0) (φ : ℝ → ℂ)
    (hφ : IsRayleighKuoMode U β y₁ y₂ k c φ) (hφ0 : ∃ y ∈ Icc y₁ y₂, φ y ≠ 0) :
    (∃ yp ∈ Ioo y₁ y₂, ∃ ym ∈ Ioo y₁ y₂,
      0 < β - deriv (deriv U) yp ∧ β - deriv (deriv U) ym < 0) ∧
    ∃ ys ∈ Ioo y₁ y₂, β - deriv (deriv U) ys = 0

/-- **Fjørtoft's shear instability theorem.**
Under the hypotheses of Kuo's criterion ($y_1 < y_2$, $\beta \in \mathbb{R}$,
$U \in C^2([y_1, y_2])$, $k > 0$, $\operatorname{Im} c \neq 0$, and a nontrivial solution $\phi$
of the Rayleigh–Kuo problem), for every real $\gamma$ there is $y \in (y_1, y_2)$ with
$(U(y) - \gamma)(\beta - U''(y)) > 0$. In particular, for every $y_s \in (y_1, y_2)$ with
$\beta - U''(y_s) = 0$ and $U_s = U(y_s)$, there is $y \in (y_1, y_2)$ with
$(U(y) - U_s)(\beta - U''(y)) > 0$; for $\beta = 0$ this is Fjørtoft's condition
$U''(U - U_s) < 0$ somewhere.

Sources: R. Fjørtoft, *Application of integral theorems in deriving criteria of stability for
laminar flows and for the baroclinic circular vortex*, Geofysiske Publikasjoner 17 (1950);
H.-L. Kuo, Journal of Meteorology 6 (1949); P. G. Drazin and W. H. Reid, *Hydrodynamic
Stability*, 2nd ed., Cambridge University Press (2004); G. K. Vallis, *Atmospheric and Oceanic
Fluid Dynamics*, 2nd ed., Cambridge University Press (2017). -/
public theorem_wanted fjortoft_shear_instability_theorem
    (y₁ y₂ β : ℝ) (hy : y₁ < y₂) (U : ℝ → ℝ) (hU : ContDiffOn ℝ 2 U (Icc y₁ y₂))
    (k : ℝ) (hk : 0 < k) (c : ℂ) (hc : c.im ≠ 0) (φ : ℝ → ℂ)
    (hφ : IsRayleighKuoMode U β y₁ y₂ k c φ) (hφ0 : ∃ y ∈ Icc y₁ y₂, φ y ≠ 0) :
    (∀ γ : ℝ, ∃ y ∈ Ioo y₁ y₂, 0 < (U y - γ) * (β - deriv (deriv U) y)) ∧
    ∀ ys ∈ Ioo y₁ y₂, β - deriv (deriv U) ys = 0 →
      ∃ y ∈ Ioo y₁ y₂, 0 < (U y - U ys) * (β - deriv (deriv U) y)

end

end WantedExt.EarthScience.RotatingStratifiedShearStabilityWanted
