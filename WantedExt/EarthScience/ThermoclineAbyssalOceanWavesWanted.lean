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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Thermocline, abyssal and ocean wave dynamics

Formal target statements for seven results of ocean circulation and ocean-wave theory:

1. Rhines–Young homogenization of potential vorticity within closed geostrophic contours;
2. the Luyten–Pedlosky–Stommel ventilated thermocline;
3. the Stommel–Arons abyssal circulation;
4. the Paparella–Young bound for horizontal convection;
5. Stern's salt-finger instability criterion;
6. Hasselmann's four-wave kinetic equation (conservation laws, H-theorem, KZ spectra);
7. the Carrier–Greenspan hodograph solution of shallow-water run-up on a sloping beach.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.ThermoclineAbyssalOceanWavesWanted

noncomputable section

/-! ## Rhines–Young potential vorticity homogenization -/

/-- **Partial derivative in the first coordinate.**
The partial derivative $\partial_x f$ of $f : \mathbb{R}^2 \to \mathbb{R}$. -/
def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => f (s, p.2)) p.1

/-- **Partial derivative in the second coordinate.**
The partial derivative $\partial_y f$ of $f : \mathbb{R}^2 \to \mathbb{R}$. -/
def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => f (p.1, s)) p.2

/-- **Planar Jacobian.**
The Jacobian $J(A, B) = \partial_x A \, \partial_y B - \partial_y A \, \partial_x B$. -/
def jac (A B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := dx A p * dy B p - dy A p * dx B p

/-- **Diffusion term.**
The diffusion term
$\nabla \cdot (\kappa \nabla q) =
\partial_x (\kappa \partial_x q) + \partial_y (\kappa \partial_y q)$. -/
def divKappaGrad (κ q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dx (fun r => κ r * dx q r) p + dy (fun r => κ r * dy q r) p

/-- **Nested closed streamlines.**
Nested closed streamlines of $\psi_0$ filling $R$: for each level $c$ in an open interval
$(c_{\mathrm{lo}}, c_{\mathrm{hi}})$, the level set $\{\psi_0 = c\} \cap R$ is a single $C^1$
simple closed curve $\gamma_c$ of period $T_c > 0$, positively oriented around the bounded open
region $A_c$ it bounds, and the regions $A_c$ are nested. -/
structure NestedClosedStreamlines (ψ₀ : ℝ × ℝ → ℝ) (R : Set (ℝ × ℝ)) where
  lo : ℝ
  hi : ℝ
  lo_lt_hi : lo < hi
  loop : ℝ → ℝ → ℝ × ℝ
  period : ℝ → ℝ
  inner : ℝ → Set (ℝ × ℝ)
  period_pos : ∀ c ∈ Ioo lo hi, 0 < period c
  loop_smooth : ∀ c ∈ Ioo lo hi, ContDiff ℝ 1 (loop c)
  loop_periodic : ∀ c ∈ Ioo lo hi, Function.Periodic (loop c) (period c)
  loop_injOn : ∀ c ∈ Ioo lo hi, InjOn (loop c) (Ico 0 (period c))
  level_set : ∀ c ∈ Ioo lo hi, {p ∈ R | ψ₀ p = c} = range (loop c)
  R_eq : R = ⋃ c ∈ Ioo lo hi, range (loop c)
  inner_open : ∀ c ∈ Ioo lo hi, IsOpen (inner c)
  inner_bounded : ∀ c ∈ Ioo lo hi, Bornology.IsBounded (inner c)
  inner_frontier : ∀ c ∈ Ioo lo hi, frontier (inner c) = range (loop c)
  positive_orientation : ∀ c ∈ Ioo lo hi,
    (volume (inner c)).toReal = (1 / 2) * ∫ t in (0 : ℝ)..period c,
      ((loop c t).1 * deriv (fun s => (loop c s).2) t -
        (loop c t).2 * deriv (fun s => (loop c s).1) t)
  nested : ∀ c ∈ Ioo lo hi, ∀ c' ∈ Ioo lo hi, inner c ⊆ inner c' ∨ inner c' ⊆ inner c

/-- **Outward diffusive flux.**
The outward diffusive flux
$\oint_C \kappa \nabla \psi_0 \cdot n \, ds =
\int_0^T \kappa (\partial_x \psi_0 \, y' - \partial_y \psi_0 \, x') \, dt$
around a positively oriented loop $\gamma = (x, y)$ of period $T$. -/
def outwardFlux (κ ψ₀ : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, κ (γ t) * (dx ψ₀ (γ t) * deriv (fun s => (γ s).2) t -
    dy ψ₀ (γ t) * deriv (fun s => (γ s).1) t)

/-- **Rhines–Young potential vorticity homogenization theorem.**
Let $J(\psi_\varepsilon, q_\varepsilon) =
\varepsilon (\nabla \cdot (\kappa \nabla q_\varepsilon) + F)$ with $\kappa > 0$ smooth, and
smooth expansions $\psi_\varepsilon = \psi_0 + \varepsilon \psi_1 + \varepsilon^2 r_\varepsilon$,
$q_\varepsilon = q_0 + \varepsilon q_1 + \varepsilon^2 s_\varepsilon$ whose remainders have
derivatives up to order two bounded uniformly in $\varepsilon$ at each point. On a region $R$
of nested closed streamlines of $\psi_0$ with $\nabla \psi_0 \neq 0$: (i) $q_0 = Q(\psi_0)$
with $Q$ of class $C^1$; (ii) for every closed streamline $C$,
$Q'(\psi_0) \oint_C \kappa \nabla \psi_0 \cdot n \, ds = -\iint_{A(C)} F \, dA$; (iii) if
$F = 0$ on the regions enclosed by streamlines of $R$, then $q_0$ is constant on $R$.

Sources: P. B. Rhines and W. R. Young, *Homogenization of potential vorticity in planetary
gyres*, J. Fluid Mech. 122 (1982); P. B. Rhines and W. R. Young, J. Mar. Res. 40 (1982);
G. K. Batchelor, J. Fluid Mech. 1 (1956); J. Pedlosky, *Ocean Circulation Theory* (1996). -/
public theorem_wanted rhines_young_pv_homogenization
    (κ F ψ₀ ψ₁ q₀ q₁ : ℝ × ℝ → ℝ) (ψ q rψ rq : ℝ → ℝ × ℝ → ℝ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hκ : ContDiff ℝ 2 κ) (hκpos : ∀ p, 0 < κ p) (hF : ContDiff ℝ 1 F)
    (hψ₀ : ContDiff ℝ 3 ψ₀) (hψ₁ : ContDiff ℝ 3 ψ₁)
    (hq₀ : ContDiff ℝ 3 q₀) (hq₁ : ContDiff ℝ 3 q₁)
    (hrψ : ∀ ε ∈ Ioo 0 ε₀, ContDiff ℝ 2 (rψ ε)) (hrq : ∀ ε ∈ Ioo 0 ε₀, ContDiff ℝ 2 (rq ε))
    (hbound : ∀ p, ∃ M : ℝ, ∀ ε ∈ Ioo 0 ε₀, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (rψ ε) p‖ ≤ M ∧ ‖iteratedFDeriv ℝ j (rq ε) p‖ ≤ M)
    (hψexp : ∀ ε ∈ Ioo 0 ε₀, ∀ p, ψ ε p = ψ₀ p + ε * ψ₁ p + ε ^ 2 * rψ ε p)
    (hqexp : ∀ ε ∈ Ioo 0 ε₀, ∀ p, q ε p = q₀ p + ε * q₁ p + ε ^ 2 * rq ε p)
    (heq : ∀ ε ∈ Ioo 0 ε₀, ∀ p,
      jac (ψ ε) (q ε) p = ε * (divKappaGrad κ (q ε) p + F p))
    (R : Set (ℝ × ℝ)) (hR : IsOpen R) (hgrad : ∀ p ∈ R, dx ψ₀ p ≠ 0 ∨ dy ψ₀ p ≠ 0)
    (S : NestedClosedStreamlines ψ₀ R) :
    ∃ Q : ℝ → ℝ, ContDiffOn ℝ 1 Q (Ioo S.lo S.hi) ∧
      (∀ p ∈ R, q₀ p = Q (ψ₀ p)) ∧
      (∀ c ∈ Ioo S.lo S.hi,
        deriv Q c * outwardFlux κ ψ₀ (S.loop c) (S.period c) = -∫ p in S.inner c, F p) ∧
      ((∀ p ∈ ⋃ c ∈ Ioo S.lo S.hi, S.inner c, F p = 0) →
        ∃ qstar : ℝ, ∀ p ∈ R, q₀ p = qstar)

/-! ## Luyten–Pedlosky–Stommel ventilated thermocline -/

/-- **Ekman-pumping depth scale.**
The squared depth $D_0^2(x, y) = -\frac{2 f(y)^2}{\beta} \int_x^{x_e} w_e(x', y) \, dx'$,
with $f(y) = f_0 + \beta y$. -/
def ventD0sq (f₀ β xe : ℝ) (we : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(2 * (f₀ + β * y) ^ 2 / β) * ∫ x' in x..xe, we x' y

/-- **Ventilated-zone depth.**
The total moving depth in the ventilated zone,
$h = \sqrt{(H_0^2 + D_0^2 / \gamma_2) / (1 + (\gamma_1 / \gamma_2)(1 - f / f_2)^2)}$. -/
def ventH (f₀ β xe γ₁ γ₂ H₀ f₂ : ℝ) (we : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.sqrt ((H₀ ^ 2 + ventD0sq f₀ β xe we x y / γ₂) /
    (1 + γ₁ / γ₂ * (1 - (f₀ + β * y) / f₂) ^ 2))

/-- **Shadow zone.**
The shadow zone $\{D_0^2 < \gamma_1 H_0^2 (1 - f / f_2)^2\}$ of the basin interior south of
the outcrop. -/
def shadowZone (f₀ β xw xe ys y₂ γ₁ H₀ f₂ : ℝ) (we : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo xw xe ∧ p.2 ∈ Ioo ys y₂ ∧
    ventD0sq f₀ β xe we p.1 p.2 < γ₁ * H₀ ^ 2 * (1 - (f₀ + β * p.2) / f₂) ^ 2}

/-- **Ventilated zone.**
The ventilated zone $\{D_0^2 > \gamma_1 H_0^2 (1 - f / f_2)^2\}$ of the basin interior south
of the outcrop. -/
def ventilatedZone (f₀ β xw xe ys y₂ γ₁ H₀ f₂ : ℝ) (we : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo xw xe ∧ p.2 ∈ Ioo ys y₂ ∧
    γ₁ * H₀ ^ 2 * (1 - (f₀ + β * p.2) / f₂) ^ 2 < ventD0sq f₀ β xe we p.1 p.2}

/-- **Layered planetary-geostrophic equations.**
The layered planetary-geostrophic equations hold at $(x, y)$ for layer thicknesses
$h_1, h_2$ over a resting abyss, with $f = f_0 + \beta y$, Montgomery potentials
$M_2 = \gamma_2 h$ and $M_1 = \gamma_2 h + \gamma_1 h_1$ ($h = h_1 + h_2$), geostrophic
velocities $\mathbf{u}_n = (-\partial_y M_n, \partial_x M_n) / f$, and continuity
$\nabla \cdot (h_1 \mathbf{u}_1) + w_e = 0$, $\nabla \cdot (h_2 \mathbf{u}_2) = 0$. -/
def IsLayeredSolutionAt (f₀ β γ₁ γ₂ : ℝ) (we h₁ h₂ : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  let M₁ : ℝ → ℝ → ℝ := fun a b => γ₂ * (h₁ a b + h₂ a b) + γ₁ * h₁ a b
  let M₂ : ℝ → ℝ → ℝ := fun a b => γ₂ * (h₁ a b + h₂ a b)
  deriv (fun a => h₁ a y * (-deriv (fun b => M₁ a b) y / (f₀ + β * y))) x +
      deriv (fun b => h₁ x b * (deriv (fun a => M₁ a b) x / (f₀ + β * b))) y + we x y = 0 ∧
  deriv (fun a => h₂ a y * (-deriv (fun b => M₂ a b) y / (f₀ + β * y))) x +
      deriv (fun b => h₂ x b * (deriv (fun a => M₂ a b) x / (f₀ + β * b))) y = 0

/-- **Upper-layer thickness.**
The LPS layer-1 thickness: $(1 - f / f_2) h$ in the ventilated zone, $D_0 / \sqrt{\gamma_1}$
otherwise. -/
def lpsH1 (f₀ β xw xe ys y₂ γ₁ γ₂ H₀ f₂ : ℝ) (we : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  open Classical in
  if (x, y) ∈ ventilatedZone f₀ β xw xe ys y₂ γ₁ H₀ f₂ we then
    (1 - (f₀ + β * y) / f₂) * ventH f₀ β xe γ₁ γ₂ H₀ f₂ we x y
  else Real.sqrt (ventD0sq f₀ β xe we x y) / Real.sqrt γ₁

/-- **Lower-layer thickness.**
The LPS layer-2 thickness: $f h / f_2$ in the ventilated zone, $H_0 - D_0 / \sqrt{\gamma_1}$
otherwise. -/
def lpsH2 (f₀ β xw xe ys y₂ γ₁ γ₂ H₀ f₂ : ℝ) (we : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  open Classical in
  if (x, y) ∈ ventilatedZone f₀ β xw xe ys y₂ γ₁ H₀ f₂ we then
    (f₀ + β * y) / f₂ * ventH f₀ β xe γ₁ γ₂ H₀ f₂ we x y
  else H₀ - Real.sqrt (ventD0sq f₀ β xe we x y) / Real.sqrt γ₁

/-- **Luyten–Pedlosky–Stommel ventilated thermocline theorem.**
(i) Every $C^2$ solution of the two-layer equations with $h_1 = 0$ and $h = H_0$ on the eastern
wall satisfies Sverdrup's relation $\gamma_2 h^2 + \gamma_1 h_1^2 = \gamma_2 H_0^2 + D_0^2$
south of the outcrop.
(ii)–(iii) The LPS fields (ventilated: $h_2 = f h / f_2$, $h_1 = (1 - f / f_2) h$, with $h$ the
ventilated-zone depth; shadow: $h = H_0$, $h_1 = D_0 / \sqrt{\gamma_1}$, layer 2 at rest) solve
the equations in both zones, satisfy $0 \le h_1 \le h$, conserve layer-2 potential vorticity
$f / h_2 = f_2 / h$ on ventilated contours of $h$, and $h$ is continuous across the shadow
boundary $D_0^2 = \gamma_1 H_0^2 (1 - f / f_2)^2$.
(iv) A ventilated point lies on an $h$-contour reaching the outcrop $y = y_2$ iff its depth
does not exceed that of the contour through $(x_w, y_2)$, the eastern edge of the western
pool.

Sources: J. R. Luyten, J. Pedlosky and H. Stommel, *The ventilated thermocline*, J. Phys.
Oceanogr. 13 (1983); J. Pedlosky and W. R. Young, J. Phys. Oceanogr. 13 (1983);
J. Pedlosky, *Ocean Circulation Theory* (1996); G. K. Vallis, *Atmospheric and Oceanic Fluid
Dynamics*, 2nd ed. (2017). -/
public theorem_wanted luyten_pedlosky_stommel_ventilated_thermocline
    (f₀ β xw xe ys y₂ γ₁ γ₂ H₀ : ℝ) (we : ℝ → ℝ → ℝ)
    (hβ : 0 < β) (hx : xw < xe) (hy : ys < y₂) (hfs : 0 < f₀ + β * ys)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hH₀ : 0 < H₀)
    (hwe : ContDiff ℝ 2 (fun p : ℝ × ℝ => we p.1 p.2)) (hneg : ∀ x y, we x y < 0) :
    let f₂ := f₀ + β * y₂
    let V := ventilatedZone f₀ β xw xe ys y₂ γ₁ H₀ f₂ we
    let S := shadowZone f₀ β xw xe ys y₂ γ₁ H₀ f₂ we
    let h₁ := lpsH1 f₀ β xw xe ys y₂ γ₁ γ₂ H₀ f₂ we
    let h₂ := lpsH2 f₀ β xw xe ys y₂ γ₁ γ₂ H₀ f₂ we
    let hV := ventH f₀ β xe γ₁ γ₂ H₀ f₂ we
    (∀ g₁ g₂ : ℝ → ℝ → ℝ,
      ContDiff ℝ 2 (fun p : ℝ × ℝ => g₁ p.1 p.2) →
      ContDiff ℝ 2 (fun p : ℝ × ℝ => g₂ p.1 p.2) →
      (∀ x ∈ Ioo xw xe, ∀ y ∈ Ioo ys y₂, IsLayeredSolutionAt f₀ β γ₁ γ₂ we g₁ g₂ x y) →
      (∀ y ∈ Ioo ys y₂, g₁ xe y = 0 ∧ g₁ xe y + g₂ xe y = H₀) →
      ∀ x ∈ Icc xw xe, ∀ y ∈ Ioo ys y₂,
        γ₂ * (g₁ x y + g₂ x y) ^ 2 + γ₁ * g₁ x y ^ 2 =
          γ₂ * H₀ ^ 2 + ventD0sq f₀ β xe we x y) ∧
    (∀ p ∈ V, IsLayeredSolutionAt f₀ β γ₁ γ₂ we h₁ h₂ p.1 p.2) ∧
    (∀ p ∈ S, IsLayeredSolutionAt f₀ β γ₁ γ₂ we h₁ h₂ p.1 p.2) ∧
    (∀ p ∈ V ∪ S, 0 ≤ h₁ p.1 p.2 ∧ h₁ p.1 p.2 ≤ h₁ p.1 p.2 + h₂ p.1 p.2) ∧
    (∀ p ∈ V ∪ S, γ₂ * (h₁ p.1 p.2 + h₂ p.1 p.2) ^ 2 + γ₁ * h₁ p.1 p.2 ^ 2 =
      γ₂ * H₀ ^ 2 + ventD0sq f₀ β xe we p.1 p.2) ∧
    (∀ p ∈ V, (f₀ + β * p.2) / h₂ p.1 p.2 = f₂ / hV p.1 p.2) ∧
    (∀ p ∈ S, h₁ p.1 p.2 + h₂ p.1 p.2 = H₀) ∧
    ContinuousOn (fun p : ℝ × ℝ => h₁ p.1 p.2 + h₂ p.1 p.2) (Ioo xw xe ×ˢ Ioo ys y₂) ∧
    (∀ p ∈ V, (∃ x' ∈ Icc xw xe, hV p.1 p.2 = hV x' y₂) ↔ hV p.1 p.2 ≤ hV xw y₂)

/-! ## Stommel–Arons abyssal circulation -/

/-- **Stommel–Arons abyssal circulation theorem.**
In a flat-bottomed abyssal layer $-D < z < 0$ of a sector
$\lambda \in (\lambda_w, \lambda_w + \Delta\lambda)$, $0 < \phi < \pi/2$, on a sphere of radius
$a$ rotating at $\Omega$, let $(u, v, w, p)$ be linear, steady, geostrophic:
$f u = -\frac{1}{a} \partial_\phi p$, $f v = \frac{1}{a \cos\phi} \partial_\lambda p$,
$f = 2 \Omega \sin\phi$, with continuity
$\frac{1}{a \cos\phi} (\partial_\lambda u + \partial_\phi (v \cos\phi)) + \partial_z w = 0$,
$w = 0$ at the bottom and $w = w_0 > 0$ at the top. Then $\beta v = f \partial_z w$
($\beta = 2 \Omega \cos\phi / a$), the depth-integrated transport is
$V = f w_0 / \beta = a w_0 \tan\phi$ (poleward), its basin integral is
$a^2 w_0 \Delta\lambda \sin\phi$, and with a polar source $S_0 = a^2 w_0 \Delta\lambda$
balancing the upwelling, mass conservation north of each latitude forces an equatorward western
boundary current $T_W(\phi) = 2 S_0 \sin\phi$.

Sources: H. Stommel and A. B. Arons, *On the abyssal circulation of the world ocean. I*,
Deep-Sea Res. 6 (1960); H. Stommel, A. B. Arons and A. J. Faller, Tellus 10 (1958);
J. Pedlosky, *Ocean Circulation Theory* (1996); G. K. Vallis (2017). -/
public theorem_wanted stommel_arons_abyssal_circulation
    (a Ω D w₀ lamw Δlam : ℝ) (u v w p : ℝ → ℝ → ℝ → ℝ)
    (ha : 0 < a) (hΩ : 0 < Ω) (hD : 0 < D) (hw₀ : 0 < w₀) (hΔ : 0 < Δlam)
    (hp : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ => p q.1 q.2.1 q.2.2)
      (univ ×ˢ Ioo 0 (Real.pi / 2) ×ˢ univ))
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => u q.1 q.2.1 q.2.2)
      (univ ×ˢ Ioo 0 (Real.pi / 2) ×ˢ univ))
    (hv : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => v q.1 q.2.1 q.2.2)
      (univ ×ˢ Ioo 0 (Real.pi / 2) ×ˢ univ))
    (hw : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => w q.1 q.2.1 q.2.2)
      (univ ×ˢ Ioo 0 (Real.pi / 2) ×ˢ univ))
    (hgeo : ∀ lam z, ∀ φ ∈ Ioo 0 (Real.pi / 2),
      2 * Ω * Real.sin φ * u lam φ z = -(1 / a) * deriv (fun r => p lam r z) φ ∧
      2 * Ω * Real.sin φ * v lam φ z =
        (1 / (a * Real.cos φ)) * deriv (fun l => p l φ z) lam)
    (hcont : ∀ lam z, ∀ φ ∈ Ioo 0 (Real.pi / 2),
      (1 / (a * Real.cos φ)) * (deriv (fun l => u l φ z) lam +
        deriv (fun r => v lam r z * Real.cos r) φ) + deriv (fun s => w lam φ s) z = 0)
    (hbot : ∀ lam, ∀ φ ∈ Ioo 0 (Real.pi / 2), w lam φ (-D) = 0)
    (htop : ∀ lam, ∀ φ ∈ Ioo 0 (Real.pi / 2), w lam φ 0 = w₀) :
    let S₀ := a ^ 2 * w₀ * Δlam
    let Tint : ℝ → ℝ := fun φ =>
      ∫ lam in lamw..lamw + Δlam, ∫ z in (-D)..0, v lam φ z * a * Real.cos φ
    (∀ lam z, ∀ φ ∈ Ioo 0 (Real.pi / 2),
      2 * Ω * Real.cos φ / a * v lam φ z = 2 * Ω * Real.sin φ * deriv (fun s => w lam φ s) z) ∧
    (∀ lam, ∀ φ ∈ Ioo 0 (Real.pi / 2),
      ∫ z in (-D)..0, v lam φ z = a * w₀ * Real.tan φ) ∧
    (∀ φ ∈ Ioo 0 (Real.pi / 2), Tint φ = a ^ 2 * w₀ * Δlam * Real.sin φ) ∧
    (∀ TW : ℝ → ℝ, (∀ φ ∈ Ioo 0 (Real.pi / 2),
        S₀ + Tint φ = TW φ + ∫ lam in lamw..lamw + Δlam,
          ∫ φ' in φ..Real.pi / 2, w₀ * a ^ 2 * Real.cos φ') →
      (∀ φ ∈ Ioo 0 (Real.pi / 2), TW φ = 2 * S₀ * Real.sin φ) ∧
      Tendsto TW (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      Tendsto TW (nhdsWithin (Real.pi / 2) (Iio (Real.pi / 2))) (nhds (2 * S₀)))

/-! ## Paparella–Young horizontal convection -/

/-- **Partial derivative of a space-time field.**
The partial derivative of $f(t, x, y, z)$ in the slot with index $i$, where $i = 0, 1, 2, 3$
selects $t, x, y, z$ respectively. -/
def pd4 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (i : Fin 4) (t x y z : ℝ) : ℝ :=
  if i = 0 then deriv (fun s => f s x y z) t
  else if i = 1 then deriv (fun s => f t s y z) x
  else if i = 2 then deriv (fun s => f t x s z) y
  else deriv (fun s => f t x y s) z

/-- **Spatial Laplacian.**
The spatial Laplacian $\partial_x^2 f + \partial_y^2 f + \partial_z^2 f$. -/
def lap4 (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t x y z : ℝ) : ℝ :=
  pd4 (pd4 f 1) 1 t x y z + pd4 (pd4 f 2) 2 t x y z + pd4 (pd4 f 3) 3 t x y z

/-- **Box average.**
The box average
$\frac{1}{L_x L_y H} \int_0^{L_x} \int_0^{L_y} \int_{-H}^0 g(t, x, y, z) \, dz \, dy \, dx$. -/
def boxMean (Lx Ly H : ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / (Lx * Ly * H)) *
    ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, ∫ z in (-H)..0, g t x y z

/-- **Long-time mean.**
The long-time box average
$\langle g \rangle = \lim_{T \to \infty} \frac{1}{T} \int_0^T \bar g(t) \, dt$ exists and equals
$m$, where $\bar g(t)$ is the box average of $g$ at time $t$. -/
def HasLongTimeMean (Lx Ly H : ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) (m : ℝ) : Prop :=
  Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, boxMean Lx Ly H g t) atTop (nhds m)

/-- **Paparella–Young horizontal convection theorem.**
In the box $(0, L_x) \times (0, L_y) \times (-H, 0)$ let $(u_1, u_2, u_3, p, b)$ be a smooth
solution of the Boussinesq equations
$\partial_t u + u \cdot \nabla u + \nabla p = b \hat z + \nu \nabla^2 u$, $\nabla \cdot u = 0$,
$\partial_t b + u \cdot \nabla b = \kappa \nabla^2 b$, with no-slip walls, insulating sides and
bottom, $b = b_s(x, y)$ on top, initial buoyancy in $[\min b_s, \max b_s]$, bounded fields, and
existing long-time averages. Then
$\varepsilon = \nu \langle |\nabla u|^2 \rangle = \langle w b \rangle \le \kappa \Delta b / H$
with $\Delta b = \max b_s - \min b_s$; hence
$\langle |\nabla u|^2 \rangle \le \Delta b / (H \mathrm{Pr})$ with $\mathrm{Pr} = \nu / \kappa$
(no finite dissipation as $\nu, \kappa \to 0$ at fixed $\mathrm{Pr}$).

Sources: F. Paparella and W. R. Young, *Horizontal convection is non-turbulent*, J. Fluid
Mech. 466 (2002); J. W. Sandström, Ann. Hydrogr. Marit. Meteorol. 36 (1908); G. O. Hughes and
R. W. Griffiths, Annu. Rev. Fluid Mech. 40 (2008). -/
public theorem_wanted paparella_young_horizontal_convection
    (Lx Ly H ν κ bmin bmax : ℝ) (bs : ℝ → ℝ → ℝ) (u₁ u₂ u₃ p b : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hH : 0 < H) (hν : 0 < ν) (hκ : 0 < κ)
    (hbs : Continuous (fun q : ℝ × ℝ => bs q.1 q.2))
    (hmin : ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, bmin ≤ bs x y)
    (hmax : ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, bs x y ≤ bmax)
    (hattmin : ∃ x ∈ Icc 0 Lx, ∃ y ∈ Icc 0 Ly, bs x y = bmin)
    (hattmax : ∃ x ∈ Icc 0 Lx, ∃ y ∈ Icc 0 Ly, bs x y = bmax)
    (hsmooth : ∀ g ∈ ({u₁, u₂, u₃, p, b} : Set (ℝ → ℝ → ℝ → ℝ → ℝ)),
      ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hmom : ∀ t > 0, ∀ x ∈ Ioo 0 Lx, ∀ y ∈ Ioo 0 Ly, ∀ z ∈ Ioo (-H) 0,
      let adv : (ℝ → ℝ → ℝ → ℝ → ℝ) → ℝ := fun g =>
        u₁ t x y z * pd4 g 1 t x y z + u₂ t x y z * pd4 g 2 t x y z +
          u₃ t x y z * pd4 g 3 t x y z
      pd4 u₁ 0 t x y z + adv u₁ + pd4 p 1 t x y z = ν * lap4 u₁ t x y z ∧
      pd4 u₂ 0 t x y z + adv u₂ + pd4 p 2 t x y z = ν * lap4 u₂ t x y z ∧
      pd4 u₃ 0 t x y z + adv u₃ + pd4 p 3 t x y z = b t x y z + ν * lap4 u₃ t x y z ∧
      pd4 u₁ 1 t x y z + pd4 u₂ 2 t x y z + pd4 u₃ 3 t x y z = 0 ∧
      pd4 b 0 t x y z + adv b = κ * lap4 b t x y z)
    (hnoslip : ∀ t ≥ 0, ∀ x y z, (x ∈ Icc 0 Lx ∧ y ∈ Icc 0 Ly ∧ z ∈ Icc (-H) 0) →
      (x = 0 ∨ x = Lx ∨ y = 0 ∨ y = Ly ∨ z = -H ∨ z = 0) →
      u₁ t x y z = 0 ∧ u₂ t x y z = 0 ∧ u₃ t x y z = 0)
    (hins : ∀ t ≥ 0, ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, ∀ z ∈ Icc (-H) 0,
      ((x = 0 ∨ x = Lx) → pd4 b 1 t x y z = 0) ∧ ((y = 0 ∨ y = Ly) → pd4 b 2 t x y z = 0) ∧
      (z = -H → pd4 b 3 t x y z = 0))
    (htopb : ∀ t ≥ 0, ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, b t x y 0 = bs x y)
    (hinit : ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, ∀ z ∈ Icc (-H) 0,
      bmin ≤ b 0 x y z ∧ b 0 x y z ≤ bmax)
    (hbdd : ∃ M : ℝ, ∀ t ≥ 0, ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, ∀ z ∈ Icc (-H) 0,
      |u₁ t x y z| ≤ M ∧ |u₂ t x y z| ≤ M ∧ |u₃ t x y z| ≤ M ∧ |b t x y z| ≤ M)
    (G W : ℝ)
    (hG : HasLongTimeMean Lx Ly H (fun t x y z =>
      ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
        (pd4 u₁ i t x y z ^ 2 + pd4 u₂ i t x y z ^ 2 + pd4 u₃ i t x y z ^ 2)) G)
    (hW : HasLongTimeMean Lx Ly H (fun t x y z => u₃ t x y z * b t x y z) W) :
    ν * G = W ∧ W ≤ κ * (bmax - bmin) / H ∧ G ≤ (bmax - bmin) / (H * (ν / κ))

/-! ## Stern's salt-finger instability -/

/-- **Salt-finger normal mode.**
A Fourier normal mode $e^{i(kx + ly + mz) + st}$ of the linearized Boussinesq double-diffusive
equations about uniform gradients $\bar T_z, \bar S_z$ (kinematic pressure $p$,
$K^2 = k^2 + l^2 + m^2$): $s \hat u = -ik \hat p - \nu K^2 \hat u$,
$s \hat v = -il \hat p - \nu K^2 \hat v$,
$s \hat w = -im \hat p + g(\alpha \hat T - \beta_S \hat S) - \nu K^2 \hat w$,
$ik \hat u + il \hat v + im \hat w = 0$, $s \hat T + \bar T_z \hat w = -\kappa_T K^2 \hat T$,
$s \hat S + \bar S_z \hat w = -\kappa_S K^2 \hat S$, with $(k, l, m) \neq 0$ and a nonzero
amplitude vector. -/
def IsSaltFingerMode (g α βS ν κT κS Tz Sz : ℝ) (k l m : ℝ) (s : ℂ)
    (uh vh wh ph Th Sh : ℂ) : Prop :=
  let K2 : ℂ := ((k ^ 2 + l ^ 2 + m ^ 2 : ℝ) : ℂ)
  (k, l, m) ≠ (0, 0, 0) ∧ (uh, vh, wh, ph, Th, Sh) ≠ (0, 0, 0, 0, 0, 0) ∧
  s * uh = -Complex.I * (k : ℂ) * ph - (ν : ℂ) * K2 * uh ∧
  s * vh = -Complex.I * (l : ℂ) * ph - (ν : ℂ) * K2 * vh ∧
  s * wh = -Complex.I * (m : ℂ) * ph + (g : ℂ) * ((α : ℂ) * Th - (βS : ℂ) * Sh) -
    (ν : ℂ) * K2 * wh ∧
  Complex.I * ((k : ℂ) * uh + (l : ℂ) * vh + (m : ℂ) * wh) = 0 ∧
  s * Th + (Tz : ℂ) * wh = -(κT : ℂ) * K2 * Th ∧
  s * Sh + (Sz : ℂ) * wh = -(κS : ℂ) * K2 * Sh

/-- **Stern's salt-finger instability theorem.**
For warm salty over cold fresh water ($\bar T_z, \bar S_z > 0$), $0 < \kappa_S < \kappa_T$,
statically stable ($R_\rho = \alpha \bar T_z / (\beta_S \bar S_z) > 1$): a growing mode
($\operatorname{Re} s > 0$) exists iff $R_\rho < \kappa_T / \kappa_S$ (independently of
$\nu$); growing modes have real $s$; there are growing modes with $m = 0$; and as
$R_\rho \to (\kappa_T / \kappa_S)^-$ (varying $\bar T_z$) all growing wavenumbers tend to zero.

Sources: M. E. Stern, *The salt-fountain and thermohaline convection*, Tellus 12 (1960);
P. G. Baines and A. E. Gill, J. Fluid Mech. 37 (1969); J. S. Turner, *Buoyancy Effects in
Fluids* (1973). -/
public theorem_wanted stern_salt_finger_instability
    (g α βS ν κT κS Sz : ℝ) (hg : 0 < g) (hα : 0 < α) (hβ : 0 < βS) (hν : 0 < ν)
    (hκS : 0 < κS) (hκ : κS < κT) (hSz : 0 < Sz) :
    (∀ Tz : ℝ, 0 < Tz → 1 < α * Tz / (βS * Sz) →
      ((∃ (k l m : ℝ) (s : ℂ) (uh vh wh ph Th Sh : ℂ), 0 < s.re ∧
          IsSaltFingerMode g α βS ν κT κS Tz Sz k l m s uh vh wh ph Th Sh) ↔
        α * Tz / (βS * Sz) < κT / κS) ∧
      (∀ (k l m : ℝ) (s : ℂ) (uh vh wh ph Th Sh : ℂ), 0 < s.re →
        IsSaltFingerMode g α βS ν κT κS Tz Sz k l m s uh vh wh ph Th Sh → s.im = 0) ∧
      (α * Tz / (βS * Sz) < κT / κS →
        ∃ (k l : ℝ) (s : ℂ) (uh vh wh ph Th Sh : ℂ), 0 < s.re ∧
          IsSaltFingerMode g α βS ν κT κS Tz Sz k l 0 s uh vh wh ph Th Sh)) ∧
    (∀ δ > 0, ∃ η > 0, ∀ Tz : ℝ, 0 < Tz → κT / κS - η < α * Tz / (βS * Sz) →
      α * Tz / (βS * Sz) < κT / κS →
      ∀ (k l m : ℝ) (s : ℂ) (uh vh wh ph Th Sh : ℂ), 0 < s.re →
        IsSaltFingerMode g α βS ν κT κS Tz Sz k l m s uh vh wh ph Th Sh →
        k ^ 2 + l ^ 2 + m ^ 2 < δ)

/-! ## Hasselmann's four-wave kinetic equation -/

/-- **Wavevector length.**
The Euclidean length $|k| = \sqrt{k_1^2 + k_2^2}$ of a horizontal wavevector $k$. -/
def wvLen (k : ℝ × ℝ) : ℝ := Real.sqrt (k.1 ^ 2 + k.2 ^ 2)

/-- **Deep-water dispersion relation.**
The deep-water frequency $\omega(k) = \sqrt{g |k|}$. -/
def deepOmega (g : ℝ) (k : ℝ × ℝ) : ℝ := Real.sqrt (g * wvLen k)

/-- **Wavevector rotation.**
The rotation of a wavevector by the angle $\theta$. -/
def rotVec (θ : ℝ) (k : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * k.1 - Real.sin θ * k.2, Real.sin θ * k.1 + Real.cos θ * k.2)

/-- **Regularized collision integrand.**
The regularized collision integrand at $(k_0, k_1, k_2)$, with $k_3 = k_0 + k_1 - k_2$ and the
frequency delta replaced by $(2\eta)^{-1}$ times the indicator of
$|\omega_0 + \omega_1 - \omega_2 - \omega_3| < \eta$: that window times
$|T_{0123}|^2 (n_1 n_2 n_3 + n_0 n_2 n_3 - n_0 n_1 n_2 - n_0 n_1 n_3)$. -/
def collisionIntegrandη (g η : ℝ) (T : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (n : ℝ × ℝ → ℝ) (k₀ k₁ k₂ : ℝ × ℝ) : ℝ :=
  let k₃ := k₀ + k₁ - k₂
  if |deepOmega g k₀ + deepOmega g k₁ - deepOmega g k₂ - deepOmega g k₃| < η then
    (1 / (2 * η)) * T k₀ k₁ k₂ k₃ ^ 2 *
      (n k₁ * n k₂ * n k₃ + n k₀ * n k₂ * n k₃ - n k₀ * n k₁ * n k₂ - n k₀ * n k₁ * n k₃)
  else 0

/-- **Collision integral.**
The collision integral
$C[n](k_0) = \lim_{\eta \to 0^+} \iint I_\eta(k_0, k_1, k_2) \, dk_1 \, dk_2$, where $I_\eta$ is
the regularized collision integrand (the momentum delta is integrated out). -/
def collisionIntegral (g : ℝ) (T : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (n : ℝ × ℝ → ℝ) (k₀ : ℝ × ℝ) : ℝ :=
  limUnder (nhdsWithin 0 (Ioi 0)) fun η : ℝ =>
    ∫ k₁ : ℝ × ℝ, ∫ k₂ : ℝ × ℝ, collisionIntegrandη g η T n k₀ k₁ k₂

/-- **Kinetic regularity class.**
The regularity class for the kinetic theory of $n > 0$: for each weight
$\varphi \in \{1, \omega, k_1, k_2, 1/n\}$, the weighted integral of $C[n]$ is the limit of the
regularized triple integrals, and the unsigned regularized triple integrals with weight
$1 + \omega + |k| + 1/n$ are finite and bounded uniformly in $\eta \in (0, 1)$. -/
def KineticRegular (g : ℝ) (T : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (n : ℝ × ℝ → ℝ) : Prop :=
  (∀ φ ∈ ({fun _ => 1, deepOmega g, fun k => k.1, fun k => k.2, fun k => 1 / n k} :
      Set (ℝ × ℝ → ℝ)),
    Tendsto (fun η : ℝ => ∫ k₀ : ℝ × ℝ, ∫ k₁ : ℝ × ℝ, ∫ k₂ : ℝ × ℝ,
        φ k₀ * collisionIntegrandη g η T n k₀ k₁ k₂) (nhdsWithin 0 (Ioi 0))
      (nhds (∫ k₀ : ℝ × ℝ, φ k₀ * collisionIntegral g T n k₀))) ∧
  ∃ M : ℝ, ∀ η ∈ Ioo (0 : ℝ) 1,
    let F : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q =>
      let k₃ := q.1 + q.2.1 - q.2.2
      (1 + deepOmega g q.1 + wvLen q.1 + 1 / n q.1) *
        (if |deepOmega g q.1 + deepOmega g q.2.1 - deepOmega g q.2.2 - deepOmega g k₃| < η
          then (1 / (2 * η)) * T q.1 q.2.1 q.2.2 k₃ ^ 2 *
            (n q.2.1 * n q.2.2 * n k₃ + n q.1 * n q.2.2 * n k₃ +
              n q.1 * n q.2.1 * n q.2.2 + n q.1 * n q.2.1 * n k₃)
          else 0)
    Integrable F ∧ ∫ q, F q ≤ M

/-- **Hasselmann's four-wave kinetic equation.**
For a continuous real kernel $T$ with the symmetries
$T_{0123} = T_{1023} = T_{0132} = T_{2301}$ on $k_0 + k_1 = k_2 + k_3$, nonvanishing on
non-collinear, non-trivial resonant quartets, rotation- and reflection-invariant and
homogeneous of degree $3$, and the kinetic equation $\partial_t n = 4 \pi C[n]$ with
$\omega = \sqrt{g |k|}$:
(i) for regular positive solutions total action, energy and momentum are conserved;
(ii) the entropy production $\int C[n] / n$ is nonnegative (where integrable), zero exactly at
Rayleigh–Jeans states $\Theta / (\omega + v \cdot k + \mu)$;
(iii) under absolute (local) convergence of the collision integral, $|k|^{-4}$ (energy flux)
and $|k|^{-23/6}$ (action flux) are stationary, and $|k|^{-4}$ has frequency spectrum
$E(\omega) = \int_0^{2\pi} \omega \, n(k(\omega), \theta) \, k(\omega) k'(\omega) \, d\theta =
4 \pi g^2 \omega^{-4}$, with $k(\omega) = \omega^2 / g$.

Sources: K. Hasselmann, *On the non-linear energy transfer in a gravity-wave spectrum. Part 1*,
J. Fluid Mech. 12 (1962); V. E. Zakharov, J. Appl. Mech. Tech. Phys. 9 (1968); V. E. Zakharov,
V. S. L'vov and G. Falkovich, *Kolmogorov Spectra of Turbulence I* (1992); S. Nazarenko,
*Wave Turbulence* (2011). -/
public theorem_wanted hasselmann_four_wave_kinetic_equation
    (g : ℝ) (hg : 0 < g) (T : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hTc : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      T q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hsym : ∀ k₀ k₁ k₂ k₃ : ℝ × ℝ, k₀ + k₁ = k₂ + k₃ →
      T k₀ k₁ k₂ k₃ = T k₁ k₀ k₂ k₃ ∧ T k₀ k₁ k₂ k₃ = T k₀ k₁ k₃ k₂ ∧
      T k₀ k₁ k₂ k₃ = T k₂ k₃ k₀ k₁)
    (hnz : ∀ k₀ k₁ k₂ k₃ : ℝ × ℝ, k₀ + k₁ = k₂ + k₃ →
      deepOmega g k₀ + deepOmega g k₁ = deepOmega g k₂ + deepOmega g k₃ →
      k₀ ≠ 0 → k₁ ≠ 0 → k₂ ≠ 0 → k₃ ≠ 0 →
      (k₀.1 * k₁.2 - k₀.2 * k₁.1 ≠ 0 ∨ k₀.1 * k₂.2 - k₀.2 * k₂.1 ≠ 0) →
      ¬ ((k₂ = k₀ ∧ k₃ = k₁) ∨ (k₂ = k₁ ∧ k₃ = k₀)) →
      T k₀ k₁ k₂ k₃ ≠ 0)
    (hrot : ∀ (θ : ℝ) (k₀ k₁ k₂ k₃ : ℝ × ℝ),
      T (rotVec θ k₀) (rotVec θ k₁) (rotVec θ k₂) (rotVec θ k₃) = T k₀ k₁ k₂ k₃)
    (hrefl : ∀ k₀ k₁ k₂ k₃ : ℝ × ℝ,
      T (k₀.1, -k₀.2) (k₁.1, -k₁.2) (k₂.1, -k₂.2) (k₃.1, -k₃.2) = T k₀ k₁ k₂ k₃)
    (hhom : ∀ (c : ℝ) (k₀ k₁ k₂ k₃ : ℝ × ℝ), 0 < c →
      T (c • k₀) (c • k₁) (c • k₂) (c • k₃) = c ^ 3 * T k₀ k₁ k₂ k₃) :
    (∀ n : ℝ → ℝ × ℝ → ℝ,
      ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) => n q.1 q.2) → (∀ t k, 0 < n t k) →
      (∀ t k, deriv (fun s => n s k) t = 4 * Real.pi * collisionIntegral g T (n t) k) →
      (∀ t, KineticRegular g T (n t)) →
      (∀ φ ∈ ({fun _ => 1, deepOmega g, fun k => k.1, fun k => k.2} : Set (ℝ × ℝ → ℝ)),
        (∀ t, HasDerivAt (fun s => ∫ k, φ k * n s k)
          (∫ k, φ k * deriv (fun s => n s k) t) t) →
        ∀ t t', ∫ k, φ k * n t k = ∫ k, φ k * n t' k) ∧
      (∀ t, Integrable (fun k => collisionIntegral g T (n t) k / n t k) →
        0 ≤ ∫ k, collisionIntegral g T (n t) k / n t k ∧
        (∫ k, collisionIntegral g T (n t) k / n t k = 0 ↔
          ∃ (Θ : ℝ) (v : ℝ × ℝ) (μ : ℝ), ∀ k,
            n t k = Θ / (deepOmega g k + (v.1 * k.1 + v.2 * k.2) + μ)))) ∧
    (∀ γ : ℝ, (γ = 4 ∨ γ = 23 / 6) →
      (∀ k₀ : ℝ × ℝ, k₀ ≠ 0 → ∃ M : ℝ, ∀ η ∈ Ioo (0 : ℝ) 1,
        Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          |collisionIntegrandη g η T (fun k => wvLen k ^ (-γ)) k₀ q.1 q.2|) ∧
        ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
          |collisionIntegrandη g η T (fun k => wvLen k ^ (-γ)) k₀ q.1 q.2| ≤ M) →
      ∀ k₀ : ℝ × ℝ, k₀ ≠ 0 → collisionIntegral g T (fun k => wvLen k ^ (-γ)) k₀ = 0) ∧
    (∀ ω : ℝ, 0 < ω →
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        ω * wvLen ((ω ^ 2 / g) * Real.cos θ, (ω ^ 2 / g) * Real.sin θ) ^ (-(4 : ℝ)) *
          (ω ^ 2 / g) * deriv (fun r => r ^ 2 / g) ω =
      4 * Real.pi * g ^ 2 * ω ^ (-(4 : ℝ)))

/-! ## Carrier–Greenspan run-up -/

/-- **Bessel function of order zero.**
The Bessel function $J_0(\sigma) = \sum_{j \ge 0} (-1)^j (\sigma / 2)^{2j} / (j!)^2$. -/
def besselJ0 (σ : ℝ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j * (σ / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)

/-- **Hodograph velocity.**
The velocity $u = \partial_\sigma \varphi / \sigma$. -/
def cgU (φ : ℝ → ℝ → ℝ) (σ lam : ℝ) : ℝ := deriv (fun s => φ s lam) σ / σ

/-- **Hodograph elevation.**
The elevation $\eta = \partial_\lambda \varphi / 4 - u^2 / 2$. -/
def cgEta (φ : ℝ → ℝ → ℝ) (σ lam : ℝ) : ℝ :=
  deriv (fun l => φ σ l) lam / 4 - cgU φ σ lam ^ 2 / 2

/-- **Hodograph map.**
The map $(\sigma, \lambda) \mapsto (x, t) = (\sigma^2 / 16 - \eta, \lambda / 2 - u)$. -/
def cgMap (φ : ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 ^ 2 / 16 - cgEta φ q.1 q.2, q.2 / 2 - cgU φ q.1 q.2)

/-- **Hodograph Jacobian.**
The Jacobian $\partial(x, t) / \partial(\sigma, \lambda)$ of the hodograph map. -/
def cgJacobian (φ : ℝ → ℝ → ℝ) (σ lam : ℝ) : ℝ :=
  deriv (fun s => (cgMap φ (s, lam)).1) σ * deriv (fun l => (cgMap φ (σ, l)).2) lam -
    deriv (fun l => (cgMap φ (σ, l)).1) lam * deriv (fun s => (cgMap φ (s, lam)).2) σ

/-- **Linear hodograph residual.**
The residual $\partial_\sigma (\sigma \partial_\sigma \varphi) - \sigma \partial_\lambda^2 \varphi$
of the linear hodograph equation. -/
def cgLinearResidual (φ : ℝ → ℝ → ℝ) (σ lam : ℝ) : ℝ :=
  deriv (fun s => s * deriv (fun r => φ r lam) s) σ -
    σ * deriv (fun l => deriv (fun l' => φ σ l') l) lam

/-- **Nonlinear shallow-water equations on a slope.**
The nonlinear shallow-water equations on a unit slope hold at $(x, t)$:
$\partial_t u + u \partial_x u + \partial_x \eta = 0$ and
$\partial_t \eta + \partial_x ((x + \eta) u) = 0$, with $x + \eta > 0$. -/
def IsNSWEAt (u η : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  0 < x + η x t ∧
  deriv (fun s => u x s) t + u x t * deriv (fun y => u y t) x + deriv (fun y => η y t) x = 0 ∧
  deriv (fun s => η x s) t + deriv (fun y => (y + η y t) * u y t) x = 0

/-- **Carrier–Greenspan tsunami run-up hodograph theorem.**
(1) For a smooth solution $\varphi$ of
$\partial_\sigma (\sigma \varphi_\sigma) - \sigma \varphi_{\lambda\lambda} = 0$, on any open set
of $\sigma > 0$ where the hodograph map is injective with nonvanishing Jacobian, the formulas
give a classical solution of the nonlinear shallow-water equations; (2) conversely every $C^2$
solution with $\partial(\sigma, \lambda) / \partial(x, t) \neq 0$, $\sigma = 4 \sqrt{x + \eta}$,
$\lambda = 2(u + t)$, arises locally this way.
(3) For $\varphi = A J_0(\sigma) \cos\lambda$, $A > 0$: the shoreline $\sigma \to 0^+$ moves as
$\eta_s = -(A/4) \sin\lambda - (A^2/8) \cos^2\lambda$; the Jacobian is
$(\sigma / 16)(1 - A \sin\lambda)^2 + o(\sigma)$ uniformly; the Jacobian stays bounded below by a
positive multiple of $\sigma$ near the shoreline for all time iff $A < 1$; and then the maximum
run-up and run-down are $A/4$ and $-A/4$.

Sources: G. F. Carrier and H. P. Greenspan, *Water waves of finite amplitude on a sloping
beach*, J. Fluid Mech. 4 (1958); C. E. Synolakis, J. Fluid Mech. 185 (1987); J. J. Stoker,
*Water Waves* (1957). -/
public theorem_wanted carrier_greenspan_tsunami_runup_hodograph :
    (∀ (φ : ℝ → ℝ → ℝ) (W : Set (ℝ × ℝ)) (u η : ℝ → ℝ → ℝ),
      ContDiff ℝ 3 (fun q : ℝ × ℝ => φ q.1 q.2) →
      (∀ σ lam : ℝ, 0 < σ → cgLinearResidual φ σ lam = 0) →
      IsOpen W → (∀ q ∈ W, 0 < q.1) → InjOn (cgMap φ) W →
      (∀ q ∈ W, cgJacobian φ q.1 q.2 ≠ 0) →
      (∀ q ∈ W, u (cgMap φ q).1 (cgMap φ q).2 = cgU φ q.1 q.2 ∧
        η (cgMap φ q).1 (cgMap φ q).2 = cgEta φ q.1 q.2) →
      ∀ q ∈ W, IsNSWEAt u η (cgMap φ q).1 (cgMap φ q).2) ∧
    (∀ (u η : ℝ → ℝ → ℝ) (O : Set (ℝ × ℝ)),
      IsOpen O → ContDiffOn ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) O →
      ContDiffOn ℝ 2 (fun q : ℝ × ℝ => η q.1 q.2) O →
      (∀ q ∈ O, IsNSWEAt u η q.1 q.2) →
      let σf : ℝ → ℝ → ℝ := fun x t => 4 * Real.sqrt (x + η x t)
      let lf : ℝ → ℝ → ℝ := fun x t => 2 * (u x t + t)
      (∀ q ∈ O, deriv (fun y => σf y q.2) q.1 * deriv (fun s => lf q.1 s) q.2 -
        deriv (fun s => σf q.1 s) q.2 * deriv (fun y => lf y q.2) q.1 ≠ 0) →
      ∀ q ∈ O, ∃ N ∈ nhds q, ∃ φ : ℝ → ℝ → ℝ,
        ContDiffAt ℝ 2 (fun r : ℝ × ℝ => φ r.1 r.2) (σf q.1 q.2, lf q.1 q.2) ∧
        ∀ q' ∈ N, cgLinearResidual φ (σf q'.1 q'.2) (lf q'.1 q'.2) = 0 ∧
          u q'.1 q'.2 = cgU φ (σf q'.1 q'.2) (lf q'.1 q'.2) ∧
          η q'.1 q'.2 = cgEta φ (σf q'.1 q'.2) (lf q'.1 q'.2)) ∧
    (∀ A : ℝ, 0 < A →
      let φ : ℝ → ℝ → ℝ := fun σ lam => A * besselJ0 σ * Real.cos lam
      let ηs : ℝ → ℝ := fun lam => -(A / 4) * Real.sin lam - A ^ 2 / 8 * Real.cos lam ^ 2
      (∀ σ lam : ℝ, cgLinearResidual φ σ lam = 0) ∧
      (∀ lam : ℝ, Tendsto (fun σ => cgEta φ σ lam) (nhdsWithin 0 (Ioi 0)) (nhds (ηs lam))) ∧
      (∀ e > 0, ∃ δ > 0, ∀ σ ∈ Ioo 0 δ, ∀ lam : ℝ,
        |cgJacobian φ σ lam - σ / 16 * (1 - A * Real.sin lam) ^ 2| ≤ e * σ) ∧
      ((∃ c > 0, ∃ δ > 0, ∀ σ ∈ Ioo 0 δ, ∀ lam : ℝ, c * σ ≤ cgJacobian φ σ lam) ↔ A < 1) ∧
      (A < 1 → (∀ lam, ηs lam ≤ A / 4) ∧ (∃ lam, ηs lam = A / 4) ∧
        (∀ lam, -(A / 4) ≤ ηs lam) ∧ (∃ lam, ηs lam = -(A / 4))))

end

end WantedExt.EarthScience.ThermoclineAbyssalOceanWavesWanted
