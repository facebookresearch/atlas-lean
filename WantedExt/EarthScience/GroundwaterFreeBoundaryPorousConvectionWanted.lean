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
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Groundwater free-boundary flow and porous convection

Formal target statements for three exact results built on Darcy's law:

1. **Charny's exact Dupuit discharge** (Dupuit 1863; Charny 1951): the exact free-boundary
   solution of steady unconfined seepage through a rectangular aquifer between two reservoirs
   carries exactly the Dupuit discharge `K (H₁² - H₂²) / (2L)`, with or without a seepage face.
2. **Theis's confined-aquifer similarity solution** (Theis 1935; Cooper and Jacob 1946): the
   drawdown `s = Q W(u) / (4πT)`, `u = r² S / (4 T t)`, solves the radial diffusion problem for a
   constant-rate well, is the unique similarity solution, and the well function has the
   convergent series `W(u) = -γ - ln u - ∑ (-u)^k / (k k!)`.
3. **Horton–Rogers–Lapwood porous convection threshold** (Horton and Rogers 1945; Lapwood 1948):
   normal modes of the Darcy–Boussinesq conduction state have real growth rates
   `σ = Ra a²/(j²π² + a²) - (j²π² + a²)`; the conduction state is linearly stable iff
   `Ra_D ≤ 4π²`, the marginal mode is `j = 1`, `a = π`, and the energy method gives global
   nonlinear `L²` stability for `Ra_D < 4π²`.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set Topology MeasureTheory

namespace WantedExt.EarthScience.GroundwaterFreeBoundaryPorousConvectionWanted

noncomputable section

/-! ## Charny's exact Dupuit seepage discharge -/

/-- **Unconfined seepage domain.** The flow domain
$\Omega = \{(x, z) : 0 < x < L,\ 0 < z < \eta(x)\}$ under the free surface $z = \eta(x)$. -/
def seepageDomain (L : ℝ) (η : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < L ∧ 0 < p.2 ∧ p.2 < η p.1}

/-- **Horizontal partial derivative.** The derivative $\partial_x \varphi(x, z)$ of a head field
$\varphi$. -/
def partialX (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => φ (x, p.2)) p.1

/-- **Vertical partial derivative.** The derivative $\partial_z \varphi(x, z)$ of a head field
$\varphi$. -/
def partialZ (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun z => φ (p.1, z)) p.2

/-- **Boundary gradient trace.** The trace $(\partial_x \varphi, \partial_z \varphi)$ at $p$,
taken as the derivative of $\varphi$ within the closed flow region $\overline{\Omega}$ minus the
finite set of corner points. -/
def boundaryGrad (L : ℝ) (η : ℝ → ℝ) (corners : Finset (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  (fderivWithin ℝ φ (closure (seepageDomain L η) \ (corners : Set (ℝ × ℝ))) p (1, 0),
    fderivWithin ℝ φ (closure (seepageDomain L η) \ (corners : Set (ℝ × ℝ))) p (0, 1))

/-- **Darcy discharge.** The discharge per unit width through the vertical section at $x$:
$q(x) = -K \int_0^{\eta(x)} \partial_x \varphi(x, z)\,dz$. -/
def darcyDischarge (K : ℝ) (η : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  -K * ∫ z in (0 : ℝ)..η x, partialX φ (x, z)

/-- **Dupuit discharge.** The discharge $K (H_1^2 - H_2^2) / (2L)$. -/
def dupuitDischarge (K H₁ H₂ L : ℝ) : ℝ :=
  K * (H₁ ^ 2 - H₂ ^ 2) / (2 * L)

/-- **Charny's exact Dupuit seepage discharge.**
Let a homogeneous isotropic aquifer of conductivity $K > 0$ on the impermeable base $z = 0$ occupy
$0 < x < L$, with reservoir levels $H_1$ at $x = 0$ and $H_2$ at $x = L$, $0 \le H_2 < H_1$. Let the
free surface $\eta$ be continuous on $[0, L]$, piecewise $C^1$, positive on $(0, L)$, with
$\eta(0) = H_1$ and $\eta(L) \ge H_2$, and let the head $\varphi$ be harmonic in
$\Omega = \{0 < x < L,\ 0 < z < \eta(x)\}$, bounded, continuous on $\overline{\Omega}$, $C^1$ up to
the boundary except at finitely many corner points, with integrable traces
$\partial_x \varphi(x, \cdot)$. Assume $\varphi = H_1$ on $x = 0$; $\varphi = H_2$ on $x = L$,
$0 < z < H_2$; $\varphi = z$ on the seepage face $x = L$, $H_2 < z < \eta(L)$;
$\partial_z \varphi = 0$ on $z = 0$; and $\varphi = z$ with zero normal flux
$-\eta' \partial_x \varphi + \partial_z \varphi = 0$ on $z = \eta(x)$. Then for every $0 < x < L$
the Darcy discharge $q = -K \int_0^{\eta(x)} \partial_x \varphi\,dz$ equals the Dupuit value
$K (H_1^2 - H_2^2)/(2L)$.

Sources: J. Dupuit, *Études théoriques et pratiques sur le mouvement des eaux dans les canaux
découverts et à travers les terrains perméables*, 2nd ed., Dunod, Paris (1863); I. A. Charny,
*A rigorous derivation of Dupuit's formula for unconfined seepage with seepage surface*,
Doklady Akademii Nauk SSSR 79 (1951); P. Ya. Polubarinova-Kochina, *Theory of Ground Water
Movement*, Princeton University Press (1962); J. Bear, *Dynamics of Fluids in Porous Media*,
American Elsevier (1972). -/
public theorem_wanted charny_exact_dupuit_seepage_discharge
    (K L H₁ H₂ : ℝ) (η : ℝ → ℝ) (φ : ℝ × ℝ → ℝ)
    (corners : Finset (ℝ × ℝ)) (kinks : Finset ℝ)
    (hK : 0 < K) (hL : 0 < L) (hH₂ : 0 ≤ H₂) (hH : H₂ < H₁)
    (hη_cont : ContinuousOn η (Icc 0 L))
    (hη_pw : ContDiffOn ℝ 1 η (Ioo 0 L \ (kinks : Set ℝ)))
    (hη_pos : ∀ x ∈ Ioo 0 L, 0 < η x)
    (hη0 : η 0 = H₁) (hηL : H₂ ≤ η L)
    (hφ_smooth : ContDiffOn ℝ 2 φ (seepageDomain L η))
    (hφ_harm : ∀ p ∈ seepageDomain L η,
      partialX (partialX φ) p + partialZ (partialZ φ) p = 0)
    (hφ_cont : ContinuousOn φ (closure (seepageDomain L η)))
    (hφ_C1 : ContDiffOn ℝ 1 φ (closure (seepageDomain L η) \ (corners : Set (ℝ × ℝ))))
    (hφ_bdd : ∃ B : ℝ, ∀ p ∈ seepageDomain L η, |φ p| ≤ B)
    (hφ_trace : ∀ x ∈ Ioo 0 L,
      IntervalIntegrable (fun z => partialX φ (x, z)) volume 0 (η x))
    (hleft : ∀ z ∈ Ioo 0 H₁, φ (0, z) = H₁)
    (hright : ∀ z ∈ Ioo 0 H₂, φ (L, z) = H₂)
    (hseep : ∀ z ∈ Ioo H₂ (η L), φ (L, z) = z)
    (hbase : ∀ x ∈ Ioo 0 L, (x, 0) ∉ corners →
      (boundaryGrad L η corners φ (x, 0)).2 = 0)
    (hfree : ∀ x ∈ Ioo 0 L, φ (x, η x) = η x)
    (hnoflux : ∀ x ∈ Ioo 0 L \ (kinks : Set ℝ), (x, η x) ∉ corners →
      -deriv η x * (boundaryGrad L η corners φ (x, η x)).1 +
        (boundaryGrad L η corners φ (x, η x)).2 = 0) :
    ∀ x ∈ Ioo 0 L, darcyDischarge K η φ x = dupuitDischarge K H₁ H₂ L

/-! ## Theis's confined-aquifer similarity solution -/

/-- **Theis well function.** The exponential integral $W(u) = \int_u^\infty e^{-y} / y\,dy$. -/
def wellFunction (u : ℝ) : ℝ :=
  ∫ y in Ioi u, Real.exp (-y) / y

/-- **Theis similarity variable.** The variable $u = r^2 S / (4 T t)$. -/
def theisVariable (S T r t : ℝ) : ℝ :=
  r ^ 2 * S / (4 * T * t)

/-- **Theis drawdown.** The drawdown $s(r, t) = Q\, W(r^2 S / (4 T t)) / (4 \pi T)$. -/
def theisDrawdown (Q S T r t : ℝ) : ℝ :=
  Q / (4 * Real.pi * T) * wellFunction (theisVariable S T r t)

/-- **Radial derivative.** The radial partial derivative $\partial_r s(r, t)$. -/
def radialDeriv (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun ρ => s ρ t) r

/-- **Second radial derivative.** The second radial partial derivative $\partial_r^2 s(r, t)$. -/
def radialDeriv2 (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun ρ => deriv (fun ρ' => s ρ' t) ρ) r

/-- **Time derivative.** The time partial derivative $\partial_t s(r, t)$. -/
def timeDeriv (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun τ => s r τ) t

/-- **Radial confined-aquifer equation.** The drawdown $s$ solves
$S \partial_t s = T (\partial_r^2 s + \frac{1}{r} \partial_r s)$ at every $r > 0$, $t > 0$. -/
def IsRadialAquiferSolution (S T : ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ r t : ℝ, 0 < r → 0 < t →
    S * timeDeriv s r t = T * (radialDeriv2 s r t + (1 / r) * radialDeriv s r t)

/-- **Theis's nonequilibrium confined-aquifer similarity solution.**
For an infinite homogeneous confined aquifer of transmissivity $T > 0$ and storativity $S > 0$,
pumped at constant rate $Q > 0$ by a well of vanishing radius from $t = 0$:
1. $s(r, t) = Q W(u)/(4\pi T)$, $u = r^2 S/(4Tt)$, is $C^\infty$ on $r, t > 0$, solves
   $S \partial_t s = T (\partial_r^2 s + \frac{1}{r} \partial_r s)$, tends to $0$ as $t \to 0^+$
   (fixed $r > 0$) and as $r \to \infty$ (fixed $t > 0$), and satisfies the well condition
   $2\pi T r \partial_r s \to -Q$ as $r \to 0^+$;
2. it is the unique solution of the form $s = F(u)$ with $F \in C^2(0, \infty)$, $F(u) \to 0$ as
   $u \to \infty$, satisfying the equation and the well condition;
3. $W(u) = -\gamma - \ln u - \sum_{k \ge 1} (-u)^k / (k\, k!)$ for $u > 0$ (convergent), so
   $W(u) = -\gamma - \ln u + O(u)$ as $u \to 0^+$, which is the Cooper–Jacob approximation.

Sources: C. V. Theis, *The relation between the lowering of the piezometric surface and the
rate and duration of discharge of a well using ground-water storage*, Transactions, American
Geophysical Union 16 (1935); H. H. Cooper and C. E. Jacob, *A generalized graphical method for
evaluating formation constants and summarizing well-field history*, Transactions, American
Geophysical Union 27 (1946); J. Bear, *Dynamics of Fluids in Porous Media*, American Elsevier
(1972). -/
public theorem_wanted theis_confined_aquifer_similarity_solution
    (T S Q : ℝ) (hT : 0 < T) (hS : 0 < S) (hQ : 0 < Q) :
    let s := theisDrawdown Q S T
    ((∀ k : ℕ, ContDiffOn ℝ k (fun p : ℝ × ℝ => s p.1 p.2)
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) ∧
      IsRadialAquiferSolution S T s ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun t => s r t) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun r => s r t) atTop (𝓝 0)) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun r => 2 * Real.pi * T * r * radialDeriv s r t) (𝓝[>] 0) (𝓝 (-Q)))) ∧
    (∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Ioi 0) → Tendsto F atTop (𝓝 0) →
      IsRadialAquiferSolution S T (fun r t => F (theisVariable S T r t)) →
      (∀ t : ℝ, 0 < t →
        Tendsto (fun r => 2 * Real.pi * T * r *
            radialDeriv (fun r' t' => F (theisVariable S T r' t')) r t)
          (𝓝[>] 0) (𝓝 (-Q))) →
      ∀ u : ℝ, 0 < u → F u = Q / (4 * Real.pi * T) * wellFunction u) ∧
    (∀ u : ℝ, 0 < u →
      HasSum (fun k : ℕ => (-u) ^ (k + 1) / ((k + 1 : ℝ) * ((k + 1).factorial : ℝ)))
        (-Real.eulerMascheroniConstant - Real.log u - wellFunction u)) ∧
    (∃ C : ℝ, ∀ u : ℝ, 0 < u → u ≤ 1 →
      |wellFunction u - (-Real.eulerMascheroniConstant - Real.log u)| ≤ C * u)

/-! ## Horton–Rogers–Lapwood porous convection threshold -/

/-- **Rayleigh–Darcy number.** The dimensionless number
$\mathrm{Ra}_D = \rho_0 g \beta_T \Delta T K D / (\mu \kappa_m)$. -/
def rayleighDarcy (ρ₀ g βT ΔT K D μ κm : ℝ) : ℝ :=
  ρ₀ * g * βT * ΔT * K * D / (μ * κm)

/-- **Coordinate partial derivative.** The partial derivative $\partial_i f(x) = Df(x)\, e_i$ of
a field $f : \mathbb{R}^3 \to E$ in the $i$-th coordinate direction (coordinates $x_0 = x$,
$x_1 = y$, $x_2 = z$, with $z$ vertical). -/
def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (i : Fin 3) (x : Fin 3 → ℝ) : E :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

/-- **Laplacian.** The operator $\Delta f = \sum_i \partial_i^2 f$ on $\mathbb{R}^3$. -/
def laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) : E :=
  ∑ i, partialDeriv (partialDeriv f i) i x

/-- **Horizontal Laplacian.** The operator $\Delta_H f = \partial_x^2 f + \partial_y^2 f$. -/
def horizontalLaplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) : E :=
  partialDeriv (partialDeriv f 0) 0 x + partialDeriv (partialDeriv f 1) 1 x

/-- **Normal-mode field.** The field $c \sin(j\pi z)\, e^{i(kx + ly) + \sigma t}$ with complex
amplitude $c$, vertical mode number $j$, horizontal wavenumbers $(k, l)$ and complex growth rate
$\sigma$. -/
def normalModeField (c : ℂ) (j : ℕ) (k l : ℝ) (σ : ℂ) (x : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  c * (Real.sin ((j : ℝ) * Real.pi * x 2) : ℂ) *
    Complex.exp (Complex.I * ((k * x 0 + l * x 1 : ℝ) : ℂ) + σ * (t : ℂ))

/-- **Linearized Horton–Rogers–Lapwood normal mode.** A nontrivial normal mode
$w = W \sin(j\pi z)\, e^{i(kx+ly)+\sigma t}$,
$\theta = \Theta \sin(j\pi z)\, e^{i(kx+ly)+\sigma t}$ of the dimensionless Darcy–Boussinesq
equations linearized about the conduction state, in pressure-eliminated form:
$\Delta w = \mathrm{Ra}\, \Delta_H \theta$ (curl-curl of Darcy's law
$u = -\nabla p + \mathrm{Ra}\, \theta e_z$, $\nabla \cdot u = 0$) and
$\partial_t \theta = w + \Delta \theta$ in $0 < z < 1$; the impermeable isothermal conditions
$w = \theta = 0$ at $z = 0, 1$ hold by construction. -/
def IsLinearizedHRLMode (Ra : ℝ) (j : ℕ) (k l : ℝ) (σ W Θ : ℂ) : Prop :=
  (W ≠ 0 ∨ Θ ≠ 0) ∧
  ∀ (x : Fin 3 → ℝ) (t : ℝ), 0 < x 2 → x 2 < 1 →
    laplacian (fun y => normalModeField W j k l σ y t) x =
        (Ra : ℂ) * horizontalLaplacian (fun y => normalModeField Θ j k l σ y t) x ∧
    deriv (fun τ => normalModeField Θ j k l σ x τ) t =
        normalModeField W j k l σ x t + laplacian (fun y => normalModeField Θ j k l σ y t) x

/-- **Normal-mode growth rate.** The growth rate
$\sigma = \mathrm{Ra}\, a^2 / (j^2\pi^2 + a^2) - (j^2\pi^2 + a^2)$ of the mode with vertical
number $j$ and horizontal wavenumber $a$. -/
def hrlGrowthRate (Ra : ℝ) (j : ℕ) (a : ℝ) : ℝ :=
  Ra * a ^ 2 / ((j : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) - ((j : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2)

/-- **Linear stability of the conduction state.** Every normal mode with $j \ge 1$ and horizontal
wavenumber $a = \sqrt{k^2 + l^2} > 0$ has $\operatorname{Re} \sigma \le 0$. -/
def IsLinearlyStableConduction (Ra : ℝ) : Prop :=
  ∀ (j : ℕ) (k l : ℝ) (σ W Θ : ℂ), 0 < j → 0 < k ^ 2 + l ^ 2 →
    IsLinearizedHRLMode Ra j k l σ W Θ → σ.re ≤ 0

/-- **Periodicity cell.** The horizontal periodicity cell
$[0, \ell_0) \times [0, \ell_1) \times (0, 1)$ of the layer. -/
def periodicCell (ℓ₀ ℓ₁ : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 < ℓ₀ ∧ 0 ≤ x 1 ∧ x 1 < ℓ₁ ∧ 0 < x 2 ∧ x 2 < 1}

/-- **Thermal energy.** The squared $L^2$ norm $\int_{\mathrm{cell}} \theta^2$ of a temperature
perturbation over one periodicity cell. -/
def thermalEnergy (ℓ₀ ℓ₁ : ℝ) (θ : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ x in periodicCell ℓ₀ ℓ₁, θ x ^ 2

/-- **Nonlinear Darcy–Boussinesq perturbation.** A classical $C^2$ solution $(u, p, \theta)$,
horizontally $(\ell_0, \ell_1)$-periodic, of the full nonlinear dimensionless Darcy–Boussinesq
perturbation equations about the conduction state for $t > 0$ in $0 < z < 1$:
$u = -\nabla p + \mathrm{Ra}\, \theta e_z$, $\nabla \cdot u = 0$,
$\partial_t \theta + u \cdot \nabla \theta = w + \Delta \theta$ (with $w = u_z$), with
impermeable isothermal boundaries $w = \theta = 0$ at $z = 0, 1$. -/
def IsDarcyBoussinesqPerturbation (Ra ℓ₀ ℓ₁ : ℝ) (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (p θ : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) => u q.1 q.2) ∧
  ContDiff ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) => p q.1 q.2) ∧
  ContDiff ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) => θ q.1 q.2) ∧
  (∀ (t : ℝ) (x : Fin 3 → ℝ),
    u t (x + Pi.single 0 ℓ₀) = u t x ∧ u t (x + Pi.single 1 ℓ₁) = u t x ∧
    p t (x + Pi.single 0 ℓ₀) = p t x ∧ p t (x + Pi.single 1 ℓ₁) = p t x ∧
    θ t (x + Pi.single 0 ℓ₀) = θ t x ∧ θ t (x + Pi.single 1 ℓ₁) = θ t x) ∧
  (∀ (t : ℝ) (x : Fin 3 → ℝ), 0 < t → 0 < x 2 → x 2 < 1 →
    (∀ i : Fin 3, u t x i = -partialDeriv (p t) i x + (if i = 2 then Ra * θ t x else 0)) ∧
    ∑ i, partialDeriv (fun y => u t y i) i x = 0 ∧
    deriv (fun τ => θ τ x) t + ∑ i, u t x i * partialDeriv (θ t) i x =
      u t x 2 + laplacian (θ t) x) ∧
  (∀ (t : ℝ) (x : Fin 3 → ℝ), 0 ≤ t → (x 2 = 0 ∨ x 2 = 1) → u t x 2 = 0 ∧ θ t x = 0)

/-- **Horton–Rogers–Lapwood porous convection threshold.**
For a saturated porous layer $0 < z < D$ heated from below under the Darcy–Boussinesq equations,
with permeability $K$, viscosity $\mu$, reference density $\rho_0$, expansion coefficient $\beta_T$,
gravity $g$, effective diffusivity $\kappa_m$ and temperature difference $\Delta T$, all positive,
and $\mathrm{Ra}_D = \rho_0 g \beta_T \Delta T K D / (\mu \kappa_m)$:
1. every normal mode $\propto \sin(j\pi z)\, e^{i(kx+ly)+\sigma t}$ ($j \ge 1$,
   $a = \sqrt{k^2 + l^2} > 0$) has the real growth rate
   $\sigma = \mathrm{Ra}_D a^2/(j^2\pi^2 + a^2) - (j^2\pi^2 + a^2)$, and such a mode exists;
2. growth rates are real (principle of exchange of stabilities);
3. the neutral curve is $\mathrm{Ra}_D = (j^2\pi^2 + a^2)^2 / a^2$;
4. the conduction state is linearly stable iff $\mathrm{Ra}_D \le 4\pi^2$;
5. at $\mathrm{Ra}_D = 4\pi^2$ the marginal mode is exactly $j = 1$, $a = \pi$;
6. for $\mathrm{Ra}_D < 4\pi^2$, the energy method gives global nonlinear stability: there is
   $c > 0$ with $\|\theta(t)\|_{L^2}^2 \le e^{-ct} \|\theta(0)\|_{L^2}^2$ for every classical
   periodic perturbation.

Sources: C. W. Horton and F. T. Rogers, *Convection currents in a porous medium*, Journal of
Applied Physics 16 (1945); E. R. Lapwood, *Convection of a fluid in a porous medium*,
Proceedings of the Cambridge Philosophical Society 44 (1948); D. A. Nield and A. Bejan,
*Convection in Porous Media*, 5th ed., Springer (2017); B. Straughan, *The Energy Method,
Stability, and Nonlinear Convection*, 2nd ed., Springer (2004). -/
public theorem_wanted horton_rogers_lapwood_porous_convection
    (ρ₀ g βT ΔT K D μ κm : ℝ) (hρ₀ : 0 < ρ₀) (hg : 0 < g) (hβT : 0 < βT) (hΔT : 0 < ΔT)
    (hK : 0 < K) (hD : 0 < D) (hμ : 0 < μ) (hκm : 0 < κm) :
    let Ra := rayleighDarcy ρ₀ g βT ΔT K D μ κm
    (∀ (j : ℕ) (k l : ℝ), 0 < j → 0 < k ^ 2 + l ^ 2 →
      (∀ σ W Θ : ℂ, IsLinearizedHRLMode Ra j k l σ W Θ →
        σ = (hrlGrowthRate Ra j (Real.sqrt (k ^ 2 + l ^ 2)) : ℂ)) ∧
      ∃ W Θ : ℂ, IsLinearizedHRLMode Ra j k l
        (hrlGrowthRate Ra j (Real.sqrt (k ^ 2 + l ^ 2)) : ℂ) W Θ) ∧
    (∀ (j : ℕ) (k l : ℝ) (σ W Θ : ℂ), 0 < j → 0 < k ^ 2 + l ^ 2 →
      IsLinearizedHRLMode Ra j k l σ W Θ → σ.im = 0) ∧
    (∀ (j : ℕ) (a : ℝ), 0 < j → 0 < a →
      (hrlGrowthRate Ra j a = 0 ↔ Ra = ((j : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) ^ 2 / a ^ 2)) ∧
    (IsLinearlyStableConduction Ra ↔ Ra ≤ 4 * Real.pi ^ 2) ∧
    (Ra = 4 * Real.pi ^ 2 → ∀ (j : ℕ) (a : ℝ), 0 < j → 0 < a →
      (hrlGrowthRate Ra j a = 0 ↔ j = 1 ∧ a = Real.pi)) ∧
    (Ra < 4 * Real.pi ^ 2 → ∃ c > 0, ∀ (ℓ₀ ℓ₁ : ℝ) (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
      (p θ : ℝ → (Fin 3 → ℝ) → ℝ), 0 < ℓ₀ → 0 < ℓ₁ →
      IsDarcyBoussinesqPerturbation Ra ℓ₀ ℓ₁ u p θ →
      ∀ t : ℝ, 0 ≤ t → thermalEnergy ℓ₀ ℓ₁ (θ t) ≤ Real.exp (-c * t) * thermalEnergy ℓ₀ ℓ₁ (θ 0))

end

end WantedExt.EarthScience.GroundwaterFreeBoundaryPorousConvectionWanted
