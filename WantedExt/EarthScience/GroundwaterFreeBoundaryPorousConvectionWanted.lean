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

/-- Unconfined flow domain `Ω = {(x, z) : 0 < x < L, 0 < z < η(x)}` under the free surface
`z = η(x)`. -/
def seepageDomain (L : ℝ) (η : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < L ∧ 0 < p.2 ∧ p.2 < η p.1}

/-- Horizontal partial derivative `∂_x φ(x, z)`. -/
def partialX (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => φ (x, p.2)) p.1

/-- Vertical partial derivative `∂_z φ(x, z)`. -/
def partialZ (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun z => φ (p.1, z)) p.2

/-- Boundary gradient trace `(∂_x φ, ∂_z φ)` at `p`, taken as the derivative of `φ` within the
closed flow region `closure Ω` minus the finite set of corner points. -/
def boundaryGrad (L : ℝ) (η : ℝ → ℝ) (corners : Finset (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  (fderivWithin ℝ φ (closure (seepageDomain L η) \ (corners : Set (ℝ × ℝ))) p (1, 0),
    fderivWithin ℝ φ (closure (seepageDomain L η) \ (corners : Set (ℝ × ℝ))) p (0, 1))

/-- Darcy discharge per unit width through the vertical section at `x`:
`q(x) = -K ∫_0^{η(x)} ∂_x φ(x, z) dz`. -/
def darcyDischarge (K : ℝ) (η : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  -K * ∫ z in (0 : ℝ)..η x, partialX φ (x, z)

/-- Dupuit discharge `K (H₁² - H₂²) / (2L)`. -/
def dupuitDischarge (K H₁ H₂ L : ℝ) : ℝ :=
  K * (H₁ ^ 2 - H₂ ^ 2) / (2 * L)

/-- **Charny's exact Dupuit seepage discharge.**
Let a homogeneous isotropic aquifer of conductivity `K > 0` on the impermeable base `z = 0`
occupy `0 < x < L`, with reservoir levels `H₁` at `x = 0` and `H₂` at `x = L`,
`0 ≤ H₂ < H₁`. Let the free surface `η` be continuous on `[0, L]`, piecewise `C¹`, positive on
`(0, L)`, with `η(0) = H₁` and `η(L) ≥ H₂`, and let the head `φ` be harmonic in
`Ω = {0 < x < L, 0 < z < η(x)}`, bounded, continuous on `closure Ω`, `C¹` up to the boundary
except at finitely many corner points, with integrable traces `∂_x φ(x, ·)`. Assume `φ = H₁` on
`x = 0`; `φ = H₂` on `x = L`, `0 < z < H₂`; `φ = z` on the seepage face `x = L`,
`H₂ < z < η(L)`; `∂_z φ = 0` on `z = 0`; and `φ = z` with zero normal flux
`-η' ∂_x φ + ∂_z φ = 0` on `z = η(x)`. Then for every `0 < x < L` the Darcy discharge
`q = -K ∫_0^{η(x)} ∂_x φ dz` equals the Dupuit value `K (H₁² - H₂²)/(2L)`.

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

/-- Theis well function (exponential integral) `W(u) = ∫_u^∞ e^{-y} / y dy`. -/
def wellFunction (u : ℝ) : ℝ :=
  ∫ y in Ioi u, Real.exp (-y) / y

/-- Theis similarity variable `u = r² S / (4 T t)`. -/
def theisVariable (S T r t : ℝ) : ℝ :=
  r ^ 2 * S / (4 * T * t)

/-- Theis drawdown `s(r, t) = Q / (4 π T) · W(r² S / (4 T t))`. -/
def theisDrawdown (Q S T r t : ℝ) : ℝ :=
  Q / (4 * Real.pi * T) * wellFunction (theisVariable S T r t)

/-- Radial partial derivative `∂_r s(r, t)`. -/
def radialDeriv (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun ρ => s ρ t) r

/-- Second radial partial derivative `∂_r² s(r, t)`. -/
def radialDeriv2 (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun ρ => deriv (fun ρ' => s ρ' t) ρ) r

/-- Time partial derivative `∂_t s(r, t)`. -/
def timeDeriv (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun τ => s r τ) t

/-- `s` solves the radial confined-aquifer equation `S ∂_t s = T (∂_r² s + (1/r) ∂_r s)` at
every `r > 0`, `t > 0`. -/
def IsRadialAquiferSolution (S T : ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ r t : ℝ, 0 < r → 0 < t →
    S * timeDeriv s r t = T * (radialDeriv2 s r t + (1 / r) * radialDeriv s r t)

/-- **Theis's nonequilibrium confined-aquifer similarity solution.**
For an infinite homogeneous confined aquifer of transmissivity `T > 0` and storativity `S > 0`,
pumped at constant rate `Q > 0` by a well of vanishing radius from `t = 0`:
1. `s(r, t) = Q W(u)/(4πT)`, `u = r² S/(4Tt)`, is `C^∞` on `r, t > 0`, solves
   `S ∂_t s = T (∂_r² s + (1/r) ∂_r s)`, tends to `0` as `t → 0⁺` (fixed `r > 0`) and as
   `r → ∞` (fixed `t > 0`), and satisfies the well condition `2π T r ∂_r s → -Q` as `r → 0⁺`;
2. it is the unique solution of the form `s = F(u)` with `F ∈ C²(0, ∞)`, `F(u) → 0` as
   `u → ∞`, satisfying the equation and the well condition;
3. `W(u) = -γ - ln u - ∑_{k ≥ 1} (-u)^k / (k k!)` for `u > 0` (convergent), so
   `W(u) = -γ - ln u + O(u)` as `u → 0⁺`, which is the Cooper–Jacob approximation.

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

/-- Rayleigh–Darcy number `Ra_D = ρ₀ g β_T ΔT K D / (μ κ_m)`. -/
def rayleighDarcy (ρ₀ g βT ΔT K D μ κm : ℝ) : ℝ :=
  ρ₀ * g * βT * ΔT * K * D / (μ * κm)

/-- Partial derivative `∂_i f(x) = Df(x) eᵢ` of a field `f : ℝ³ → E` in the `i`-th coordinate
direction (`x 0 = x`, `x 1 = y`, `x 2 = z`, with `z` vertical). -/
def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (i : Fin 3) (x : Fin 3 → ℝ) : E :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

/-- Laplacian `Δf = ∑ᵢ ∂_i² f` on `ℝ³`. -/
def laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) : E :=
  ∑ i, partialDeriv (partialDeriv f i) i x

/-- Horizontal Laplacian `Δ_H f = ∂_x² f + ∂_y² f`. -/
def horizontalLaplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) : E :=
  partialDeriv (partialDeriv f 0) 0 x + partialDeriv (partialDeriv f 1) 1 x

/-- Normal-mode field `c sin(jπz) e^{i(kx + ly) + σt}` with complex amplitude `c`, vertical mode
number `j`, horizontal wavenumbers `(k, l)` and complex growth rate `σ`. -/
def normalModeField (c : ℂ) (j : ℕ) (k l : ℝ) (σ : ℂ) (x : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  c * (Real.sin ((j : ℝ) * Real.pi * x 2) : ℂ) *
    Complex.exp (Complex.I * ((k * x 0 + l * x 1 : ℝ) : ℂ) + σ * (t : ℂ))

/-- Nontrivial normal mode `w = W sin(jπz) e^{i(kx+ly)+σt}`, `θ = Θ sin(jπz) e^{i(kx+ly)+σt}`
of the dimensionless Darcy–Boussinesq equations linearized about the conduction state, in
pressure-eliminated form: `Δw = Ra Δ_H θ` (curl-curl of Darcy's law
`u = -∇p + Ra θ e_z`, `∇·u = 0`) and `∂_t θ = w + Δθ` in `0 < z < 1`; the impermeable isothermal
conditions `w = θ = 0` at `z = 0, 1` hold by construction. -/
def IsLinearizedHRLMode (Ra : ℝ) (j : ℕ) (k l : ℝ) (σ W Θ : ℂ) : Prop :=
  (W ≠ 0 ∨ Θ ≠ 0) ∧
  ∀ (x : Fin 3 → ℝ) (t : ℝ), 0 < x 2 → x 2 < 1 →
    laplacian (fun y => normalModeField W j k l σ y t) x =
        (Ra : ℂ) * horizontalLaplacian (fun y => normalModeField Θ j k l σ y t) x ∧
    deriv (fun τ => normalModeField Θ j k l σ x τ) t =
        normalModeField W j k l σ x t + laplacian (fun y => normalModeField Θ j k l σ y t) x

/-- Growth rate `σ = Ra a² / (j²π² + a²) - (j²π² + a²)` of the mode with vertical number `j`
and horizontal wavenumber `a`. -/
def hrlGrowthRate (Ra : ℝ) (j : ℕ) (a : ℝ) : ℝ :=
  Ra * a ^ 2 / ((j : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) - ((j : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2)

/-- Linear stability of the conduction state: every normal mode with `j ≥ 1` and horizontal
wavenumber `a = √(k² + l²) > 0` has `Re σ ≤ 0`. -/
def IsLinearlyStableConduction (Ra : ℝ) : Prop :=
  ∀ (j : ℕ) (k l : ℝ) (σ W Θ : ℂ), 0 < j → 0 < k ^ 2 + l ^ 2 →
    IsLinearizedHRLMode Ra j k l σ W Θ → σ.re ≤ 0

/-- Horizontal periodicity cell `[0, ℓ₀) × [0, ℓ₁) × (0, 1)` of the layer. -/
def periodicCell (ℓ₀ ℓ₁ : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 < ℓ₀ ∧ 0 ≤ x 1 ∧ x 1 < ℓ₁ ∧ 0 < x 2 ∧ x 2 < 1}

/-- Squared `L²` norm `∫_cell θ²` of a temperature perturbation over one periodicity cell. -/
def thermalEnergy (ℓ₀ ℓ₁ : ℝ) (θ : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ x in periodicCell ℓ₀ ℓ₁, θ x ^ 2

/-- Classical `C²` solution `(u, p, θ)`, horizontally `(ℓ₀, ℓ₁)`-periodic, of the full nonlinear
dimensionless Darcy–Boussinesq perturbation equations about the conduction state for `t > 0`
in `0 < z < 1`: `u = -∇p + Ra θ e_z`, `∇·u = 0`, `∂_t θ + u·∇θ = w + Δθ` (`w = u_z`), with
impermeable isothermal boundaries `w = θ = 0` at `z = 0, 1`. -/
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
For a saturated porous layer `0 < z < D` heated from below under the Darcy–Boussinesq
equations, with permeability `K`, viscosity `μ`, reference density `ρ₀`, expansion coefficient
`β_T`, gravity `g`, effective diffusivity `κ_m` and `ΔT`, all positive, and
`Ra_D = ρ₀ g β_T ΔT K D / (μ κ_m)`:
1. every normal mode `∝ sin(jπz) e^{i(kx+ly)+σt}` (`j ≥ 1`, `a = √(k² + l²) > 0`) has the real
   growth rate `σ = Ra_D a²/(j²π² + a²) - (j²π² + a²)`, and such a mode exists;
2. growth rates are real (principle of exchange of stabilities);
3. the neutral curve is `Ra_D = (j²π² + a²)² / a²`;
4. the conduction state is linearly stable iff `Ra_D ≤ 4π²`;
5. at `Ra_D = 4π²` the marginal mode is exactly `j = 1`, `a = π`;
6. for `Ra_D < 4π²`, the energy method gives global nonlinear stability: there is `c > 0` with
   `‖θ(t)‖²_{L²} ≤ e^{-ct} ‖θ(0)‖²_{L²}` for every classical periodic perturbation.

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
