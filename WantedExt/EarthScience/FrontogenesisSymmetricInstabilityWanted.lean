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

/-- Horizontal partial derivative `∂_X Ψ (X, Z) = d/dX' Ψ (X', Z)` at `X' = X`. -/
def partialX (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  deriv (fun X' => Ψ X' Z) X

/-- Second horizontal partial derivative `∂_X² Ψ (X, Z)`. -/
def partialXX (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  deriv (fun X' => deriv (fun X'' => Ψ X'' Z) X') X

/-- Second vertical partial derivative `∂_Z² Ψ (X, Z)` (used at interior heights). -/
def partialZZ (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  deriv (fun Z' => deriv (fun Z'' => Ψ X Z'') Z') Z

/-- Vertical derivative `∂_Z Ψ (X, Z)` taken within the closed slab `0 ≤ Z ≤ H`
(one-sided on the lids `Z = 0` and `Z = H`). -/
def partialZSlab (H : ℝ) (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  derivWithin (fun Z' => Ψ X Z') (Icc 0 H) Z

/-- Time slice `(X, Z) ↦ Φ (X, Z, T)` of a function of `(X, Z, T)`. -/
def timeSlice (Φ : ℝ → ℝ → ℝ → ℝ) (T : ℝ) : ℝ → ℝ → ℝ :=
  fun X Z => Φ X Z T

/-- `Ψ` solves the Hoskins–Bretherton Neumann problem in geostrophic coordinates on the
strip `ℝ × [0, H]`: `Ψ` is `C²` on the closed strip,
`∂_X² Ψ + (f² / N²) ∂_Z² Ψ = f²` for `0 < Z < H`, `∂_Z Ψ = b₀` on `Z = 0`,
`∂_Z Ψ = b_H` on `Z = H`, and `∂_X Ψ → 0` as `|X| → ∞` uniformly in `Z ∈ [0, H]`. -/
def IsSGNeumannSolution (f N2 H : ℝ) (b0 bH : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Ψ p.1 p.2) (univ ×ˢ Icc 0 H) ∧
  (∀ X : ℝ, ∀ Z ∈ Ioo 0 H, partialXX Ψ X Z + f ^ 2 / N2 * partialZZ Ψ X Z = f ^ 2) ∧
  (∀ X : ℝ, partialZSlab H Ψ X 0 = b0 X) ∧
  (∀ X : ℝ, partialZSlab H Ψ X H = bH X) ∧
  (∀ ε > 0, ∃ R : ℝ, ∀ X : ℝ, R ≤ |X| → ∀ Z ∈ Icc 0 H, |partialX Ψ X Z| ≤ ε)

/-- Lower-lid buoyancy in geostrophic coordinates, advected by the deformation
`DX/Dt = -α X`: `b(X, 0, T) = β₀ (X e^{α T})`. -/
def hbLowerLid (α : ℝ) (β0 : ℝ → ℝ) (T X : ℝ) : ℝ :=
  β0 (X * Real.exp (α * T))

/-- Upper-lid buoyancy in geostrophic coordinates:
`b(X, H, T) = N² H + β_H (X e^{α T})`. -/
def hbUpperLid (α N2 H : ℝ) (βH : ℝ → ℝ) (T X : ℝ) : ℝ :=
  N2 * H + βH (X * Real.exp (α * T))

/-- Jacobian of the map from geostrophic to physical position,
`J = ∂x/∂X = 1 - f⁻² ∂_X² Φ` (equal to `f / (f + ∂_x v_g)`). -/
def hbJacobian (f : ℝ) (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  1 - partialXX Ψ X Z / f ^ 2

/-- Physical cross-front position `x = X - f⁻² ∂_X Φ`. -/
def hbPhysicalPosition (f : ℝ) (Ψ : ℝ → ℝ → ℝ) (X Z : ℝ) : ℝ :=
  X - partialX Ψ X Z / f ^ 2

/-- **Hoskins–Bretherton semigeostrophic frontogenesis.**
On an `f`-plane (`f > 0`) between rigid lids `Z = 0` and `Z = H`, with confluent strain
rate `α > 0` and uniform initial potential vorticity `q₀ > 0` (so `N² = q₀ / f`), let the
initial lid buoyancy be `β₀(X)` at `Z = 0` and `N² H + β_H(X)` at `Z = H`, where `β₀`,
`β_H` are smooth with bounded derivatives, share far-field limits `β₊ ≠ β₋` as
`X → ±∞`, are integrable perturbations of these limits on the half-lines, and satisfy
`∫ (β_H - β₀) dX = 0`. Then, in geostrophic coordinates `(X, Z, T)`:
1. There is a modified potential `Φ`, smooth on `ℝ × [0, H] × [0, ∞)`, which for every
   `T ≥ 0` solves `∂_X² Φ + (f² / N²) ∂_Z² Φ = f²` with Neumann data
   `∂_Z Φ = β₀(X e^{α T})` on `Z = 0`, `∂_Z Φ = N² H + β_H(X e^{α T})` on `Z = H`
   (the lid buoyancy is advected by `DX/Dt = -α X` and conserved, `Db/Dt = 0`), and
   `∂_X Φ → 0` as `|X| → ∞`; this determines `Φ` up to an additive constant.
2. The Jacobian `J = 1 - f⁻² ∂_X² Φ` tends to `1` as `|X| → ∞`, is harmonic in the
   stretched variables (`∂_X² J + (f² / N²) ∂_Z² J = 0`), and its infimum over the
   closed strip is attained (or approached) on a lid.
3. If initially `J > 0` (equivalently `f + ∂_x v_g > 0`), then the collapse time `T*`
   is finite and positive: for `0 ≤ T < T*`, `J > 0` and `X ↦ x = X - f⁻² ∂_X Φ` is an
   increasing bijection of each level; at `T*` the Jacobian vanishes at a lid point;
   and as `T ↑ T*` the lid relative vorticity `∂_x v_g = f (1 / J - 1)` and the lid
   cross-front buoyancy gradient `∂_x b = (∂_X b) / J` are unbounded (a surface front).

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

/-- Coordinate gradient `∇g(X) = (∂₁g(X), ∂₂g(X), ∂₃g(X))` on `ℝ³ = Fin 3 → ℝ`,
computed from the Fréchet derivative on the coordinate vectors. -/
def grad3 (g : (Fin 3 → ℝ) → ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ g X (Pi.single i 1)

/-- Dual semigeostrophic velocity in geostrophic coordinates,
`w(X) = J(X - ∇P*(X))` with `J(a₁, a₂, a₃) = (-a₂, a₁, 0)` (coordinates indexed from 0
here, so `w = (-(X₁ - ∂₁P*), X₀ - ∂₀P*, 0)`). -/
def sgDualVelocity (Pstar : (Fin 3 → ℝ) → ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(X 1 - grad3 Pstar X 1), X 0 - grad3 Pstar X 0, 0]

/-- **Benamou–Brenier–Cullen optimal-transport formulation of the semigeostrophic
equations (global weak existence for the dual problem).**
Let `Ω ⊆ ℝ³` be a bounded open set normalized to `|Ω| = 1` (with `f = 1`), and let
`ν₀ ≥ 0` be a compactly supported probability density in `L^p(ℝ³)` for some `p > 1`.
Then for every `T > 0` the dual problem
`∂_t ν + ∇_X · (ν w) = 0`, `w = J(X - ∇P_t*(X))`, `det D² P_t* = ν_t`,
`∇P_t*(X) ∈ Ω̄`, has a weak solution on `[0, T]`: `ν_t ≥ 0` with support in a fixed
ball, `ν ∈ L^∞(0, T; L^p)`, `P_t*` convex, `∇P_t*` pushing `ν_t` forward to Lebesgue
measure on `Ω` (the Brenier solution of the second boundary-value problem for the
Monge–Ampère equation) with `∇P_t* ∈ Ω̄` on the support of `ν_t`, the field `w` weakly
divergence-free, and the transport equation holding against every compactly supported
`C¹` test function on `[0, T) × ℝ³` with initial datum `ν₀`.

The physical-space equivalence for smooth solutions with `D² P_t` positive definite,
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

/-- Inertial frequency squared `F² = f (f - ∂_y U)`. -/
def siF2 (f Uy : ℝ) : ℝ := f * (f - Uy)

/-- Baroclinicity `S² = ∂_y B = -f ∂_z U` (thermal wind balance `f ∂_z U = -∂_y B`). -/
def siS2 (f Uz : ℝ) : ℝ := -f * Uz

/-- Ertel potential vorticity of the basic state,
`q = (f - ∂_y U) N² + ∂_z U ∂_y B` with `∂_y B = -f ∂_z U`. -/
def siErtelPV (f Uy Uz N2 : ℝ) : ℝ := (f - Uy) * N2 + Uz * (-f * Uz)

/-- Plane-wave growth rate squared
`σ²(l, m) = -(N² l² - 2 S² l m + F² m²) / (l² + m²)`. -/
def siGrowthRateSq (N2 F2 S2 l m : ℝ) : ℝ :=
  -(N2 * l ^ 2 - 2 * S2 * l * m + F2 * m ^ 2) / (l ^ 2 + m ^ 2)

/-- Smaller eigenvalue of the matrix with rows `(N², -S²)` and `(-S², F²)`:
`λ_min = (N² + F²)/2 - √(((N² - F²)/2)² + S⁴)`. -/
def siLambdaMin (N2 F2 S2 : ℝ) : ℝ :=
  (N2 + F2) / 2 - Real.sqrt (((N2 - F2) / 2) ^ 2 + S2 ^ 2)

/-- Maximal growth rate squared
`σ_max² = √(((N² - F²)/2)² + S⁴) - (N² + F²)/2 = -λ_min`. -/
def siSigmaMaxSq (N2 F2 S2 : ℝ) : ℝ :=
  Real.sqrt (((N2 - F2) / 2) ^ 2 + S2 ^ 2) - (N2 + F2) / 2

/-- Symmetric plane wave `ψ(t, y, z) = e^{σ t} cos(l y + m z)`. -/
def siPlaneWave (σ l m : ℝ) (t y z : ℝ) : ℝ :=
  Real.exp (σ * t) * Real.cos (l * y + m * z)

/-- Second partial derivative `∂_y² ψ(t, y, z)`. -/
def siDyy (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun y' => deriv (fun y'' => ψ t y'' z) y') y

/-- Second partial derivative `∂_z² ψ(t, y, z)`. -/
def siDzz (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun z' => deriv (fun z'' => ψ t y z'') z') z

/-- Mixed partial derivative `∂_y ∂_z ψ(t, y, z)`. -/
def siDyz (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun y' => deriv (fun z' => ψ t y' z') z) y

/-- Linearized symmetric-disturbance operator
`∂_t² ∇² ψ + N² ∂_y² ψ - 2 S² ∂_y ∂_z ψ + F² ∂_z² ψ`, with `∇² = ∂_y² + ∂_z²`. -/
def siOperator (N2 F2 S2 : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (t y z : ℝ) : ℝ :=
  deriv (fun t' => deriv (fun t'' => siDyy ψ t'' y z + siDzz ψ t'' y z) t') t +
    N2 * siDyy ψ t y z - 2 * S2 * siDyz ψ t y z + F2 * siDzz ψ t y z

/-- **Stone–Hoskins symmetric instability criterion.**
For an inviscid Boussinesq basic state on an `f`-plane (`f ≠ 0`) with uniform gradients
`∂_y U`, `∂_z U`, thermal wind balance `∂_y B = -f ∂_z U`, and `N² = ∂_z B > 0`:
0. `f q = F² N² - S⁴`.
1. The plane wave `e^{σ t} cos(l y + m z)`, `(l, m) ≠ (0, 0)`, solves the linearized
   symmetric equation iff `σ² = -(N² l² - 2 S² l m + F² m²) / (l² + m²)`; an
   exponentially growing (`σ > 0`) symmetric mode exists iff `f q < 0`
   (Hoskins' criterion).
2. The supremum of `σ²` over nonzero wavevectors is attained and equals
   `σ_max² = √(((N² - F²)/2)² + S⁴) - (N² + F²)/2 = -λ_min`, attained exactly by
   eigenvectors of `λ_min` for the matrix with rows `(N², -S²)`, `(-S², F²)`.
3. For uniform vertical shear `U = Λ z` (`∂_y U = 0`, `∂_z U = Λ ≠ 0`) with
   `Ri = N² / Λ²`: `f q = f² N² (1 - Ri⁻¹)`, so instability occurs iff `Ri < 1`; and for
   fixed `Ri ∈ (0, 1)`, `σ_max ~ |f| (Ri⁻¹ - 1)^{1/2}` as `N² / f² → ∞`
   (here `F² = f²`, `S² = -f Λ`, `Λ = √(N² / Ri)`).

Stone's comparison of symmetric, baroclinic and Kelvin–Helmholtz growth rates in the
non-geostrophic Eady problem (`Ri_c ≈ 0.95`) is an approximate numerical classification
described in the roadmap page and is not part of this target statement.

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
