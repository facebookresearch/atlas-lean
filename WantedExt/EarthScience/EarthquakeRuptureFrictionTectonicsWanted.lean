/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Earthquake rupture, friction and tectonics

Formal target statements for the Rice–Ruina critical stiffness of
rate-and-state friction, Kostrov's self-similar shear crack and seismic strain
summation, and the Davis–Suppe–Dahlen critical Coulomb wedge.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.EarthquakeRuptureFrictionTectonicsWanted

noncomputable section

/-! ## Rate-and-state friction -/

/-- Rate-and-state friction `μ_f(V, θ) = μ₀ + a ln(V/V₀) + b ln(V₀θ/D_c)`. -/
def rsFriction (μ₀ a b V₀ Dc V θ : ℝ) : ℝ :=
  μ₀ + a * Real.log (V / V₀) + b * Real.log (V₀ * θ / Dc)

/-- State evolution: aging law `θ̇ = 1 - Vθ/D_c` (`slip = false`) or slip law
`θ̇ = -(Vθ/D_c) ln(Vθ/D_c)` (`slip = true`). -/
def stateRate (slip : Bool) (Dc V θ : ℝ) : ℝ :=
  if slip then -(V * θ / Dc) * Real.log (V * θ / Dc) else 1 - V * θ / Dc

/-- Inertial spring-block system in `X = (δ - V₀t, V, θ)`, mass `m > 0`:
`Ẋ₀ = V - V₀`, `m V̇ = -k X₀ - σ μ_f(V, θ)`, `θ̇ = stateRate`. -/
def blockField (slip : Bool) (m k σ μ₀ a b V₀ Dc : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![X 1 - V₀, (-k * X 0 - σ * rsFriction μ₀ a b V₀ Dc (X 1) (X 2)) / m,
    stateRate slip Dc (X 1) (X 2)]

/-- Quasi-static (`m = 0`) system in `Y = (V, θ)`, from differentiating the
force balance `k(V₀t - δ) = σ μ_f`:
`V̇ = (V/a)((k/σ)(V₀ - V) - b θ̇/θ)`, `θ̇ = stateRate`. -/
def quasiStaticField (slip : Bool) (k σ a b V₀ Dc : ℝ) (Y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Y 0 / a * (k / σ * (V₀ - Y 0) - b * stateRate slip Dc (Y 0) (Y 1) / Y 1),
    stateRate slip Dc (Y 0) (Y 1)]

/-- `s` is an eigenvalue of the real matrix `J`: `det(J - s I) = 0` over `ℂ`. -/
def IsEigenvalue {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) : Prop :=
  (J.map (algebraMap ℝ ℂ) - s • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0

/-- Linear asymptotic stability: every eigenvalue has negative real part. -/
def LinStable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s, IsEigenvalue J s → s.re < 0

/-- Linear instability: some eigenvalue has positive real part. -/
def LinUnstable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ s, IsEigenvalue J s ∧ 0 < s.re

/-- **Rice–Ruina critical stiffness for rate-and-state friction.**
With `𝓜 = m V₀²/(σ D_c)`, linearizing at steady sliding `V = V₀`,
`θ = D_c/V₀` (for either the aging or the slip law):
1. if `a ≥ b`, steady sliding is linearly stable for every `k > 0`;
2. if `b > a`, it is stable for `k > k_c` and unstable for `k < k_c`, with
   `k_c = σ(b - a)/D_c (1 + 𝓜/a)` (`k_c = σ(b - a)/D_c` when `m = 0`);
3. at `k = k_c` there are eigenvalues `±iω_c`,
   `ω_c = (V₀/D_c)√((k_c D_c/σ)/(𝓜 + a))` (`(V₀/D_c)√((b - a)/a)` when
   `m = 0`), and for `m > 0` the third eigenvalue is negative.

Sources: J. H. Dieterich, *Modeling of rock friction 1*, Journal of
Geophysical Research (1979); A. Ruina, *Slip instability and state variable
friction laws*, Journal of Geophysical Research (1983); J. R. Rice and
A. L. Ruina, *Stability of steady frictional slipping*, Journal of Applied
Mechanics (1983). -/
public theorem_wanted rice_ruina_rate_and_state_critical_stiffness
    (slip : Bool) (σ μ₀ a b V₀ Dc : ℝ) (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b)
    (hV₀ : 0 < V₀) (hDc : 0 < Dc) :
    let Jm : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun m k => LinearMap.toMatrix'
      (fderiv ℝ (blockField slip m k σ μ₀ a b V₀ Dc) ![-σ * μ₀ / k, V₀, Dc / V₀]).toLinearMap
    let J0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun k => LinearMap.toMatrix'
      (fderiv ℝ (quasiStaticField slip k σ a b V₀ Dc) ![V₀, Dc / V₀]).toLinearMap
    (∀ m k : ℝ, 0 < m → 0 < k →
      blockField slip m k σ μ₀ a b V₀ Dc ![-σ * μ₀ / k, V₀, Dc / V₀] = 0) ∧
    (∀ k : ℝ, 0 < k → quasiStaticField slip k σ a b V₀ Dc ![V₀, Dc / V₀] = 0) ∧
    (b ≤ a → (∀ m k : ℝ, 0 < m → 0 < k → LinStable (Jm m k)) ∧
      ∀ k : ℝ, 0 < k → LinStable (J0 k)) ∧
    (a < b →
      (∀ m : ℝ, 0 < m →
        let kc := σ * (b - a) / Dc * (1 + m * V₀ ^ 2 / (σ * Dc) / a)
        (∀ k, kc < k → LinStable (Jm m k)) ∧ (∀ k, 0 < k → k < kc → LinUnstable (Jm m k)) ∧
        let ωc := V₀ / Dc * Real.sqrt (kc * Dc / σ / (m * V₀ ^ 2 / (σ * Dc) + a))
        IsEigenvalue (Jm m kc) (Complex.I * ωc) ∧ IsEigenvalue (Jm m kc) (-(Complex.I * ωc)) ∧
        ∀ s, IsEigenvalue (Jm m kc) s → s ≠ Complex.I * ωc → s ≠ -(Complex.I * ωc) →
          s.im = 0 ∧ s.re < 0) ∧
      let kc0 := σ * (b - a) / Dc
      (∀ k, kc0 < k → LinStable (J0 k)) ∧ (∀ k, 0 < k → k < kc0 → LinUnstable (J0 k)) ∧
      let ωc0 := V₀ / Dc * Real.sqrt ((b - a) / a)
      IsEigenvalue (J0 kc0) (Complex.I * ωc0) ∧ IsEigenvalue (J0 kc0) (-(Complex.I * ωc0)))

/-! ## Kostrov crack and strain summation -/

/-- `w(x, y, t)` is a self-similar antiplane crack field with stress drop
`Δτ` and rupture speed `v`: zero for `t ≤ 0`, odd in `y`, homogeneous of
degree one with at most linear growth, continuous off the crack
`{y = 0, |x| ≤ vt}`, `C²` off the crack and the S-wave cone
`x² + y² = β²t²`, solving `w_tt = β² (w_xx + w_yy)` there, vanishing on
`y = 0` outside the crack, with face traction `μ ∂_y w(x, 0⁺, t) = -Δτ` for
`|x| < vt`. -/
def IsKostrovCrack (μ β v Δτ : ℝ) (w : ℝ → ℝ → ℝ → ℝ) : Prop :=
  let crack : Set (ℝ × ℝ × ℝ) := {p | p.2.1 = 0 ∧ 0 < p.2.2 ∧ |p.1| ≤ v * p.2.2}
  let cone : Set (ℝ × ℝ × ℝ) := {p | p.1 ^ 2 + p.2.1 ^ 2 = β ^ 2 * p.2.2 ^ 2}
  (∀ x y t, t ≤ 0 → w x y t = 0) ∧ (∀ x y t, w x (-y) t = -w x y t) ∧
  (∀ x y t (c : ℝ), 0 < c → w (c * x) (c * y) (c * t) = c * w x y t) ∧
  (∃ B : ℝ, ∀ x y t, |w x y t| ≤ B * (|x| + |y| + |t|)) ∧
  ContinuousOn (fun p : ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2) crackᶜ ∧
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2) (crack ∪ cone)ᶜ ∧
  (∀ x y t, (x, y, t) ∉ crack ∪ cone →
    deriv (fun t' => deriv (fun t'' => w x y t'') t') t =
      β ^ 2 * (deriv (fun x' => deriv (fun x'' => w x'' y t) x') x +
        deriv (fun y' => deriv (fun y'' => w x y'' t) y') y)) ∧
  (∀ x t, 0 < t → v * t < |x| → w x 0 t = 0) ∧
  (∀ x t, 0 < t → |x| < v * t →
    Tendsto (fun y => μ * deriv (fun y' => w x y' t) y) (nhdsWithin 0 (Ioi 0)) (nhds (-Δτ)))

/-- **Kostrov self-similar shear crack and seismic strain summation.**
1. For `0 < v < β` the self-similar antiplane crack problem has a unique
   solution; its slip is `D = C(v/β)(Δτ/μ)√(v²t² - x²)` with `C > 0` explicit,
   `C → 2` (static crack) as `v → 0`; the slip rate is
   `C(v/β)(Δτ/μ) v (1 - x²/(vt)²)^{-1/2}`, a function of `x/(vt)`, and the
   stress ahead of the tip has an inverse-square-root singularity (the
   circular three-dimensional analogue is not formalized here);
2. for faults with tangential slip `J` and normals `ν` (surface measures
   `dΣ_n`) in a region of volume `|V|`, with moment tensors
   `M_ij = μ ∫ (J_i ν_j + J_j ν_i) dΣ`, the average inelastic strain
   `|V|⁻¹ Σ ∫ ½(J_i ν_j + J_j ν_i) dΣ` equals `(2μ|V|)⁻¹ Σ_n M^{(n)}` and is
   trace-free; its rate over a time span `T` is that divided by `T`.

Sources: B. V. Kostrov, *Selfsimilar problems of propagation of shear cracks*,
Journal of Applied Mathematics and Mechanics (1964); B. V. Kostrov, *Seismic
moment and energy of earthquakes, and seismic flow of rock*, Izvestiya,
Physics of the Solid Earth (1974); K. Aki and P. G. Richards, *Quantitative
Seismology*, 2nd ed. (2002). -/
public theorem_wanted kostrov_self_similar_crack_and_seismic_strain
    (μ β : ℝ) (hμ : 0 < μ) (hβ : 0 < β) :
    (∃ C : ℝ → ℝ, (∀ r ∈ Ioo (0 : ℝ) 1, 0 < C r) ∧
      Tendsto C (nhdsWithin 0 (Ioi 0)) (nhds 2) ∧
      ∀ v Δτ : ℝ, 0 < v → v < β → 0 < Δτ →
        (∃! w : ℝ → ℝ → ℝ → ℝ, IsKostrovCrack μ β v Δτ w) ∧
        ∀ w, IsKostrovCrack μ β v Δτ w → ∀ x t : ℝ, 0 < t → |x| < v * t →
          Tendsto (fun y => w x y t - w x (-y) t) (nhdsWithin 0 (Ioi 0))
            (nhds (C (v / β) * (Δτ / μ) * Real.sqrt (v ^ 2 * t ^ 2 - x ^ 2))) ∧
          HasDerivAt (fun t' => C (v / β) * (Δτ / μ) * Real.sqrt (v ^ 2 * t' ^ 2 - x ^ 2))
            (C (v / β) * (Δτ / μ) * v / Real.sqrt (1 - x ^ 2 / (v * t) ^ 2)) t ∧
          ∃ Kt : ℝ, 0 < Kt ∧ Tendsto
            (fun x' => Real.sqrt (x' - v * t) * |μ * deriv (fun y => w x' y t) 0|)
            (nhdsWithin (v * t) (Ioi (v * t))) (nhds Kt)) ∧
    (∀ (N : ℕ) (dS : Fin N → Measure (Fin 3 → ℝ)) (J ν : Fin N → (Fin 3 → ℝ) → Fin 3 → ℝ)
      (Vol T : ℝ), 0 < Vol → 0 < T →
      (∀ n, IsFiniteMeasure (dS n)) →
      (∀ n i, Integrable (fun ξ => J n ξ i) (dS n)) →
      (∀ n, ∀ᵐ ξ ∂(dS n), ∑ i, J n ξ i * ν n ξ i = 0 ∧ ∑ i, ν n ξ i ^ 2 = 1) →
      let M : Fin N → Fin 3 → Fin 3 → ℝ := fun n i j =>
        μ * ∫ ξ, J n ξ i * ν n ξ j + J n ξ j * ν n ξ i ∂(dS n)
      let ε : Fin 3 → Fin 3 → ℝ := fun i j =>
        (1 / Vol) * ∑ n, ∫ ξ, (J n ξ i * ν n ξ j + J n ξ j * ν n ξ i) / 2 ∂(dS n)
      (∀ i j, ε i j = 1 / (2 * μ * Vol) * ∑ n, M n i j) ∧ (∑ i, ε i i = 0) ∧
      ∀ i j, ε i j / T = 1 / (2 * μ * Vol * T) * ∑ n, M n i j)

/-! ## Critical Coulomb wedge -/

/-- Dahlen angle `ψ(x) = ½ arcsin(sin x / sin φ) - x/2`. -/
def dahlenPsi (φ x : ℝ) : ℝ := Real.arcsin (Real.sin x / Real.sin φ) / 2 - x / 2

/-- Wedge `{x > 0, -x tan α < z < x tan β}` (`x` landward, `z` down). -/
def wedge (α β : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ -q.1 * Real.tan α < q.2 ∧ q.2 < q.1 * Real.tan β}

/-- `S = (σ_xx, σ_zz, σ_xz)` (compression positive) is a critical stress
field of the noncohesive Coulomb wedge: `C¹` near the closed wedge,
in equilibrium under gravity (`∂_x σ_xx + ∂_z σ_xz = 0`,
`∂_x σ_xz + ∂_z σ_zz = ρg`), traction-free on the surface `z = -x tan α`,
at compressive Coulomb failure everywhere for the effective stress with pore
pressure `p = λρg d` (`d = z + x tan α` the depth below the surface):
`√(((σ'_xx - σ'_zz)/2)² + σ_xz²) = ((σ'_xx + σ'_zz)/2) sin φ`,
`σ'_xx ≥ σ'_zz`, and on the verge of basal sliding:
`|τ_b| = μ_b (σ_n - λ_b ρ g d)` on `z = x tan β`. -/
def IsCriticalWedge (ρg φ lam lamb μb α β : ℝ) (S : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  let d : ℝ × ℝ → ℝ := fun q => q.2 + q.1 * Real.tan α
  (∃ U, IsOpen U ∧ closure (wedge α β) \ {0} ⊆ U ∧ ContDiffOn ℝ 1 S U) ∧
  (∀ q ∈ wedge α β,
    deriv (fun x => S (x, q.2) 0) q.1 + deriv (fun z => S (q.1, z) 2) q.2 = 0 ∧
    deriv (fun x => S (x, q.2) 2) q.1 + deriv (fun z => S (q.1, z) 1) q.2 = ρg) ∧
  (∀ x : ℝ, 0 < x →
    let q : ℝ × ℝ := (x, -x * Real.tan α)
    Real.sin α * S q 0 + Real.cos α * S q 2 = 0 ∧
      Real.sin α * S q 2 + Real.cos α * S q 1 = 0) ∧
  (∀ q ∈ wedge α β,
    let sx := S q 0 - lam * ρg * d q
    let sz := S q 1 - lam * ρg * d q
    Real.sqrt (((sx - sz) / 2) ^ 2 + S q 2 ^ 2) = (sx + sz) / 2 * Real.sin φ ∧ sz ≤ sx) ∧
  (∀ x : ℝ, 0 < x →
    let q : ℝ × ℝ := (x, x * Real.tan β)
    let nx := -Real.sin β
    let nz := Real.cos β
    let tx := S q 0 * nx + S q 2 * nz
    let tz := S q 2 * nx + S q 1 * nz
    let σn := tx * nx + tz * nz
    |tx * nz - tz * nx| = μb * (σn - lamb * ρg * d q))

/-- **Davis–Suppe–Dahlen critical Coulomb wedge.**
With `α' = arctan(tan α/(1 - λ))`, `φ_b' = arctan(μ_b(1 - λ_b)/(1 - λ))`,
`ψ₀ = ψ(α')`, `ψ_b = ψ(φ_b')`, assuming `μ_b(1 - λ_b) < (1 - λ) tan φ` and
`|tan α| ≤ (1 - λ) tan φ`:
1. the wedge admits a critical stress field iff `α + β = ψ_b - ψ₀`, and every
   critical field is depth times a constant tensor;
2. (small angles) `α + β = (β + μ_b(1 - λ_b))/(1 + (1 - λ)K) + o(|β| + μ_b)`,
   `K = 2 sin φ/(1 - sin φ)`, and `1 + K = (1 + sin φ)/(1 - sin φ)`;
3. raising `λ_b` strictly lowers the critical taper `ψ_b - ψ₀`.

Sources: D. Davis, J. Suppe and F. A. Dahlen, *Mechanics of fold-and-thrust
belts and accretionary wedges*, Journal of Geophysical Research (1983);
F. A. Dahlen, *Noncohesive critical Coulomb wedges: an exact solution*,
Journal of Geophysical Research (1984). -/
public theorem_wanted davis_suppe_dahlen_critical_taper_wedge
    (ρg φ lam : ℝ) (hρg : 0 < ρg) (hφ : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (hlam : 0 ≤ lam) (hlam1 : lam < 1) :
    let αp : ℝ → ℝ := fun α => Real.arctan (Real.tan α / (1 - lam))
    let φbp : ℝ → ℝ → ℝ := fun μb lamb => Real.arctan (μb * (1 - lamb) / (1 - lam))
    let K := 2 * Real.sin φ / (1 - Real.sin φ)
    (∀ μb lamb α β : ℝ, 0 < μb → 0 ≤ lamb → lamb < 1 →
      μb * (1 - lamb) < (1 - lam) * Real.tan φ →
      |Real.tan α| ≤ (1 - lam) * Real.tan φ →
      -(Real.pi / 2) < α → α < Real.pi / 2 → -(Real.pi / 2) < β → β < Real.pi / 2 →
      0 < α + β →
      ((∃ S, IsCriticalWedge ρg φ lam lamb μb α β S) ↔
        α + β = dahlenPsi φ (φbp μb lamb) - dahlenPsi φ (αp α)) ∧
      ∀ S, IsCriticalWedge ρg φ lam lamb μb α β S → ∃ T : Fin 3 → ℝ,
        ∀ q ∈ wedge α β, S q = (q.2 + q.1 * Real.tan α) • T) ∧
    (∀ lamb : ℝ, 0 ≤ lamb → lamb < 1 → ∀ ε > 0, ∃ δ > 0, ∀ α β μb : ℝ,
      |α| < δ → |β| < δ → 0 < μb → μb < δ →
      α + β = dahlenPsi φ (φbp μb lamb) - dahlenPsi φ (αp α) →
      |α + β - (β + μb * (1 - lamb)) / (1 + (1 - lam) * K)| ≤ ε * (|β| + μb)) ∧
    1 + K = (1 + Real.sin φ) / (1 - Real.sin φ) ∧
    (∀ μb : ℝ, 0 < μb →
      StrictAntiOn (fun lamb => dahlenPsi φ (φbp μb lamb))
        {lamb | 0 ≤ lamb ∧ lamb < 1 ∧ μb * (1 - lamb) < (1 - lam) * Real.tan φ})

end

end WantedExt.EarthScience.EarthquakeRuptureFrictionTectonicsWanted
