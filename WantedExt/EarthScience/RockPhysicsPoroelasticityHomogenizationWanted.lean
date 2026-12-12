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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Rock physics, poroelasticity and homogenization

Formal target statements for Backus long-wavelength homogenization of finely
layered media, Gassmann fluid substitution, Biot's two compressional waves and
the slow P-wave, and Eshelby's ellipsoidal inclusion theorem.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.RockPhysicsPoroelasticityHomogenizationWanted

noncomputable section

/-- Partial derivative `∂_j f(x)` of a function on `ℝ³ = Fin 3 → ℝ`. -/
def pd (f : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s => f (Function.update x j s)) (x j)

/-- Euclidean norm `|x| = √(Σ x_i²)`. -/
def eucNorm (x : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- Kronecker delta `δ_ij`. -/
def kd (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- Isotropic stiffness `C_ijkl = λ δ_ij δ_kl + μ (δ_ik δ_jl + δ_il δ_jk)`. -/
def isoC (lam μ : ℝ) (i j k l : Fin 3) : ℝ :=
  lam * kd i j * kd k l + μ * (kd i k * kd j l + kd i l * kd j k)

/-! ## Backus averaging -/

/-- Thickness average `⟨g⟩ = ∫_0^1 g(ζ) dζ`. -/
def avg (g : ℝ → ℝ) : ℝ := ∫ ζ in (0 : ℝ)..1, g ζ

/-- Backus constants `(C₁₁, C₁₂, C₁₃, C₃₃, C₄₄, C₆₆)` for isotropic layers:
`C₃₃ = ⟨1/(λ+2μ)⟩⁻¹`, `C₁₃ = ⟨λ/(λ+2μ)⟩ C₃₃`, `C₄₄ = ⟨1/μ⟩⁻¹`, `C₆₆ = ⟨μ⟩`,
`C₁₁ = ⟨4μ(λ+μ)/(λ+2μ)⟩ + ⟨λ/(λ+2μ)⟩² C₃₃`, `C₁₂ = C₁₁ - 2C₆₆`. -/
def backusConstants (lam μ : ℝ → ℝ) : Fin 6 → ℝ :=
  let C33 := 1 / avg (fun ζ => 1 / (lam ζ + 2 * μ ζ))
  let r := avg (fun ζ => lam ζ / (lam ζ + 2 * μ ζ))
  let C66 := avg μ
  let C11 := avg (fun ζ => 4 * μ ζ * (lam ζ + μ ζ) / (lam ζ + 2 * μ ζ)) + r ^ 2 * C33
  ![C11, C11 - 2 * C66, r * C33, C33, 1 / avg (fun ζ => 1 / μ ζ), C66]

/-- Voigt index (`11→0, 22→1, 33→2, 23→3, 13→4, 12→5`). -/
def voigtIdx (i j : Fin 3) : Fin 6 :=
  if h : i = j then ⟨i.val, by have := i.isLt; omega⟩
  else ⟨6 - i.val - j.val, by
    have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    have := i.isLt
    have := j.isLt
    omega⟩

/-- Transversely isotropic Voigt matrix with axis `x₃` from
`k = (C₁₁, C₁₂, C₁₃, C₃₃, C₄₄, C₆₆)`. -/
def tiVoigt (k : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![k 0, k 1, k 2, 0, 0, 0;
     k 1, k 0, k 2, 0, 0, 0;
     k 2, k 2, k 3, 0, 0, 0;
     0, 0, 0, k 4, 0, 0;
     0, 0, 0, 0, k 4, 0;
     0, 0, 0, 0, 0, k 5]

/-- Stiffness tensor `C_ijkl = V_{voigt(ij), voigt(kl)}` of a Voigt matrix. -/
def ofVoigt (V : Matrix (Fin 6) (Fin 6) ℝ) (i j k l : Fin 3) : ℝ :=
  V (voigtIdx i j) (voigtIdx k l)

/-- Weak solution `(u, Du, uₜ)` of `ρ u_tt - ∂_j(C_ijkl ∂_l u_k) = f` on
`Ω × (0, T)` with clamped boundary and zero initial data: `u`, `Du`, `uₜ`
vanish outside `Ω`, are square integrable, `Du` and `uₜ` are the weak
gradient and time derivative of the zero extension (tests need not vanish at
`t = 0`, encoding `u(0) = 0`), and
`∫∫ (-ρ uₜ·∂ₜφ + C ∂u : ∂φ - f·φ) = 0` for `C¹` tests compactly supported in
`(-∞, T) × Ω` (encoding `uₜ(0) = 0`). -/
def IsWeakElastoSolution (Ω : Set (Fin 3 → ℝ)) (T : ℝ) (ρ : (Fin 3 → ℝ) → ℝ)
    (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (Du : ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ut : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  (∀ t x, x ∉ Ω → u t x = 0 ∧ Du t x = 0 ∧ ut t x = 0) ∧
  (∀ k, MemLp (fun p : ℝ × (Fin 3 → ℝ) => u p.1 p.2 k) 2
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
    MemLp (fun p : ℝ × (Fin 3 → ℝ) => ut p.1 p.2 k) 2
      ((volume.restrict (Ioc 0 T)).prod volume)) ∧
  (∀ k l, MemLp (fun p : ℝ × (Fin 3 → ℝ) => Du p.1 p.2 k l) 2
      ((volume.restrict (Ioc 0 T)).prod volume)) ∧
  ∀ φ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ,
    (∀ k, ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) => φ p.1 p.2 k)) →
    (∀ k, HasCompactSupport (fun p : ℝ × (Fin 3 → ℝ) => φ p.1 p.2 k)) →
    (∀ k l, (∫ t in (0 : ℝ)..T, ∫ x, u t x k * pd (fun y => φ t y k) l x) =
      -∫ t in (0 : ℝ)..T, ∫ x, Du t x k l * φ t x k) ∧
    ((∀ t x k, T ≤ t → φ t x k = 0) →
      (∀ k, (∫ t in (0 : ℝ)..T, ∫ x, u t x k * deriv (fun s => φ s x k) t) =
        -∫ t in (0 : ℝ)..T, ∫ x, ut t x k * φ t x k)) ∧
    ((∀ t x k, T ≤ t → φ t x k = 0) → (∀ t x k, x ∉ Ω → φ t x k = 0) →
      (∫ t in (0 : ℝ)..T, ∫ x, ∑ i,
        (-ρ x * ut t x i * deriv (fun s => φ s x i) t +
          (∑ j, ∑ k, ∑ l, C i j k l x * Du t x k l * pd (fun y => φ t y i) j x) -
          f t x i * φ t x i)) = 0)

/-- **Backus long-wavelength elastic homogenization.**
For `1`-periodic bounded measurable `λ, μ, ρ` with `μ ≥ μ_* > 0`,
`λ + 2μ/3 ≥ κ_* > 0`, `ρ ≥ ρ_* > 0`:
1. the Backus constants form a transversely isotropic positive definite
   stiffness (Voigt matrix `≻ 0`);
2. weak solutions `u^ε` of the clamped, zero-data layered problem with
   coefficients `λ(x₃/ε), μ(x₃/ε), ρ(x₃/ε)` converge to the homogenized
   solution `u⁰`: strongly in `L²(Ω × (0,T))` and with weakly converging
   gradients;
3. normal-incidence long waves have `ρ̄ v² ∈ {C₃₃, C₄₄}` (the acoustic tensor
   for direction `x₃` is `diag(C₄₄, C₄₄, C₃₃)`), and `C₆₆ ≥ C₄₄` with
   equality iff `μ` is a.e. constant.

Sources: G. E. Backus, *Long-wave elastic anisotropy produced by horizontal
layering*, Journal of Geophysical Research (1962); G. Mavko, T. Mukerji and
J. Dvorkin, *The Rock Physics Handbook*. -/
public theorem_wanted backus_long_wavelength_elastic_homogenization
    (lam μ ρ : ℝ → ℝ) (μs κs ρs : ℝ) (hμs : 0 < μs) (hκs : 0 < κs) (hρs : 0 < ρs)
    (hmeas : Measurable lam ∧ Measurable μ ∧ Measurable ρ)
    (hbdd : ∃ B : ℝ, ∀ ζ, |lam ζ| ≤ B ∧ |μ ζ| ≤ B ∧ |ρ ζ| ≤ B)
    (hper : ∀ ζ, lam (ζ + 1) = lam ζ ∧ μ (ζ + 1) = μ ζ ∧ ρ (ζ + 1) = ρ ζ)
    (hlow : ∀ ζ, μs ≤ μ ζ ∧ κs ≤ lam ζ + 2 / 3 * μ ζ ∧ ρs ≤ ρ ζ) :
    let k := backusConstants lam μ
    let Ceff := ofVoigt (tiVoigt k)
    (tiVoigt k).PosDef ∧
    (∀ (Ω : Set (Fin 3 → ℝ)) (T : ℝ) (f : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ),
      IsOpen Ω → Bornology.IsBounded Ω → 0 < T →
      (∀ i, MemLp (fun p : ℝ × (Fin 3 → ℝ) => f p.1 p.2 i) 2
        ((volume.restrict (Ioc 0 T)).prod volume)) →
      ∀ (u : ℝ → ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Du : ℝ → ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (ut : ℝ → ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ),
      (∀ ε > 0, IsWeakElastoSolution Ω T (fun x => ρ (x 2 / ε))
        (fun i j k' l x => isoC (lam (x 2 / ε)) (μ (x 2 / ε)) i j k' l) f
        (u ε) (Du ε) (ut ε)) →
      ∀ (u0 : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (Du0 : ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
        (ut0 : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ),
      IsWeakElastoSolution Ω T (fun _ => avg ρ) (fun i j k' l _ => Ceff i j k' l) f u0 Du0 ut0 →
      Tendsto (fun ε => ∫ t in (0 : ℝ)..T, ∫ x, ∑ i, (u ε t x i - u0 t x i) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ∀ (g : ℝ → (Fin 3 → ℝ) → ℝ) (i l : Fin 3), Continuous (fun p : ℝ × (Fin 3 → ℝ) => g p.1 p.2) →
        HasCompactSupport (fun p : ℝ × (Fin 3 → ℝ) => g p.1 p.2) →
        Tendsto (fun ε => ∫ t in (0 : ℝ)..T, ∫ x, Du ε t x i l * g t x)
          (nhdsWithin 0 (Ioi 0)) (nhds (∫ t in (0 : ℝ)..T, ∫ x, Du0 t x i l * g t x))) ∧
    (∀ i m, Ceff i 2 m 2 = if i = m then (if i = 2 then k 3 else k 4) else 0) ∧
    k 4 ≤ k 5 ∧
    (k 4 = k 5 ↔ ∃ μ₀ : ℝ, ∀ᵐ ζ ∂(volume.restrict (Icc (0 : ℝ) 1)), μ ζ = μ₀)

/-! ## Gassmann and Biot -/

/-- Biot–Willis coefficient `α = 1 - K_dry / K₀`. -/
def biotWillis (Kdry K0 : ℝ) : ℝ := 1 - Kdry / K0

/-- Biot modulus `M` with `1/M = φ/K_fl + (α - φ)/K₀`. -/
def biotModulus (Kdry K0 Kfl φ : ℝ) : ℝ :=
  1 / (φ / Kfl + (biotWillis Kdry K0 - φ) / K0)

/-- Gassmann saturated bulk modulus `K_sat = K_dry + α² M`. -/
def gassmannKsat (Kdry K0 Kfl φ : ℝ) : ℝ :=
  Kdry + biotWillis Kdry K0 ^ 2 * biotModulus Kdry K0 Kfl φ

/-- **Gassmann's poroelastic fluid-substitution theorem.**
For `0 < K_dry < K₀`, `0 < K_fl ≤ K₀`, `φ ∈ (0, 1)`: in the linear
poroelastic (Biot–Willis) constitutive law `σ = K_dry ε - α p`,
`ζ = α ε + p / M`, undrained loading (`ζ = 0`) gives the bulk modulus
`K_sat = K_dry + α²M = K_dry + (1 - K_dry/K₀)² / (φ/K_fl + (1-φ)/K₀ - K_dry/K₀²)`,
the shear modulus is the fluid-independent `μ_sat = μ_dry` (the fluid
carries no shear), the equivalent form
`K_sat/(K₀ - K_sat) = K_dry/(K₀ - K_dry) + K_fl/(φ(K₀ - K_fl))` holds when
`K_fl ≠ K₀`, `K_dry ≤ K_sat ≤ K₀`, and the low-frequency speeds are
`V_P = √((K_sat + 4μ/3)/ρ_sat)`, `V_S = √(μ/ρ_sat)`, positive.

Sources: F. Gassmann, *Über die Elastizität poröser Medien*,
Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich (1951);
G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*. -/
public theorem_wanted gassmann_poroelastic_fluid_substitution
    (Kdry K0 Kfl φ μdry ρ0 ρfl : ℝ) (hKdry : 0 < Kdry) (hK0 : Kdry < K0)
    (hKfl : 0 < Kfl) (hKflK0 : Kfl ≤ K0) (hφ : 0 < φ) (hφ1 : φ < 1) (hμ : 0 < μdry)
    (hρ0 : 0 < ρ0) (hρfl : 0 < ρfl) :
    let α := biotWillis Kdry K0
    let M := biotModulus Kdry K0 Kfl φ
    let Ksat := gassmannKsat Kdry K0 Kfl φ
    let ρsat := (1 - φ) * ρ0 + φ * ρfl
    (∀ ε p σ : ℝ, α * ε + p / M = 0 → σ = Kdry * ε - α * p → σ = Ksat * ε) ∧
    Ksat = Kdry + (1 - Kdry / K0) ^ 2 / (φ / Kfl + (1 - φ) / K0 - Kdry / K0 ^ 2) ∧
    (Kfl ≠ K0 → Ksat / (K0 - Ksat) = Kdry / (K0 - Kdry) + Kfl / (φ * (K0 - Kfl))) ∧
    Kdry ≤ Ksat ∧ Ksat ≤ K0 ∧ 0 < M ∧
    0 < Real.sqrt ((Ksat + 4 / 3 * μdry) / ρsat) ∧ 0 < Real.sqrt (μdry / ρsat) ∧
    Real.sqrt ((Ksat + 4 / 3 * μdry) / ρsat) ^ 2 * ρsat = Ksat + 4 / 3 * μdry

/-- Biot dispersion determinant for a compressional plane wave
`e^{i(kx - ωt)}`, with `b = η/κ`:
`(Hk² - ρω²)(Mk² - mω² - iωb) - (Ck² - ρ_f ω²)²`, as a function of `k²`. -/
def biotDet (H C M ρ ρf m b ω : ℝ) (k2 : ℂ) : ℂ :=
  ((H : ℂ) * k2 - (ρ * ω ^ 2 : ℝ)) * ((M : ℂ) * k2 - (m * ω ^ 2 : ℝ) - Complex.I * (ω * b : ℝ)) -
    ((C : ℂ) * k2 - (ρf * ω ^ 2 : ℝ)) ^ 2

/-- **Biot poroelastic waves and the slow P-wave.**
With `A = [[H, C], [C, M]] ≻ 0`, `B = [[ρ, ρ_f], [ρ_f, m]] ≻ 0`:
1. (`η = 0`) a shear plane wave exists iff `v² = μ/(ρ - ρ_f²/m)`; a
   compressional one iff `v²` solves
   `(ρm - ρ_f²)v⁴ - (Hm + Mρ - 2Cρ_f)v² + (HM - C²) = 0`; the two roots are
   real, positive, `v_fast² ≥ v_slow² > 0`, distinct unless `A = cB`;
2. (`η > 0`) the dispersion relation has exactly two roots `k²(ω)`; as
   `ω → 0⁺` the fast one has `ω²/k² → H/ρ` and the slow one has
   `k² / (iω) → 1/D` with `D = (κ/η)(HM - C²)/H > 0` (diffusion).

Sources: M. A. Biot, *Theory of propagation of elastic waves in a
fluid-saturated porous solid I, II*, Journal of the Acoustical Society of
America (1956); G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics
Handbook*. -/
public theorem_wanted biot_poroelastic_slow_p_wave_theorem
    (φ ρs ρf T η κ μ Kdry α M : ℝ) (hφ : 0 < φ) (hφ1 : φ < 1) (hρs : 0 < ρs)
    (hρf : 0 < ρf) (hT : 1 ≤ T) (hη : 0 ≤ η) (hκ : 0 < κ) (hμ : 0 < μ) :
    let ρ := (1 - φ) * ρs + φ * ρf
    let m := T * ρf / φ
    let H := Kdry + α ^ 2 * M + 4 / 3 * μ
    let C := α * M
    (!![H, C; C, M] : Matrix (Fin 2) (Fin 2) ℝ).PosDef →
    (!![ρ, ρf; ρf, m] : Matrix (Fin 2) (Fin 2) ℝ).PosDef →
    (η = 0 →
      (∀ k ω : ℝ, k ≠ 0 → ω ≠ 0 →
        ((∃ U : Fin 2 → ℝ, U ≠ 0 ∧ μ * k ^ 2 * U 0 = ω ^ 2 * (ρ * U 0 + ρf * U 1) ∧
            0 = ω ^ 2 * (ρf * U 0 + m * U 1)) ↔ (ω / k) ^ 2 = μ / (ρ - ρf ^ 2 / m)) ∧
        ((∃ U : Fin 2 → ℝ, U ≠ 0 ∧
            k ^ 2 * (H * U 0 + C * U 1) = ω ^ 2 * (ρ * U 0 + ρf * U 1) ∧
            k ^ 2 * (C * U 0 + M * U 1) = ω ^ 2 * (ρf * U 0 + m * U 1)) ↔
          (ρ * m - ρf ^ 2) * (ω / k) ^ 4 - (H * m + M * ρ - 2 * C * ρf) * (ω / k) ^ 2 +
            (H * M - C ^ 2) = 0)) ∧
      ∃ vf vs : ℝ, 0 < vs ∧ vs ≤ vf ∧
        (∀ x : ℝ, (ρ * m - ρf ^ 2) * x ^ 2 - (H * m + M * ρ - 2 * C * ρf) * x +
          (H * M - C ^ 2) = 0 ↔ x = vf ^ 2 ∨ x = vs ^ 2) ∧
        (vs = vf ↔ ∃ c : ℝ, !![H, C; C, M] = c • (!![ρ, ρf; ρf, m] : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    (0 < η →
      let D := κ / η * (H * M - C ^ 2) / H
      0 < D ∧
      ∃ kf2 ks2 : ℝ → ℂ,
        (∀ ω : ℝ, 0 < ω → ∀ k2 : ℂ,
          biotDet H C M ρ ρf m (η / κ) ω k2 = 0 ↔ k2 = kf2 ω ∨ k2 = ks2 ω) ∧
        Tendsto (fun ω : ℝ => ((ω ^ 2 : ℝ) : ℂ) / kf2 ω) (nhdsWithin 0 (Ioi 0))
          (nhds ((H / ρ : ℝ) : ℂ)) ∧
        Tendsto (fun ω : ℝ => ks2 ω / (Complex.I * ω)) (nhdsWithin 0 (Ioi 0))
          (nhds ((1 / D : ℝ) : ℂ)))

/-! ## Eshelby -/

/-- Isotropic compliance action `C⁻¹ : σ = σ/(2μ) - λ tr(σ) I / (2μ(3λ + 2μ))`. -/
def isoCompliance (lam μ : ℝ) (σ : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  σ i j / (2 * μ) - lam * (∑ k, σ k k) * kd i j / (2 * μ * (3 * lam + 2 * μ))

/-- Tensor action `(A : e)_ij = Σ_kl A_ijkl e_kl`. -/
def tact (A : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (e : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ k, ∑ l, A i j k l * e k l

/-- Ellipsoid `{x : Σ x_i² / a_i² < 1}`. -/
def ellipsoid (a : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := {x | ∑ i, x i ^ 2 / a i ^ 2 < 1}

/-- `u` solves `∂_j(C_ijkl(∂_l u_k - e_kl)) = 0` weakly on `ℝ³`, where the
stiffness is `Cin` on `Ω`, `Cout` outside, and `e` is the eigenstrain field;
`u` is Lipschitz (so `∂u` exists a.e.). -/
def IsWeakInclusionSolution (Ω : Set (Fin 3 → ℝ)) (Cin Cout : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (e : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (u : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  (∃ L : NNReal, LipschitzWith L u) ∧
  ∀ φ : (Fin 3 → ℝ) → Fin 3 → ℝ, (∀ i, ContDiff ℝ 1 (fun x => φ x i)) →
    (∀ i, HasCompactSupport (fun x => φ x i)) →
    open Classical in
    ∫ x, ∑ i, ∑ j, ∑ k, ∑ l, (if x ∈ Ω then Cin i j k l else Cout i j k l) *
      (pd (fun y => u y k) l x - e x k l) * pd (fun y => φ y i) j x = 0

/-- `∂u → 0` at infinity (where defined). -/
def GradDecays (u : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ ε > 0, ∃ R, ∀ x, R < eucNorm x → ∀ k l, |pd (fun y => u y k) l x| < ε

/-- **Eshelby's ellipsoidal inclusion theorem.**
For an isotropic solid (`μ > 0`, `3λ + 2μ > 0`, `ν = λ/(2(λ + μ))`):
1. there is a constant Eshelby tensor `S`, depending only on `ν` and the
   ratios `a₁ : a₂ : a₃`, such that every solution with uniform eigenstrain
   `ε* χ_Ω` and decaying gradient has uniform interior strain `S : ε*` and
   uniform interior stress `C : (S - I) : ε*`;
2. for a sphere `S_ijkl = (5ν-1)/(15(1-ν)) δ_ij δ_kl
   + (4-5ν)/(15(1-ν)) (δ_ik δ_jl + δ_il δ_jk)`;
3. for an isotropic inhomogeneity `C*` under remote strain `ε^∞`, the interior
   strain is uniform and solves `ε + S : C⁻¹ : (C* - C) : ε = ε^∞` (the
   unique solution when that map is injective on symmetric matrices).

Sources: J. D. Eshelby, *The determination of the elastic field of an
ellipsoidal inclusion, and related problems*, Proceedings of the Royal Society
A (1957); G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*. -/
public theorem_wanted eshelby_ellipsoidal_inclusion_theorem :
    ∃ Sf : ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
      (∀ ν (a : Fin 3 → ℝ) (t : ℝ), 0 < t → Sf ν (t • a) = Sf ν a) ∧
      ∀ (lam μ : ℝ) (a : Fin 3 → ℝ), 0 < μ → 0 < 3 * lam + 2 * μ → (∀ i, 0 < a i) →
        let ν := lam / (2 * (lam + μ))
        let S := Sf ν a
        let C := isoC lam μ
        (∀ (es : Fin 3 → Fin 3 → ℝ) (u : (Fin 3 → ℝ) → Fin 3 → ℝ),
          (∀ k l, es k l = es l k) →
          IsWeakInclusionSolution (ellipsoid a) C C
            (fun x k l => open Classical in if x ∈ ellipsoid a then es k l else 0) u →
          GradDecays u →
          ∀ x ∈ ellipsoid a, DifferentiableAt ℝ u x →
            (∀ i j, (pd (fun y => u y i) j x + pd (fun y => u y j) i x) / 2 = tact S es i j) ∧
            ∀ i j, ∑ k, ∑ l, C i j k l * ((pd (fun y => u y k) l x +
              pd (fun y => u y l) k x) / 2 - es k l) =
                tact C (fun k l => tact S es k l - es k l) i j) ∧
        ((∀ i, a i = a 0) → ∀ i j k l,
          S i j k l = (5 * ν - 1) / (15 * (1 - ν)) * kd i j * kd k l +
            (4 - 5 * ν) / (15 * (1 - ν)) * (kd i k * kd j l + kd i l * kd j k)) ∧
        (∀ (lam' μ' : ℝ) (einf : Fin 3 → Fin 3 → ℝ) (u : (Fin 3 → ℝ) → Fin 3 → ℝ),
          0 < μ' → 0 < 3 * lam' + 2 * μ' →
          (∀ k l, einf k l = einf l k) →
          let L : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ := fun e i j =>
            e i j + tact S (isoCompliance lam μ (fun k l => tact (isoC lam' μ') e k l -
              tact C e k l)) i j
          (∀ e e', (∀ k l, e k l = e l k) → (∀ k l, e' k l = e' l k) → L e = L e' → e = e') →
          IsWeakInclusionSolution (ellipsoid a) (isoC lam' μ') C (fun _ _ _ => 0)
            (fun x i => u x i + ∑ j, einf i j * x j) →
          GradDecays u →
          ∃ e : Fin 3 → Fin 3 → ℝ, L e = einf ∧ ∀ x ∈ ellipsoid a, DifferentiableAt ℝ u x →
            ∀ i j, einf i j + (pd (fun y => u y i) j x + pd (fun y => u y j) i x) / 2 = e i j)

end

end WantedExt.EarthScience.RockPhysicsPoroelasticityHomogenizationWanted
