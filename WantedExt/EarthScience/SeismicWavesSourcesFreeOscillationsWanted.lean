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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Seismic waves, sources and free oscillations

Formal target statements for Love-wave dispersion, the Burridge–Knopoff
representation theorem, the Backus–Mulcahy moment tensor, Knott–Zoeppritz
reflection and transmission, Lamb's problem by the Cagniard–de Hoop method,
and the rotational and elliptical splitting of normal modes.

Green's-tensor statements are posed in the Laplace domain (`s > 0`), where the
Green's tensor is a function rather than a distribution; by uniqueness of the
Laplace transform (Lerch) they are equivalent to the time-domain convolution
formulas of the sources for causal fields of exponential order.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.SeismicWavesSourcesFreeOscillationsWanted

noncomputable section

/-! ## Love waves -/

/-- `U = (U₁ on [0, H], U₂ on [H, ∞))` is the depth profile of a Love wave
`u_y = U(z) e^{i(kx - ωt)}`, `k, ω > 0`: `μ_j U'' = (μ_j k² - ρ_j ω²) U` in
each region, `U'(0) = 0`, `U` and `μ U'` continuous at `H`, `U → 0` at depth,
and `U ≢ 0`. -/
def IsLoveWave (ρ₁ μ₁ ρ₂ μ₂ H k ω : ℝ) (U₁ U₂ : ℝ → ℝ) : Prop :=
  0 < k ∧ 0 < ω ∧ ContDiff ℝ 2 U₁ ∧ ContDiff ℝ 2 U₂ ∧
  (∀ z ∈ Icc 0 H, μ₁ * deriv (deriv U₁) z = (μ₁ * k ^ 2 - ρ₁ * ω ^ 2) * U₁ z) ∧
  (∀ z ∈ Ici H, μ₂ * deriv (deriv U₂) z = (μ₂ * k ^ 2 - ρ₂ * ω ^ 2) * U₂ z) ∧
  deriv U₁ 0 = 0 ∧ U₁ H = U₂ H ∧ μ₁ * deriv U₁ H = μ₂ * deriv U₂ H ∧
  Tendsto U₂ atTop (nhds 0) ∧ ∃ z ∈ Icc 0 H, U₁ z ≠ 0

/-- Love dispersion relation `tan(ω H η₁) = μ₂ η₂ / (μ₁ η₁)` with
`η₁ = √(β₁⁻² - c⁻²)`, `η₂ = √(c⁻² - β₂⁻²)`. -/
def loveDispersion (μ₁ μ₂ β₁ β₂ H ω c : ℝ) : Prop :=
  Real.tan (ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2)) =
    μ₂ * Real.sqrt (1 / c ^ 2 - 1 / β₂ ^ 2) / (μ₁ * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2))

/-- **Love surface-wave existence and dispersion.**
With `β_j = √(μ_j/ρ_j)`: (1) Love waves exist iff `β₁ < β₂`, and always
`β₁ < c < β₂`; (2) for `c ∈ (β₁, β₂)` a Love wave with `(ω, c)` exists iff the
dispersion relation holds, and its profile is a multiple of
`cos(ω η₁ z)` / `cos(ω η₁ H) e^{-ω η₂ (z - H)}`; (3) for `β₁ < β₂` there are
exactly `⌈ω H η_max / π⌉` roots, one on each branch `nπ < ωHη₁ < nπ + π/2`
present exactly for `ω > ω_n = nπ/(H η_max)`, tending to `β₂` as `ω ↓ ω_n`
and to `β₁` as `ω → ∞`.

Sources: A. E. H. Love, *Some Problems of Geodynamics* (1911); K. Aki and
P. G. Richards, *Quantitative Seismology*, 2nd ed. (2002). -/
public theorem_wanted love_surface_wave_dispersion_theorem
    (ρ₁ μ₁ ρ₂ μ₂ H : ℝ) (hρ₁ : 0 < ρ₁) (hμ₁ : 0 < μ₁) (hρ₂ : 0 < ρ₂) (hμ₂ : 0 < μ₂)
    (hH : 0 < H) :
    let β₁ := Real.sqrt (μ₁ / ρ₁)
    let β₂ := Real.sqrt (μ₂ / ρ₂)
    let ηmax := Real.sqrt (1 / β₁ ^ 2 - 1 / β₂ ^ 2)
    ((∃ k ω U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂) ↔ β₁ < β₂) ∧
    (∀ k ω U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂ → β₁ < ω / k ∧ ω / k < β₂) ∧
    (∀ k ω : ℝ, 0 < k → 0 < ω → ω / k ∈ Ioo β₁ β₂ →
      let c := ω / k
      let η₁ := Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2)
      let η₂ := Real.sqrt (1 / c ^ 2 - 1 / β₂ ^ 2)
      ((∃ U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂) ↔ loveDispersion μ₁ μ₂ β₁ β₂ H ω c) ∧
      ∀ U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂ → ∃ A : ℝ, A ≠ 0 ∧
        (∀ z ∈ Icc 0 H, U₁ z = A * Real.cos (ω * η₁ * z)) ∧
        ∀ z ∈ Ici H, U₂ z = A * Real.cos (ω * η₁ * H) * Real.exp (-(ω * η₂ * (z - H)))) ∧
    (β₁ < β₂ →
      (∀ ω : ℝ, 0 < ω →
        Set.ncard {c : ℝ | c ∈ Ioo β₁ β₂ ∧ loveDispersion μ₁ μ₂ β₁ β₂ H ω c} =
          ⌈ω * H * ηmax / Real.pi⌉₊) ∧
      ∃ cn : ℕ → ℝ → ℝ, ∀ n : ℕ,
        (∀ ω : ℝ, 0 < ω → n * Real.pi / (H * ηmax) < ω →
          cn n ω ∈ Ioo β₁ β₂ ∧ loveDispersion μ₁ μ₂ β₁ β₂ H ω (cn n ω) ∧
          n * Real.pi < ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / cn n ω ^ 2) ∧
          ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / cn n ω ^ 2) < n * Real.pi + Real.pi / 2 ∧
          ∀ c ∈ Ioo β₁ β₂, loveDispersion μ₁ μ₂ β₁ β₂ H ω c →
            n * Real.pi < ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2) →
            ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2) < n * Real.pi + Real.pi / 2 →
            c = cn n ω) ∧
        (∀ ω : ℝ, 0 < ω → ω ≤ n * Real.pi / (H * ηmax) → ∀ c ∈ Ioo β₁ β₂,
          loveDispersion μ₁ μ₂ β₁ β₂ H ω c →
          ¬ (n * Real.pi < ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2))) ∧
        (∀ ω : ℝ, 0 < ω → (n + 1) * Real.pi / (H * ηmax) < ω → cn n ω < cn (n + 1) ω) ∧
        Tendsto (cn n) (nhdsWithin (n * Real.pi / (H * ηmax))
          (Ioi (n * Real.pi / (H * ηmax)))) (nhds β₂) ∧
        Tendsto (cn n) atTop (nhds β₁))

/-! ## Elastodynamics in the Laplace domain -/

/-- Partial derivative `∂_j f(x)` of a function on `ℝ³ = Fin 3 → ℝ`. -/
def pd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin 3 → ℝ) → F) (j : Fin 3) (x : Fin 3 → ℝ) : F :=
  deriv (fun s => f (Function.update x j s)) (x j)

/-- Euclidean norm `|x| = √(Σ x_i²)`. -/
def eucNorm (x : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- Cross product `a × b`. -/
def cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Elastic tensor: `c_ijkl = c_jikl = c_klij` and `c_ijkl e_ij e_kl > 0` for
every nonzero symmetric `e`, at every point. -/
def IsElasticTensor (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ i j k l x, c i j k l x = c j i k l x ∧ c i j k l x = c k l i j x) ∧
  ∀ x (e : Fin 3 → Fin 3 → ℝ), (∀ i j, e i j = e j i) → e ≠ 0 →
    0 < ∑ i, ∑ j, ∑ k, ∑ l, c i j k l x * e i j * e k l

/-- Laplace-domain elastodynamic operator
`(L_s w)_i = ρ s² w_i - ∂_j (c_ijkl ∂_l w_k)`. -/
def elasticOp (ρ : (Fin 3 → ℝ) → ℝ) (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (s : ℝ) (w : Fin 3 → (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  ρ x * s ^ 2 * w i x -
    ∑ j, ∑ k, ∑ l, pd (fun y => c i j k l y * pd (w k) l y) j x

/-- Traction `T_i(w, n) = c_ijkl n_j ∂_l w_k`. -/
def traction (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (w : Fin 3 → (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j, ∑ k, ∑ l, c i j k l x * n j * pd (w k) l x

/-- `(dS, n)` is the surface measure and outward unit normal of `∂V`:
`dS` is carried by `∂V`, `|n| = 1` `dS`-a.e., and the divergence theorem
`∫_V ∂_i F_i = ∫ F_i n_i dS` holds for every compactly supported `C¹` field. -/
def IsBoundaryData (V : Set (Fin 3 → ℝ)) (dS : Measure (Fin 3 → ℝ))
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  dS (frontier V)ᶜ = 0 ∧ (∀ᵐ x ∂dS, eucNorm (n x) = 1) ∧
  ∀ F : Fin 3 → (Fin 3 → ℝ) → ℝ, (∀ i, ContDiff ℝ 1 (F i)) → (∀ i, HasCompactSupport (F i)) →
    ∫ x in V, ∑ i, pd (F i) i x = ∫ x, ∑ i, F i x * n x i ∂dS

/-- Homogeneous boundary conditions: rigid (`w = 0`) or traction-free. -/
inductive BoundaryKind
  | rigid
  | tractionFree

/-- `w` satisfies the homogeneous boundary condition `bc` on `∂V`. -/
def SatisfiesBC (bc : BoundaryKind) (V : Set (Fin 3 → ℝ))
    (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ) (w : Fin 3 → (Fin 3 → ℝ) → ℝ) : Prop :=
  match bc with
  | .rigid => ∀ x ∈ frontier V, ∀ i, w i x = 0
  | .tractionFree => ∀ x ∈ frontier V, ∀ i, traction c w (n x) i x = 0

/-- `w` is `C²` on an open neighbourhood of `A`. -/
def C2Near (w : (Fin 3 → ℝ) → ℝ) (A : Set (Fin 3 → ℝ)) : Prop :=
  ∃ U, IsOpen U ∧ A ⊆ U ∧ ContDiffOn ℝ 2 w U

/-- Laplace-domain Green's tensor at `s > 0` with boundary condition `bc`:
`K i n y x` is the `i`-th displacement at `y` due to a unit force along `e_n`
at `x ∈ V`. For each source it is integrable on `V`, `C²` up to `∂V` away
from `x`, satisfies `bc`, and solves `L_s K = δ_x e_n` weakly:
`∫_V K_in(·, x) (L_s φ)_i = φ_n(x)` for compactly supported `C²` `φ` in `V`. -/
def IsLaplaceGreenTensor (V : Set (Fin 3 → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ)
    (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (bc : BoundaryKind) (s : ℝ)
    (K : Fin 3 → Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ x ∈ V, ∀ m : Fin 3,
    (∀ i, IntegrableOn (fun y => K i m y x) V) ∧
    (∀ i, C2Near (fun y => K i m y x) (closure V \ {x})) ∧
    SatisfiesBC bc V c n (fun i y => K i m y x) ∧
    ∀ φ : Fin 3 → (Fin 3 → ℝ) → ℝ, (∀ i, ContDiff ℝ 2 (φ i)) →
      (∀ i, HasCompactSupport (φ i)) → (∀ i, tsupport (φ i) ⊆ V) →
      ∫ y in V, ∑ i, K i m y x * elasticOp ρ c s φ i y = φ m x

/-- A `C¹` parametrized fault patch `ξ = φ(σ)`, `σ ∈ D ⊆ ℝ²`, with
non-vanishing area vector `∂₁φ × ∂₂φ` and closure inside `V`. -/
structure FaultPatch (V : Set (Fin 3 → ℝ)) where
  D : Set (Fin 2 → ℝ)
  φ : (Fin 2 → ℝ) → Fin 3 → ℝ
  open_D : IsOpen D
  bdd_D : Bornology.IsBounded D
  smooth : ContDiff ℝ 1 φ
  inj : InjOn φ (closure D)
  sub : φ '' closure D ⊆ V
  nondeg : ∀ σ ∈ closure D, cross (fun i => fderiv ℝ φ σ (Pi.single 0 1) i)
    (fun i => fderiv ℝ φ σ (Pi.single 1 1) i) ≠ 0

/-- Area vector `∂₁φ × ∂₂φ` of a fault patch. -/
def FaultPatch.areaVec {V : Set (Fin 3 → ℝ)} (P : FaultPatch V) (σ : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  cross (fun i => fderiv ℝ P.φ σ (Pi.single 0 1) i) (fun i => fderiv ℝ P.φ σ (Pi.single 1 1) i)

/-- Unit normal `ν = (∂₁φ × ∂₂φ) / |∂₁φ × ∂₂φ|`, from the `-` to the `+` side. -/
def FaultPatch.normal {V : Set (Fin 3 → ℝ)} (P : FaultPatch V) (σ : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  fun i => P.areaVec σ i / eucNorm (P.areaVec σ)

/-- Isotropic elastic tensor `λ δ_ij δ_kl + μ (δ_ik δ_jl + δ_il δ_jk)`. -/
def isotropicTensor (lam μ : ℝ) (i j k l : Fin 3) : ℝ :=
  lam * (if i = j then 1 else 0) * (if k = l then 1 else 0) +
    μ * ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0))

/-- **Burridge–Knopoff elastodynamic representation theorem** (Laplace domain).
For a bounded domain `V` with boundary data `(dS, n)`, elastic tensor `c` and
density `ρ > 0`, and a Green's tensor `K` at `s > 0`:
1. (Betti) any field `w`, `C²` up to `∂V`, with `L_s w = f` gives
   `w_n(x) = ∫_V f_i K_in(·,x) + ∫_∂V [K_in T_i(w) - w_i c_ijkl n_j ∂_l K_kn] dS`;
   also `K_in(y, x) = K_ni(x, y)` (reciprocity);
2. (dislocations) a field solving `L_s w = 0` off a fault patch `Σ`, with
   `bc`, one-sided limits `w^±` and continuous traction, satisfies
   `w_n(x) = ∫_Σ [w_i] c_ijpq ν_j ∂_{ξ_q} K_np(x, ξ) dΣ(ξ)`;
3. for isotropic `c` the moment density `m_pq = [u_i] ν_j c_ijpq` equals
   `λ [u]·ν δ_pq + μ([u_p] ν_q + [u_q] ν_p)`.

Sources: E. Betti, *Teoria della elasticità*, Il Nuovo Cimento (1872);
R. Burridge and L. Knopoff, *Body force equivalents for seismic dislocations*,
Bulletin of the Seismological Society of America (1964); K. Aki and
P. G. Richards, *Quantitative Seismology*, 2nd ed. (2002). -/
public theorem_wanted burridge_knopoff_elastodynamic_representation
    (V : Set (Fin 3 → ℝ)) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (dS : Measure (Fin 3 → ℝ)) (n : (Fin 3 → ℝ) → Fin 3 → ℝ) (hn : IsBoundaryData V dS n)
    (ρ : (Fin 3 → ℝ) → ℝ) (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hρ : C2Near ρ (closure V) ∧ ∀ x ∈ closure V, 0 < ρ x)
    (hc : IsElasticTensor c ∧ ∀ i j k l, C2Near (c i j k l) (closure V))
    (bc : BoundaryKind) (s : ℝ) (hs : 0 < s)
    (K : Fin 3 → Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hK : IsLaplaceGreenTensor V ρ c n bc s K) :
    (∀ (w f : Fin 3 → (Fin 3 → ℝ) → ℝ), (∀ i, C2Near (w i) (closure V)) →
      (∀ i, ContinuousOn (f i) (closure V)) →
      (∀ i, ∀ x ∈ V, elasticOp ρ c s w i x = f i x) →
      ∀ x ∈ V, ∀ m : Fin 3,
        w m x = (∫ y in V, ∑ i, f i y * K i m y x) +
          ∫ y, ∑ i, (K i m y x * traction c w (n y) i y -
            w i y * ∑ j, ∑ k, ∑ l, c i j k l y * n y j * pd (fun z => K k m z x) l y) ∂dS) ∧
    (∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ i m, K i m y x = K m i x y) ∧
    (∀ (P : FaultPatch V) (w : Fin 3 → (Fin 3 → ℝ) → ℝ),
      let Sig := P.φ '' closure P.D
      (∀ i, C2Near (w i) (closure V \ Sig)) →
      (∀ i, IntegrableOn (fun y => w i y ^ 2) V) →
      (∀ i j, IntegrableOn (fun y => pd (w i) j y ^ 2) (V \ Sig)) →
      (∀ i, ∀ x ∈ V \ Sig, elasticOp ρ c s w i x = 0) →
      SatisfiesBC bc V c n w →
      ∀ wp wm : Fin 3 → (Fin 2 → ℝ) → ℝ,
      (∀ i, ∀ σ ∈ P.D,
        Tendsto (fun h : ℝ => w i (P.φ σ + h • P.normal σ)) (nhdsWithin 0 (Ioi 0))
          (nhds (wp i σ)) ∧
        Tendsto (fun h : ℝ => w i (P.φ σ + h • P.normal σ)) (nhdsWithin 0 (Iio 0))
          (nhds (wm i σ))) →
      (∀ i, ∀ σ ∈ P.D, ∃ tr : ℝ,
        Tendsto (fun h : ℝ => traction c w (P.normal σ) i (P.φ σ + h • P.normal σ))
          (nhdsWithin 0 (Ioi 0)) (nhds tr) ∧
        Tendsto (fun h : ℝ => traction c w (P.normal σ) i (P.φ σ + h • P.normal σ))
          (nhdsWithin 0 (Iio 0)) (nhds tr)) →
      ∀ x ∈ V \ Sig, ∀ m : Fin 3,
        w m x = ∫ σ in P.D, (∑ i, ∑ j, ∑ p, ∑ q, (wp i σ - wm i σ) *
          c i j p q (P.φ σ) * P.normal σ j * pd (fun ξ => K m p x ξ) q (P.φ σ)) *
            eucNorm (P.areaVec σ)) ∧
    (∀ (lam μ : ℝ) (J ν : Fin 3 → ℝ) (p q : Fin 3),
      ∑ i, ∑ j, J i * ν j * isotropicTensor lam μ i j p q =
        lam * (∑ k, J k * ν k) * (if p = q then 1 else 0) + μ * (J p * ν q + J q * ν p))

/-- **Backus–Mulcahy indigenous source and double-couple moment tensor.**
1. A symmetric, compactly supported `C¹` stress glut `Γ` gives the equivalent
   force `f_i = -∂_j Γ_ij` with zero net force and zero net torque; if
   `ρ ü_i = ∂_j σ_ij` and `Γ = τ - σ` with `τ_ij = c_ijkl ∂_l u_k`, then `u`
   solves the linear elastic equation with body force `f`;
2. (Laplace domain) a field with `L_s w = -∂_j Γ_ij` and `bc` satisfies
   `w_n(x) = ∫ Γ_pq ∂_{ξ_q} K_np(x, ξ) dξ`; if `supp Γ ⊆ B(ξ₀, ℓ)` and `x ∉ B`,
   then `|w_n(x) - M_pq ∂_q K_np(x, ξ₀)| ≤ ℓ H ∫ Σ|Γ_pq|`, where `M = ∫ Γ`
   and `H` bounds the gradients of `∂_q K_np(x, ·)` on `B`;
3. for slip `[u] = D s` on a planar patch of area `A` with normal `ν ⊥ s`,
   `M = M₀ (s νᵀ + ν sᵀ)`, `M₀ = μ ∫ D = μ D̄ A`, trace-free with eigenvalues
   `M₀, 0, -M₀` on `(s + ν)/√2`, `s × ν`, `(ν - s)/√2`, symmetric in `s ↔ ν`.

Sources: G. Backus and M. Mulcahy, *Moment tensors and other phenomenological
descriptions of seismic sources I, II*, Geophysical Journal of the Royal
Astronomical Society (1976); K. Aki and P. G. Richards, *Quantitative
Seismology*, 2nd ed. (2002). -/
public theorem_wanted backus_mulcahy_double_couple_moment_tensor
    (V : Set (Fin 3 → ℝ)) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (dS : Measure (Fin 3 → ℝ)) (n : (Fin 3 → ℝ) → Fin 3 → ℝ) (hn : IsBoundaryData V dS n)
    (ρ : (Fin 3 → ℝ) → ℝ) (c : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hρ : C2Near ρ (closure V) ∧ ∀ x ∈ closure V, 0 < ρ x)
    (hc : IsElasticTensor c ∧ ∀ i j k l, C2Near (c i j k l) (closure V))
    (bc : BoundaryKind) (s : ℝ) (hs : 0 < s)
    (K : Fin 3 → Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hK : IsLaplaceGreenTensor V ρ c n bc s K) :
    (∀ Γ : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ, (∀ p q, Γ p q = Γ q p) →
      (∀ p q, ContDiff ℝ 1 (Γ p q)) → (∀ p q, HasCompactSupport (Γ p q)) →
      let f : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x => -∑ j, pd (Γ i j) j x
      (∀ i, ∫ x, f i x = 0) ∧ ∀ k, ∫ x, cross x (fun i => f i x) k = 0) ∧
    (∀ (u : Fin 3 → (Fin 3 → ℝ) → ℝ → ℝ) (σ : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ → ℝ)
      (ρ₀ : (Fin 3 → ℝ) → ℝ),
      (∀ i j t, ContDiff ℝ 1 (fun y => σ i j y t)) →
      (∀ k t, ContDiff ℝ 2 (fun y => u k y t)) →
      (∀ i, ∀ x ∈ V, ∀ t, ρ₀ x * deriv (deriv (fun t' => u i x t')) t =
        ∑ j, pd (fun y => σ i j y t) j x) →
      let Γ := fun (i j : Fin 3) (x : Fin 3 → ℝ) (t : ℝ) =>
        (∑ k, ∑ l, c i j k l x * pd (fun y => u k y t) l x) - σ i j x t
      ∀ i, ∀ x ∈ V, ∀ t, ρ₀ x * deriv (deriv (fun t' => u i x t')) t -
        ∑ j, pd (fun y => ∑ k, ∑ l, c i j k l y * pd (fun z => u k z t) l y) j x =
          -∑ j, pd (fun y => Γ i j y t) j x) ∧
    (∀ (Γ : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (w : Fin 3 → (Fin 3 → ℝ) → ℝ)
      (ξ₀ : Fin 3 → ℝ) (ℓ : ℝ),
      (∀ p q, Γ p q = Γ q p) → (∀ p q, ContDiff ℝ 1 (Γ p q)) → 0 < ℓ →
      {ξ | eucNorm (ξ - ξ₀) ≤ ℓ} ⊆ V →
      (∀ p q ξ, ℓ < eucNorm (ξ - ξ₀) → Γ p q ξ = 0) →
      (∀ i, C2Near (w i) (closure V)) → SatisfiesBC bc V c n w →
      (∀ i, ∀ x ∈ V, elasticOp ρ c s w i x = -∑ j, pd (Γ i j) j x) →
      ∀ x ∈ V, ℓ < eucNorm (x - ξ₀) → ∀ m : Fin 3,
        w m x = (∫ ξ, ∑ p, ∑ q, Γ p q ξ * pd (fun ζ => K m p x ζ) q ξ) ∧
        ∀ H : ℝ, (∀ ξ, eucNorm (ξ - ξ₀) ≤ ℓ → ∀ p q,
            Real.sqrt (∑ r, pd (pd (fun ζ => K m p x ζ) q) r ξ ^ 2) ≤ H) →
          |w m x - ∑ p, ∑ q, (∫ ξ, Γ p q ξ) * pd (fun ζ => K m p x ζ) q ξ₀| ≤
            ℓ * H * ∫ ξ, ∑ p, ∑ q, |Γ p q ξ|) ∧
    (∀ (μ : ℝ) (sv ν e₁ e₂ ξ₀ : Fin 3 → ℝ) (P : Set (Fin 2 → ℝ)) (D : (Fin 2 → ℝ) → ℝ),
      0 < μ → eucNorm sv = 1 → eucNorm ν = 1 → ∑ i, sv i * ν i = 0 →
      MeasurableSet P → 0 < volume P → volume P < ⊤ → (∀ a ∈ P, 0 ≤ D a) →
      IntegrableOn D P →
      let A := (volume P).toReal
      let M₀ := μ * ∫ a in P, D a
      let M : Fin 3 → Fin 3 → ℝ := fun p q => M₀ * (sv p * ν q + sv q * ν p)
      (∀ (lam D₀ : ℝ) (p q : Fin 3),
        ∑ i, ∑ j, D₀ * sv i * ν j * isotropicTensor lam μ i j p q =
          μ * D₀ * (sv p * ν q + sv q * ν p)) ∧
      (∀ p q, μ * (∫ a in P, D a * (sv p * ν q + sv q * ν p)) = M p q) ∧
      M₀ = μ * ((∫ a in P, D a) / A) * A ∧
      (∑ p, M p p = 0) ∧
      (∀ p, ∑ q, M p q * (sv q + ν q) / Real.sqrt 2 = M₀ * ((sv p + ν p) / Real.sqrt 2)) ∧
      (∀ p, ∑ q, M p q * cross sv ν q = 0) ∧
      (∀ p, ∑ q, M p q * (ν q - sv q) / Real.sqrt 2 =
        -M₀ * ((ν p - sv p) / Real.sqrt 2)) ∧
      (∀ p q, M₀ * (ν p * sv q + ν q * sv p) = M p q))

/-! ## Knott–Zoeppritz -/

/-- Two welded isotropic half-spaces: P speeds `α_j`, S speeds `β_j < α_j`,
densities `ρ_j > 0`. -/
structure Bimaterial where
  α₁ : ℝ
  β₁ : ℝ
  ρ₁ : ℝ
  α₂ : ℝ
  β₂ : ℝ
  ρ₂ : ℝ
  pos : 0 < β₁ ∧ β₁ < α₁ ∧ 0 < ρ₁ ∧ 0 < β₂ ∧ β₂ < α₂ ∧ 0 < ρ₂

/-- Vertical slowness `√(v⁻² - p²)` with `Im ≥ 0` for a negative radicand. -/
def vslow (v p : ℝ) : ℂ :=
  if p ^ 2 ≤ 1 / v ^ 2 then (Real.sqrt (1 / v ^ 2 - p ^ 2) : ℂ)
  else Complex.I * (Real.sqrt (p ^ 2 - 1 / v ^ 2) : ℂ)

/-- Plane-wave phase factor `exp(i ω (p x + q z - t))`. -/
def phase (ω p : ℝ) (q : ℂ) (x z t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ω * ((p * x : ℝ) + q * z - t))

/-- Displacement `(u_x, u_z)` in `z < 0`: incident P `α₁(p, ξ₁)`, reflected P
`α₁(p, -ξ₁) R_PP`, reflected SV `β₁(-η₁, -p) R_PS`; `r = (R_PP, R_PS, T_PP, T_PS)`. -/
def upperField (M : Bimaterial) (ω p : ℝ) (r : Fin 4 → ℂ) (x z t : ℝ) : Fin 2 → ℂ :=
  let ξ := vslow M.α₁ p
  let η := vslow M.β₁ p
  ![M.α₁ * p * phase ω p ξ x z t + M.α₁ * p * r 0 * phase ω p (-ξ) x z t +
      M.β₁ * (-η) * r 1 * phase ω p (-η) x z t,
    M.α₁ * ξ * phase ω p ξ x z t + M.α₁ * (-ξ) * r 0 * phase ω p (-ξ) x z t +
      M.β₁ * (-p) * r 1 * phase ω p (-η) x z t]

/-- Displacement `(u_x, u_z)` in `z > 0`: transmitted P `α₂(p, ξ₂) T_PP` and
transmitted SV `β₂(η₂, -p) T_PS`. -/
def lowerField (M : Bimaterial) (ω p : ℝ) (r : Fin 4 → ℂ) (x z t : ℝ) : Fin 2 → ℂ :=
  let ξ := vslow M.α₂ p
  let η := vslow M.β₂ p
  ![M.α₂ * p * r 2 * phase ω p ξ x z t + M.β₂ * η * r 3 * phase ω p η x z t,
    M.α₂ * ξ * r 2 * phase ω p ξ x z t + M.β₂ * (-p) * r 3 * phase ω p η x z t]

/-- Tractions `(σ_xz, σ_zz)` on `z = 0` of a field `u` in a medium with
`μ = ρβ²`, `λ = ρ(α² - 2β²)`: `σ_xz = μ(∂_z u_x + ∂_x u_z)`,
`σ_zz = λ(∂_x u_x + ∂_z u_z) + 2μ ∂_z u_z`. -/
def interfaceTraction (α β ρ : ℝ) (u : ℝ → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) : Fin 2 → ℂ :=
  let dx := fun i => deriv (fun x' => u x' 0 t i) x
  let dz := fun i => deriv (fun z => u x z t i) 0
  ![(ρ * β ^ 2 : ℝ) * (dz 0 + dx 1),
    (ρ * (α ^ 2 - 2 * β ^ 2) : ℝ) * (dx 0 + dz 1) + (2 * ρ * β ^ 2 : ℝ) * dz 1]

/-- Welded-contact conditions at `z = 0` for all `x, t`: continuity of
`u_x, u_z, σ_xz, σ_zz`. -/
def WeldedContact (M : Bimaterial) (ω p : ℝ) (r : Fin 4 → ℂ) : Prop :=
  ∀ x t : ℝ, upperField M ω p r x 0 t = lowerField M ω p r x 0 t ∧
    interfaceTraction M.α₁ M.β₁ M.ρ₁ (upperField M ω p r) x t =
      interfaceTraction M.α₂ M.β₂ M.ρ₂ (lowerField M ω p r) x t

/-- Propagation indicator: `1` if the vertical slowness `√(v⁻² - p²)` is real
and positive, else `0`. -/
def propagates (v p : ℝ) : ℝ := if p < 1 / v then 1 else 0

/-- **Knott–Zoeppritz reflection, transmission and energy-flux partition.**
1. plane waves `A_k e^{i(k_k x - ω_k t)}` with distinct `(k_k, ω_k)` summing
   to zero for all `x, t` all vanish (so interface conditions force one
   horizontal slowness and frequency: generalized Snell's law);
2. welded contact is a `4 × 4` linear system `Z(p) r = b(p)` independent of
   `ω`, uniquely solvable when `det Z(p) ≠ 0`;
3. for `0 ≤ p < 1/α₁` the weighted squared coefficients of the propagating
   waves sum to `1`;
4. at `p = 0`: `R_PS = T_PS = 0`, `R_PP = (Z₂ - Z₁)/(Z₂ + Z₁)`,
   `T_PP = 2Z₁/(Z₁ + Z₂)`, `R_PP² + (Z₂/Z₁) T_PP² = 1`.

Sources: C. G. Knott, *Reflexion and refraction of elastic waves, with
seismological applications*, Philosophical Magazine (1899); K. Zoeppritz,
*Erdbebenwellen VII. VIIb*, Nachrichten der Gesellschaft der Wissenschaften
zu Göttingen (1919); K. Aki and P. G. Richards, *Quantitative Seismology*,
2nd ed. (2002). -/
public theorem_wanted knott_zoeppritz_reflection_transmission (M : Bimaterial) :
    (∀ (N : ℕ) (A : Fin N → ℂ) (kω : Fin N → ℝ × ℝ), Function.Injective kω →
      (∀ x t : ℝ, ∑ j, A j * Complex.exp (Complex.I * ((kω j).1 * x - (kω j).2 * t)) = 0) →
      ∀ j, A j = 0) ∧
    (∃ (Z : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (b : ℝ → Fin 4 → ℂ),
      ∀ p : ℝ, 0 ≤ p → p < 1 / M.α₁ →
        (∀ ω : ℝ, 0 < ω → ∀ r, WeldedContact M ω p r ↔ Matrix.mulVec (Z p) r = b p) ∧
        ((Z p).det ≠ 0 → ∀ ω : ℝ, 0 < ω → ∃! r, WeldedContact M ω p r)) ∧
    (∀ (ω p : ℝ) (r : Fin 4 → ℂ), 0 < ω → 0 ≤ p → p < 1 / M.α₁ → WeldedContact M ω p r →
      let ξ₁ := Real.sqrt (1 / M.α₁ ^ 2 - p ^ 2)
      let η₁ := Real.sqrt (1 / M.β₁ ^ 2 - p ^ 2)
      let ξ₂ := Real.sqrt (1 / M.α₂ ^ 2 - p ^ 2)
      let η₂ := Real.sqrt (1 / M.β₂ ^ 2 - p ^ 2)
      let E := M.ρ₁ * M.α₁ ^ 2 * ξ₁
      ‖r 0‖ ^ 2 + M.ρ₁ * M.β₁ ^ 2 * η₁ / E * ‖r 1‖ ^ 2 * propagates M.β₁ p +
        M.ρ₂ * M.α₂ ^ 2 * ξ₂ / E * ‖r 2‖ ^ 2 * propagates M.α₂ p +
        M.ρ₂ * M.β₂ ^ 2 * η₂ / E * ‖r 3‖ ^ 2 * propagates M.β₂ p = 1) ∧
    (∀ (ω : ℝ) (r : Fin 4 → ℂ), 0 < ω → WeldedContact M ω 0 r →
      let Z₁ := M.ρ₁ * M.α₁
      let Z₂ := M.ρ₂ * M.α₂
      r 1 = 0 ∧ r 3 = 0 ∧ r 0 = ((Z₂ - Z₁) / (Z₂ + Z₁) : ℝ) ∧ r 2 = (2 * Z₁ / (Z₁ + Z₂) : ℝ) ∧
      ((Z₂ - Z₁) / (Z₂ + Z₁)) ^ 2 + Z₂ / Z₁ * (2 * Z₁ / (Z₁ + Z₂)) ^ 2 = 1)

/-! ## Lamb's problem -/

/-- Radical `γ_v(p) = (v⁻² - p²)^{1/2}` (principal branch: cut on real
`|p| ≥ 1/v`, positive real part on the imaginary axis). -/
def gammaV (v : ℝ) (p : ℂ) : ℂ := ((1 / v ^ 2 : ℝ) - p ^ 2) ^ (1 / 2 : ℂ)

/-- Cut plane `ℂ \ {p ∈ ℝ : |p| ≥ 1/v}`. -/
def cutPlane (v : ℝ) : Set ℂ := {p | ¬ (p.im = 0 ∧ 1 / v ≤ |p.re|)}

/-- Cagniard path `p(t) = (x t + i z √(t² - r²/v²)) / r²`, `r² = x² + z²`. -/
def cagniardPath (v x z t : ℝ) : ℂ :=
  ((x * t / (x ^ 2 + z ^ 2) : ℝ) : ℂ) +
    Complex.I * (z * Real.sqrt (t ^ 2 - (x ^ 2 + z ^ 2) / v ^ 2) / (x ^ 2 + z ^ 2) : ℝ)

/-- Rayleigh function `(β⁻² - 2p²)² + 4p² γ_α(p) γ_β(p)`. -/
def rayleighFn (α β : ℝ) (p : ℂ) : ℂ :=
  ((1 / β ^ 2 : ℝ) - 2 * p ^ 2) ^ 2 + 4 * p ^ 2 * gammaV α p * gammaV β p

/-- Rayleigh function on the real axis beyond `1/β`:
`(β⁻² - 2p²)² - 4p² √(p² - α⁻²) √(p² - β⁻²)`. -/
def rayleighReal (α β p : ℝ) : ℝ :=
  (1 / β ^ 2 - 2 * p ^ 2) ^ 2 -
    4 * p ^ 2 * Real.sqrt (p ^ 2 - 1 / α ^ 2) * Real.sqrt (p ^ 2 - 1 / β ^ 2)

/-- **Lamb's problem and the Cagniard–de Hoop method.**
1. For `F` holomorphic on the cut plane with `F(p̄) = conj F(p)` and polynomial
   growth, `x ≥ 0`, `z > 0`, the Cagniard path solves `p x + γ_v(p) z = t`
   in the closed first quadrant for `t ≥ r/v`, and
   `U(t) = (1/π) H(t - r/v) Im[F(p(t)) p'(t)]` has Laplace transform
   `(1/2πi) ∫_{-i∞}^{i∞} F(p) e^{-s(px + γ_v z)} dp` for every `s > 0`;
2. a free-surface P–SV evanescent wave `u(x, z) = A(p, γ_α)e^{-s(px+γ_α z)} +
   B(γ_β, -p)e^{-s(px+γ_β z)}` has zero normal and shear traction at `z = 0`
   for some `(A, B) ≠ (0, 0)` iff `R(p) = 0` (the full line-load sum and
   surface pulse asymptotics are not formalized here);
3. `R` has no zeros in the cut plane off the real axis, and there is a unique
   `c_R ∈ (0, β)` such that the real zeros beyond `1/β` are `p = ±1/c_R`.

Sources: H. Lamb, *On the propagation of tremors over the surface of an
elastic solid*, Philosophical Transactions of the Royal Society A (1904);
L. Cagniard, *Réflexion et réfraction des ondes séismiques progressives*
(1939); A. T. de Hoop, *A modification of Cagniard's method for solving
seismic pulse problems*, Applied Scientific Research B (1960); K. Aki and
P. G. Richards, *Quantitative Seismology*, 2nd ed. (2002). -/
public theorem_wanted lamb_problem_cagniard_de_hoop_greens_function
    (α β : ℝ) (hβ : 0 < β) (hαβ : β < α) :
    (∀ (v : ℝ) (F : ℂ → ℂ) (x z : ℝ), (v = α ∨ v = β) →
      DifferentiableOn ℂ F (cutPlane v) →
      (∀ p, F (starRingEnd ℂ p) = starRingEnd ℂ (F p)) →
      (∃ (N : ℕ) (C R₀ : ℝ), ∀ p : ℂ, R₀ ≤ ‖p‖ → ‖F p‖ ≤ C * ‖p‖ ^ N) →
      0 ≤ x → 0 < z →
      let r := Real.sqrt (x ^ 2 + z ^ 2)
      (∀ t : ℝ, r / v ≤ t →
        0 ≤ (cagniardPath v x z t).re ∧ 0 ≤ (cagniardPath v x z t).im ∧
        cagniardPath v x z t * x + gammaV v (cagniardPath v x z t) * z = t) ∧
      ∀ s : ℝ, 0 < s →
        (∫ t in Ioi (r / v), Real.exp (-s * t) * ((1 / Real.pi) *
          (F (cagniardPath v x z t) * deriv (cagniardPath v x z) t).im)) =
          ((1 / (2 * Real.pi)) * ∫ y : ℝ, F (Complex.I * y) *
            Complex.exp (-(s : ℂ) * (Complex.I * y * x + gammaV v (Complex.I * y) * z))).re) ∧
    (∀ p ∈ cutPlane α, ∀ s : ℝ, 0 < s →
      (∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧
        let ux : ℝ → ℝ → ℂ := fun x z =>
          A * p * Complex.exp (-(s : ℂ) * (p * x + gammaV α p * z)) +
          B * gammaV β p * Complex.exp (-(s : ℂ) * (p * x + gammaV β p * z))
        let uz : ℝ → ℝ → ℂ := fun x z =>
          A * gammaV α p * Complex.exp (-(s : ℂ) * (p * x + gammaV α p * z)) -
          B * p * Complex.exp (-(s : ℂ) * (p * x + gammaV β p * z))
        (((α ^ 2 - 2 * β ^ 2 : ℝ) : ℂ) * deriv (fun x => ux x 0) 0 +
          ((α ^ 2 : ℝ) : ℂ) * deriv (fun z => uz 0 z) 0 = 0) ∧
        deriv (fun z => ux 0 z) 0 + deriv (fun x => uz x 0) 0 = 0) ↔
      rayleighFn α β p = 0) ∧
    (∀ p ∈ cutPlane α, p.im ≠ 0 → rayleighFn α β p ≠ 0) ∧
    (∃! cR : ℝ, cR ∈ Ioo 0 β ∧ rayleighReal α β (1 / cR) = 0 ∧
      ∀ q : ℝ, 1 / β < |q| → (rayleighReal α β |q| = 0 ↔ |q| = 1 / cR))

/-! ## Normal-mode splitting -/

/-- Rotation by angle `φ` about the polar (`x₃`) axis. -/
def rotZ (φ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos φ * x 0 - Real.sin φ * x 1, Real.sin φ * x 0 + Real.cos φ * x 1, x 2]

/-- `Y` is a solid spherical harmonic of degree `l` and order `m`: a nonzero
harmonic `C²` function, homogeneous of degree `l`, with
`Y(R_φ x) = e^{imφ} Y(x)` for rotations about the polar axis. -/
def IsSolidHarmonic (l : ℕ) (m : ℤ) (Y : (Fin 3 → ℝ) → ℂ) : Prop :=
  ContDiff ℝ 2 Y ∧ (∀ x (r : ℝ), 0 < r → Y (r • x) = ((r ^ l : ℝ) : ℂ) * Y x) ∧
  (∀ x, ∑ i, pd (pd Y i) i x = 0) ∧
  (∀ φ x, Y (rotZ φ x) = Complex.exp (Complex.I * m * φ) * Y x) ∧ Y ≠ 0

/-- Surface harmonic `Ŷ(x) = Y(x) / |x|^l` (degree-zero extension). -/
def surfHarm (l : ℕ) (Y : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  Y x / ((eucNorm x ^ l : ℝ) : ℂ)

/-- Spheroidal field `U(r) Ŷ r̂ + V(r) ∇₁Ŷ`, with `∇₁Ŷ = r ∇Ŷ`. -/
def spheroidal (l : ℕ) (U V : ℝ → ℝ) (Y : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun i => (U (eucNorm x) : ℂ) * surfHarm l Y x * ((x i / eucNorm x : ℝ) : ℂ) +
    (V (eucNorm x) * eucNorm x : ℝ) * pd (surfHarm l Y) i x

/-- Toroidal field `W(r) (-r̂ × ∇₁Ŷ)`. -/
def toroidal (l : ℕ) (W : ℝ → ℝ) (Y : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : Fin 3 → ℂ :=
  let g : Fin 3 → ℂ := fun i => (eucNorm x : ℂ) * pd (surfHarm l Y) i x
  let e : Fin 3 → ℂ := fun i => ((x i / eucNorm x : ℝ) : ℂ)
  fun i => -(W (eucNorm x) : ℂ) *
    ![e 1 * g 2 - e 2 * g 1, e 2 * g 0 - e 0 * g 2, e 0 * g 1 - e 1 * g 0] i

/-- Coriolis matrix element `∫_{|x|<a} ρ s̄ · (i ẑ × s') dV`. -/
def coriolisElem (a : ℝ) (ρ : ℝ → ℝ) (u v : (Fin 3 → ℝ) → Fin 3 → ℂ) : ℂ :=
  ∫ x in {x : Fin 3 → ℝ | eucNorm x < a}, (ρ (eucNorm x) : ℂ) *
    (starRingEnd ℂ (u x 0) * (Complex.I * -v x 1) +
      starRingEnd ℂ (u x 1) * (Complex.I * v x 0))

/-- Weighted overlap `∫_{|x|<a} w(|x|) P(x) s̄ · s' dV`. -/
def overlap (a : ℝ) (w : ℝ → ℝ) (P : (Fin 3 → ℝ) → ℝ) (u v : (Fin 3 → ℝ) → Fin 3 → ℂ) : ℂ :=
  ∫ x in {x : Fin 3 → ℝ | eucNorm x < a},
    (w (eucNorm x) * P x : ℝ) * ∑ i, starRingEnd ℂ (u x i) * v x i

/-- **Rotational and elliptical splitting of normal modes.**
For a degree-`l` multiplet with solid harmonics `Y_m`, `m = -l … l`:
1. the first-order Coriolis splitting matrix is diagonal with entries
   `m β` times the kinetic norm, `β_sph = ∫ρ(2UV + V²)r² / ∫ρ(U² + l(l+1)V²)r²`
   and `β_tor = 1/(l(l+1))`, so `ω_m = ω₀ + m β Ω` (equally spaced);
2. an axisymmetric degree-2 (ellipticity) perturbation `q(r) P₂(cos θ)`
   has a diagonal splitting matrix with entries `(A + C m²)` times the norm,
   even in `m`, so without rotation `±m` stay degenerate.

Sources: G. Backus and F. Gilbert, *The rotational splitting of the free
oscillations of the Earth*, PNAS (1961); F. A. Dahlen, *The normal modes of a
rotating, elliptical Earth*, Geophysical Journal of the Royal Astronomical
Society (1968); F. A. Dahlen and J. Tromp, *Theoretical Global Seismology*
(1998). -/
public theorem_wanted dahlen_normal_mode_rotational_splitting
    (a : ℝ) (ha : 0 < a) (ρ : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc 0 a) ∧ ∀ r ∈ Icc 0 a, 0 < ρ r)
    (l : ℕ) (hl : 1 ≤ l) (Y : ℤ → (Fin 3 → ℝ) → ℂ)
    (hY : ∀ m : ℤ, |m| ≤ l → IsSolidHarmonic l m (Y m)) :
    (∀ U V : ℝ → ℝ, ContDiffOn ℝ 1 U (Icc 0 a) → ContDiffOn ℝ 1 V (Icc 0 a) →
      (U ≠ 0 ∨ V ≠ 0) →
      let β := (∫ r in (0 : ℝ)..a, ρ r * (2 * U r * V r + V r ^ 2) * r ^ 2) /
        ∫ r in (0 : ℝ)..a, ρ r * (U r ^ 2 + l * (l + 1) * V r ^ 2) * r ^ 2
      ∀ m m' : ℤ, |m| ≤ l → |m'| ≤ l →
        coriolisElem a ρ (spheroidal l U V (Y m)) (spheroidal l U V (Y m')) =
          if m = m' then ((m * β : ℝ) : ℂ) *
            overlap a ρ (fun _ => 1) (spheroidal l U V (Y m)) (spheroidal l U V (Y m))
          else 0) ∧
    (∀ W : ℝ → ℝ, ContDiffOn ℝ 1 W (Icc 0 a) → W ≠ 0 →
      ∀ m m' : ℤ, |m| ≤ l → |m'| ≤ l →
        coriolisElem a ρ (toroidal l W (Y m)) (toroidal l W (Y m')) =
          if m = m' then ((m / (l * (l + 1)) : ℝ) : ℂ) *
            overlap a ρ (fun _ => 1) (toroidal l W (Y m)) (toroidal l W (Y m))
          else 0) ∧
    (∀ q : ℝ → ℝ, ContinuousOn q (Icc 0 a) →
      let P₂ : (Fin 3 → ℝ) → ℝ := fun x => (3 * x 2 ^ 2 / eucNorm x ^ 2 - 1) / 2
      ∀ U V : ℝ → ℝ, ContDiffOn ℝ 1 U (Icc 0 a) → ContDiffOn ℝ 1 V (Icc 0 a) →
        ∃ A C : ℂ, ∀ m m' : ℤ, |m| ≤ l → |m'| ≤ l →
          overlap a q P₂ (spheroidal l U V (Y m)) (spheroidal l U V (Y m')) =
            if m = m' then (A + C * (m : ℂ) ^ 2) *
              overlap a (fun _ => 1) (fun _ => 1) (spheroidal l U V (Y m))
                (spheroidal l U V (Y m))
            else 0)

end

end WantedExt.EarthScience.SeismicWavesSourcesFreeOscillationsWanted
