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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Seismic and electromagnetic inverse theory

Formal target statements for four inverse theorems of solid-Earth geophysics:

1. **Herglotz–Wiechert Abel inversion** of travel times in a spherically
   symmetric Earth without low-velocity zones.
2. **Gerver–Markushevich non-uniqueness** of the velocity inside
   low-velocity zones, with the corrected depth formula beneath them.
3. **Backus–Gilbert linear inverse theory**: non-uniqueness, averaging
   kernels and the resolution–variance trade-off.
4. **Weidelt–Parker `D⁺` theorem** for the one-dimensional magnetotelluric
   inverse problem.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.SeismicElectromagneticInverseTheoryWanted

noncomputable section

/-! ## Travel-time inversion -/

/-- Turning radius of the ray with ray parameter `p` in the modified-slowness
profile `η(r) = r / v(r)` on `[r₀, R]`:
`r_p = inf {r ∈ [r₀, R] : η(s) > p for all s ∈ (r, R]}`. -/
def turningRadius (η : ℝ → ℝ) (r₀ R p : ℝ) : ℝ :=
  sInf {r : ℝ | r ∈ Icc r₀ R ∧ ∀ s ∈ Ioc r R, p < η s}

/-- Epicentral distance (radians) of the ray with ray parameter `p` turning
at `r_p`: `Δ(p) = 2 ∫_{r_p}^{R} p / (r √(η(r)² - p²)) dr`. -/
def epicentralDistance (η : ℝ → ℝ) (r₀ R p : ℝ) : ℝ :=
  2 * ∫ r in turningRadius η r₀ R p..R, p / (r * Real.sqrt (η r ^ 2 - p ^ 2))

/-- Travel time of the ray with ray parameter `p` turning at `r_p`:
`T(p) = 2 ∫_{r_p}^{R} η(r)² / (r √(η(r)² - p²)) dr`. -/
def travelTime (η : ℝ → ℝ) (r₀ R p : ℝ) : ℝ :=
  2 * ∫ r in turningRadius η r₀ R p..R, η r ^ 2 / (r * Real.sqrt (η r ^ 2 - p ^ 2))

/-- Inverse hyperbolic cosine `cosh⁻¹ x = ln (x + √(x² - 1))` for `x ≥ 1`. -/
def arcosh (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 - 1))

/-- **Herglotz–Wiechert seismic velocity Abel inversion.**
Let `0 < r₀ < R`, let `v > 0` on `[r₀, R]` and `η(r) = r / v(r)` with `η ∈ C¹`
and `η' > 0` on `[r₀, R]` (no low-velocity zone). For every ray parameter
`p ∈ (η(r₀), η(R))`:
0. the turning radius `r_p ∈ (r₀, R)` satisfies `η(r_p) = p`;
1. (Benndorf) `τ(p) = T(p) - p Δ(p)` has derivative `-Δ(p)`, hence
   `dT/dp = p dΔ/dp` wherever `Δ` is differentiable;
2. `ln (R / r_{p₁}) = (1/π) ∫_{p₁}^{η(R)} Δ(p) / √(p² - p₁²) dp` and
   `v(r_{p₁}) = r_{p₁} / p₁`;
3. if moreover `Δ` is strictly decreasing and `C¹` on `(η(r₀), η(R))` with
   `Δ(p) → 0` as `p → η(R)⁻`, and `P` inverts `Δ`, then
   `ln (R / r_{p₁}) = (1/π) ∫_0^{Δ(p₁)} cosh⁻¹ (P(Δ) / p₁) dΔ`;
4. consequently two such profiles with the same travel-time curve
   `{(Δ(p), T(p))}` coincide on `[r₀, R]`.

Sources: G. Herglotz, *Über das Benndorfsche Problem der
Fortpflanzungsgeschwindigkeit der Erdbebenstrahlen*, Physikalische Zeitschrift
(1907); E. Wiechert and K. Zoeppritz, *Über Erdbebenwellen*, Nachrichten der
Gesellschaft der Wissenschaften zu Göttingen (1907); K. Aki and P. G. Richards,
*Quantitative Seismology*, 2nd ed. (2002). -/
public theorem_wanted herglotz_wiechert_seismic_abel_inversion
    (R r₀ : ℝ) (v : ℝ → ℝ) (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hv : ∀ r ∈ Icc r₀ R, 0 < v r)
    (hη : ContDiffOn ℝ 1 (fun r => r / v r) (Icc r₀ R))
    (hη' : ∀ r ∈ Icc r₀ R, 0 < derivWithin (fun r => r / v r) (Icc r₀ R) r) :
    let η : ℝ → ℝ := fun r => r / v r
    let Δ : ℝ → ℝ := epicentralDistance η r₀ R
    let T : ℝ → ℝ := travelTime η r₀ R
    (∀ p ∈ Ioo (η r₀) (η R),
      turningRadius η r₀ R p ∈ Ioo r₀ R ∧ η (turningRadius η r₀ R p) = p) ∧
    (∀ p ∈ Ioo (η r₀) (η R),
      HasDerivAt (fun q => T q - q * Δ q) (-Δ p) p ∧
      (DifferentiableAt ℝ Δ p → HasDerivAt T (p * deriv Δ p) p)) ∧
    (∀ p₁ ∈ Ioo (η r₀) (η R),
      Real.log (R / turningRadius η r₀ R p₁) =
        (1 / Real.pi) * ∫ p in p₁..η R, Δ p / Real.sqrt (p ^ 2 - p₁ ^ 2) ∧
      v (turningRadius η r₀ R p₁) = turningRadius η r₀ R p₁ / p₁) ∧
    (StrictAntiOn Δ (Ioo (η r₀) (η R)) → ContDiffOn ℝ 1 Δ (Ioo (η r₀) (η R)) →
      Tendsto Δ (nhdsWithin (η R) (Iio (η R))) (nhds 0) →
      ∀ P : ℝ → ℝ, (∀ p ∈ Ioo (η r₀) (η R), P (Δ p) = p) →
      ∀ p₁ ∈ Ioo (η r₀) (η R),
        Real.log (R / turningRadius η r₀ R p₁) =
          (1 / Real.pi) * ∫ d in (0 : ℝ)..Δ p₁, arcosh (P d / p₁)) ∧
    (∀ w : ℝ → ℝ, (∀ r ∈ Icc r₀ R, 0 < w r) →
      ContDiffOn ℝ 1 (fun r => r / w r) (Icc r₀ R) →
      (∀ r ∈ Icc r₀ R, 0 < derivWithin (fun r => r / w r) (Icc r₀ R) r) →
      StrictAntiOn Δ (Ioo (η r₀) (η R)) →
      StrictAntiOn (epicentralDistance (fun r => r / w r) r₀ R)
        (Ioo (r₀ / w r₀) (R / w R)) →
      ((fun p => (Δ p, T p)) '' Ioo (η r₀) (η R) =
        (fun p => (epicentralDistance (fun r => r / w r) r₀ R p,
          travelTime (fun r => r / w r) r₀ R p)) '' Ioo (r₀ / w r₀) (R / w R)) →
      ∀ r ∈ Icc r₀ R, w r = v r)

/-- Correction term of the Gerver–Markushevich formula for the waveguide
`(a, b)` with edge slowness `q`:
`C(p₁) = ∫_a^b [1 - (2/π) arcsin √((q² - p₁²) / (η(r)² - p₁²))] dr / r`. -/
def lvzCorrection (η : ℝ → ℝ) (a b q p₁ : ℝ) : ℝ :=
  ∫ r in a..b,
    (1 - (2 / Real.pi) *
      Real.arcsin (Real.sqrt ((q ^ 2 - p₁ ^ 2) / (η r ^ 2 - p₁ ^ 2)))) / r

/-- Slowness distribution of the waveguide `(a, b)` with respect to `dr / r`:
`N(s) = ∫_{{r ∈ (a, b) : η(r) > s}} dr / r`. -/
def slownessDistribution (η : ℝ → ℝ) (a b s : ℝ) : ℝ :=
  ∫ r in a..b, if s < η r then 1 / r else 0

/-- Visible radii of `η` on `[r₀, R]`: those `r` with
`η(r) = min_{s ∈ [r, R]} η(s)`. -/
def visibleSet (η : ℝ → ℝ) (r₀ R : ℝ) : Set ℝ :=
  {r | r ∈ Icc r₀ R ∧ ∀ s ∈ Icc r R, η r ≤ η s}

/-- Admissible low-velocity-zone profile: `η` continuous and piecewise `C¹` on
`[r₀, R]`, `r₀` visible, the invisible set is the disjoint union of the
waveguides `(a k, b k)`, and at each visible `r` other than the `b k` the
one-sided derivatives of `η` taken within the visible set are positive. -/
structure LVZProfile (r₀ R : ℝ) (K : ℕ) where
  η : ℝ → ℝ
  a : Fin K → ℝ
  b : Fin K → ℝ
  hr₀ : 0 < r₀
  hR : r₀ < R
  η_pos : ∀ r ∈ Icc r₀ R, 0 < η r
  cont : ContinuousOn η (Icc r₀ R)
  pw : ∃ P : Finset ℝ, ContDiffOn ℝ 1 η (Icc r₀ R \ ↑P)
  hab : ∀ k, r₀ ≤ a k ∧ a k < b k ∧ b k ≤ R
  disj : ∀ k l, k ≠ l → Disjoint (Ioo (a k) (b k)) (Ioo (a l) (b l))
  r₀_vis : r₀ ∈ visibleSet η r₀ R
  invisible : Icc r₀ R \ visibleSet η r₀ R = ⋃ k, Ioo (a k) (b k)
  deriv_pos : ∀ r ∈ visibleSet η r₀ R, r ∉ range b →
    ∃ dL dR : ℝ, 0 < dL ∧ 0 < dR ∧
      HasDerivWithinAt η dL (visibleSet η r₀ R ∩ Iic r) r ∧
      HasDerivWithinAt η dR (visibleSet η r₀ R ∩ Ici r) r

/-- **Gerver–Markushevich low-velocity-zone non-uniqueness.**
For an admissible profile with waveguides `(a_k, b_k)` and `q_k = η(a_k)`:
0. `η(b_k) = q_k` and `η > q_k` on `(a_k, b_k)`;
1. for `p₁ > max q_k` the uncorrected Herglotz–Wiechert formula holds;
2. any admissible profile that agrees with `η` outside `(a_k, b_k)` and has
   the same distribution `N_k` gives the same `Δ(p)` and `T(p)`; in particular
   the reflected profile `η̃(r) = η(a_k b_k / r)` inside does;
3. for admissible `p₁ ∉ {q_k}`,
   `ln (R / r_{p₁}) = (1/π) ∫_{p₁}^{η(R)} Δ/√(p² - p₁²) + Σ_{q_k > p₁} C_k(p₁)`
   with `0 < C_k(p₁) < ln (b_k / a_k)`.

Sources: M. L. Gerver and V. M. Markushevich, *Determination of a seismic wave
velocity from the travel-time curve*, Geophysical Journal of the Royal
Astronomical Society (1966); K. Aki and P. G. Richards, *Quantitative
Seismology*, 2nd ed. (2002). -/
public theorem_wanted gerver_markushevich_lvz_nonuniqueness
    (r₀ R : ℝ) (K : ℕ) (P : LVZProfile r₀ R K) :
    let q : Fin K → ℝ := fun k => P.η (P.a k)
    (∀ k, P.η (P.b k) = q k ∧ ∀ r ∈ Ioo (P.a k) (P.b k), q k < P.η r) ∧
    (∀ p₁ ∈ Ioo (P.η r₀) (P.η R), (∀ k, q k < p₁) →
      Real.log (R / turningRadius P.η r₀ R p₁) = (1 / Real.pi) *
        ∫ p in p₁..P.η R, epicentralDistance P.η r₀ R p / Real.sqrt (p ^ 2 - p₁ ^ 2)) ∧
    (∀ k (Q : LVZProfile r₀ R K), Q.a = P.a → Q.b = P.b →
      (∀ r ∈ Icc r₀ R, r ∉ Ioo (P.a k) (P.b k) → Q.η r = P.η r) →
      (∀ s, q k ≤ s → slownessDistribution Q.η (P.a k) (P.b k) s =
        slownessDistribution P.η (P.a k) (P.b k) s) →
      ∀ p ∈ Ioo (P.η r₀) (P.η R), p ∉ range q →
        epicentralDistance Q.η r₀ R p = epicentralDistance P.η r₀ R p ∧
        travelTime Q.η r₀ R p = travelTime P.η r₀ R p) ∧
    (∀ k, let ηr : ℝ → ℝ := fun r =>
        if r ∈ Ioo (P.a k) (P.b k) then P.η (P.a k * P.b k / r) else P.η r
      ∀ p ∈ Ioo (P.η r₀) (P.η R), p ∉ range q →
        epicentralDistance ηr r₀ R p = epicentralDistance P.η r₀ R p ∧
        travelTime ηr r₀ R p = travelTime P.η r₀ R p) ∧
    (∀ p₁ ∈ Ioo (P.η r₀) (P.η R), p₁ ∉ range q →
      Real.log (R / turningRadius P.η r₀ R p₁) =
        (1 / Real.pi) * (∫ p in p₁..P.η R,
          epicentralDistance P.η r₀ R p / Real.sqrt (p ^ 2 - p₁ ^ 2)) +
        ∑ k ∈ Finset.univ.filter (fun k => p₁ < q k),
          lvzCorrection P.η (P.a k) (P.b k) (q k) p₁ ∧
      ∀ k, p₁ < q k →
        0 < lvzCorrection P.η (P.a k) (P.b k) (q k) p₁ ∧
        lvzCorrection P.η (P.a k) (P.b k) (q k) p₁ < Real.log (P.b k / P.a k))

/-! ## Backus–Gilbert theory -/

/-- `f` is square integrable on `(a, b)`: a.e.-strongly measurable there and
`f²` interval integrable. -/
def IsL2On (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioc a b)) ∧
    IntervalIntegrable (fun r => f r ^ 2) volume a b

/-- The `L²(a, b)` inner product `⟨f, g⟩ = ∫_a^b f g dr`. -/
def l2inner (a b : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ r in a..b, f r * g r

/-- Quadratic form `cᵀ Q c = Σ_i Σ_j c_i Q_ij c_j`. -/
def quadForm {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * Q i j * c j

/-- Backus–Gilbert spread matrix `S_ij = 12 ∫_a^b (r - r₀)² G_i G_j dr`. -/
def spreadMatrix {N : ℕ} (a b r₀ : ℝ) (G : Fin N → ℝ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => 12 * ∫ r in a..b, (r - r₀) ^ 2 * G i r * G j r

/-- Backus–Gilbert trade-off matrix `Q_θ = cos θ S + w sin θ E`. -/
def tradeoffMatrix {N : ℕ} (S E : Matrix (Fin N) (Fin N) ℝ) (w θ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Real.cos θ • S + (w * Real.sin θ) • E

/-- Optimal coefficients `c(θ) = Q_θ⁻¹ u / (uᵀ Q_θ⁻¹ u)`. -/
def tradeoffCoeffs {N : ℕ} (S E : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ)
    (w θ : ℝ) : Fin N → ℝ :=
  let y := Matrix.mulVec (tradeoffMatrix S E w θ)⁻¹ u
  fun i => y i / ∑ j, u j * y j

/-- **Backus–Gilbert linear inverse theory.**
For linearly independent kernels `G_1, …, G_N ∈ L²(a, b)` (nonsingular Gram
matrix `Γ`) and error covariance `E ≻ 0`:
1. the minimum-norm fitting model is `m₀ = Σ α_j G_j` with `Γ α = d`; the
   annihilator of the kernels contains `n` independent functions for every `n`;
   `∫ f m` is constant on fitting models iff `f ∈ span {G_i}` a.e.;
2. for `uᵀ c = 1` the kernel `A = Σ c_i G_i` is unimodular with spread
   `12 ∫ (r - r₀)² A² = cᵀ S c`, `S ≻ 0`, and a boxcar of width `L` has spread
   `L`;
3. `Q_θ ≻ 0` and `c(θ)` is the unique minimizer of `cᵀ Q_θ c` on `uᵀ c = 1`
   with minimum `1 / (uᵀ Q_θ⁻¹ u)`; spread is nondecreasing and variance
   nonincreasing in `θ`; the curve is the whole Pareto frontier and the region
   above it is convex.

Sources: G. Backus and F. Gilbert, *The resolving power of gross Earth data*,
Geophysical Journal of the Royal Astronomical Society (1968); G. Backus and
F. Gilbert, *Uniqueness in the inversion of inaccurate gross Earth data*,
Philosophical Transactions of the Royal Society A (1970); R. L. Parker,
*Geophysical Inverse Theory* (1994). -/
public theorem_wanted backus_gilbert_linear_inverse_theory
    {N : ℕ} (a b : ℝ) (hab : a < b) (G : Fin N → ℝ → ℝ)
    (hG : ∀ i, IsL2On a b (G i))
    (hΓ : (Matrix.of fun i j => l2inner a b (G i) (G j)).det ≠ 0)
    (E : Matrix (Fin N) (Fin N) ℝ) (hE : E.PosDef) :
    let Γ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => l2inner a b (G i) (G j)
    (∀ d : Fin N → ℝ,
      let m₀ : ℝ → ℝ := fun r => ∑ j, Matrix.mulVec Γ⁻¹ d j * G j r
      (∀ i, l2inner a b (G i) m₀ = d i) ∧
      ∀ m, IsL2On a b m → (∀ i, l2inner a b (G i) m = d i) →
        l2inner a b m₀ m₀ ≤ l2inner a b m m ∧
        (l2inner a b m m = l2inner a b m₀ m₀ → m =ᵐ[volume.restrict (Ioc a b)] m₀)) ∧
    (∀ n : ℕ, ∃ h : Fin n → ℝ → ℝ, (∀ k, IsL2On a b (h k)) ∧
      (∀ k i, l2inner a b (G i) (h k) = 0) ∧
      (Matrix.of fun k l => l2inner a b (h k) (h l)).det ≠ 0) ∧
    (∀ f, IsL2On a b f →
      ((∀ m m', IsL2On a b m → IsL2On a b m' →
          (∀ i, l2inner a b (G i) m = l2inner a b (G i) m') →
          l2inner a b f m = l2inner a b f m') ↔
        ∃ c : Fin N → ℝ, f =ᵐ[volume.restrict (Ioc a b)] fun r => ∑ i, c i * G i r)) ∧
    (∀ r₀ ∈ Icc a b,
      let u : Fin N → ℝ := fun i => ∫ r in a..b, G i r
      let S := spreadMatrix a b r₀ G
      u ≠ 0 →
      S.PosDef ∧
      (∀ c : Fin N → ℝ, ∑ i, u i * c i = 1 →
        (∫ r in a..b, ∑ i, c i * G i r) = 1 ∧
        12 * (∫ r in a..b, (r - r₀) ^ 2 * (∑ i, c i * G i r) ^ 2) = quadForm S c) ∧
      (∀ L : ℝ, 0 < L → a ≤ r₀ - L / 2 → r₀ + L / 2 ≤ b →
        12 * (∫ r in a..b, (r - r₀) ^ 2 *
          (if r ∈ Icc (r₀ - L / 2) (r₀ + L / 2) then 1 / L else 0) ^ 2) = L) ∧
      ∀ w : ℝ, 0 < w →
        (∀ θ ∈ Icc 0 (Real.pi / 2),
          (tradeoffMatrix S E w θ).PosDef ∧
          ∑ i, u i * tradeoffCoeffs S E u w θ i = 1 ∧
          quadForm (tradeoffMatrix S E w θ) (tradeoffCoeffs S E u w θ) =
            1 / ∑ j, u j * Matrix.mulVec (tradeoffMatrix S E w θ)⁻¹ u j ∧
          ∀ c : Fin N → ℝ, ∑ i, u i * c i = 1 → c ≠ tradeoffCoeffs S E u w θ →
            quadForm (tradeoffMatrix S E w θ) (tradeoffCoeffs S E u w θ) <
              quadForm (tradeoffMatrix S E w θ) c) ∧
        MonotoneOn (fun θ => quadForm S (tradeoffCoeffs S E u w θ))
          (Icc 0 (Real.pi / 2)) ∧
        AntitoneOn (fun θ => quadForm E (tradeoffCoeffs S E u w θ))
          (Icc 0 (Real.pi / 2)) ∧
        (∀ c : Fin N → ℝ, ∑ i, u i * c i = 1 → ∃ θ ∈ Icc 0 (Real.pi / 2),
          quadForm S (tradeoffCoeffs S E u w θ) ≤ quadForm S c ∧
          quadForm E (tradeoffCoeffs S E u w θ) ≤ quadForm E c) ∧
        (∀ θ ∈ Icc 0 (Real.pi / 2), ¬ ∃ c : Fin N → ℝ, ∑ i, u i * c i = 1 ∧
          quadForm S c < quadForm S (tradeoffCoeffs S E u w θ) ∧
          quadForm E c < quadForm E (tradeoffCoeffs S E u w θ)) ∧
        Convex ℝ {z : ℝ × ℝ | ∃ c : Fin N → ℝ, ∑ i, u i * c i = 1 ∧
          quadForm S c ≤ z.1 ∧ quadForm E c ≤ z.2})

/-! ## Magnetotelluric inverse problem -/

/-- Admissible conductivity profile `(L, σ)`: `σ` is a positive Borel measure
carried by `[0, L)`, finite on each `[0, z]` with `z < L`, and nonzero when
`L = ∞` (`L = ⊤`); when `L < ∞` a perfect conductor terminates it at `L`. -/
def IsAdmissibleProfile (L : WithTop ℝ) (σ : Measure ℝ) : Prop :=
  (L ≠ ⊤ → ∃ L' : ℝ, L = L' ∧ 0 < L' ∧ σ (Ici L') = 0) ∧
  σ (Iio 0) = 0 ∧
  (∀ z : ℝ, 0 ≤ z → (z : WithTop ℝ) < L → σ (Icc 0 z) < ⊤) ∧
  (L = ⊤ → σ ≠ 0)

/-- `c` is the magnetotelluric response at angular frequency `ω` of the
profile `(L, σ)`: there is a field `E` with `E(z) = E(0) + ∫_0^z E'`, the
distributional equation `E'(z) - E'(0⁻) = i ω μ₀ ∫_{[0, z]} E dσ`, `E` bounded
on `[0, L)`, `E → 0` at a finite `L`, `E(0) ≠ 0`, and `c = -E(0) / E'(0⁻)`. -/
def IsMTResponse (μ₀ : ℝ) (L : WithTop ℝ) (σ : Measure ℝ) (ω : ℝ) (c : ℂ) :
    Prop :=
  ∃ (E Ep : ℝ → ℂ) (Ep₀ : ℂ),
    (∀ z : ℝ, 0 ≤ z → (z : WithTop ℝ) < L →
      E z = E 0 + ∫ y in (0 : ℝ)..z, Ep y ∧
      Ep z - Ep₀ = Complex.I * (ω * μ₀ : ℝ) * ∫ y in Icc 0 z, E y ∂σ) ∧
    (∃ B : ℝ, ∀ z : ℝ, 0 ≤ z → (z : WithTop ℝ) < L → ‖E z‖ ≤ B) ∧
    (∀ L' : ℝ, L = L' → Tendsto E (nhdsWithin L' (Iio L')) (nhds 0)) ∧
    E 0 ≠ 0 ∧ c = -E 0 / Ep₀

/-- Stieltjes response `a + ∫_{[0, ∞)} dτ(s) / (s + i ω)`. -/
def stieltjesResponse (a : ℝ) (τ : Measure ℝ) (ω : ℝ) : ℂ :=
  (a : ℂ) + ∫ s, 1 / ((s : ℂ) + Complex.I * ω) ∂τ

/-- Admissible spectral data: `a ≥ 0`, `τ` carried by `[0, ∞)` with
`∫ (1 + s)⁻¹ dτ(s) < ∞`. -/
def IsSpectralData (a : ℝ) (τ : Measure ℝ) : Prop :=
  0 ≤ a ∧ τ (Iio 0) = 0 ∧ Integrable (fun s : ℝ => 1 / (1 + s)) τ

/-- `D⁺` profile with `K` sheets: `σ = Σ_n τ_n δ_{z_n}` with
`0 ≤ z_1 < … < z_K`, `τ_n > 0`, over an insulator (`L = ⊤`) or a perfect
conductor at `L > z_K`. -/
def IsDPlus (K : ℕ) (L : WithTop ℝ) (σ : Measure ℝ) : Prop :=
  ∃ (z τ : Fin K → ℝ), StrictMono z ∧ (∀ n, 0 ≤ z n ∧ 0 < τ n) ∧
    σ = ∑ n, ENNReal.ofReal (τ n) • Measure.dirac (z n) ∧
    (L = ⊤ ∨ ∃ L' : ℝ, L = L' ∧ ∀ n, z n < L')

/-- **Weidelt–Parker `D⁺` theorem for 1D magnetotellurics.**
1. Every admissible profile has a unique response at each `ω > 0`, of the form
   `a + ∫ dτ/(s + iω)` with spectral data `(a, τ)`, `a` being the thickness
   of the insulating top layer;
2. every nonzero such function is the response of exactly one profile;
3. `D⁺` profiles with `K` sheets are exactly those with `τ` a sum of `K`
   point masses, with an insulating base iff `τ` charges `0`;
4. finite data `c_j` at `0 < ω_1 < … < ω_M` are fitted by some profile iff by
   a `D⁺` profile with at most `2M` sheets iff by some spectral data;
5. the misfit `χ² = Σ |c(ω_j) - c_j|² / s_j²` attains its infimum at a unique
   response vector, realized by a `D⁺` profile with at most `2M` sheets.

Sources: P. Weidelt, *The inverse problem of geomagnetic induction*,
Zeitschrift für Geophysik (1972); R. L. Parker, *The inverse problem of
electromagnetic induction: existence and construction of solutions based on
incomplete data*, Journal of Geophysical Research (1980); R. L. Parker,
*Geophysical Inverse Theory* (1994). -/
public theorem_wanted weidelt_parker_dplus_magnetotelluric_inverse
    (μ₀ : ℝ) (hμ₀ : 0 < μ₀) :
    (∀ L σ, IsAdmissibleProfile L σ → ∃ a τ, IsSpectralData a τ ∧
      (∀ ω : ℝ, 0 < ω → ∀ c, IsMTResponse μ₀ L σ ω c ↔ c = stieltjesResponse a τ ω) ∧
      a = sSup {z : ℝ | 0 ≤ z ∧ (z : WithTop ℝ) ≤ L ∧ σ (Iio z) = 0}) ∧
    (∀ a τ, IsSpectralData a τ → (a ≠ 0 ∨ τ ≠ 0) →
      ∃! Lσ : WithTop ℝ × Measure ℝ, IsAdmissibleProfile Lσ.1 Lσ.2 ∧
        ∀ ω : ℝ, 0 < ω → IsMTResponse μ₀ Lσ.1 Lσ.2 ω (stieltjesResponse a τ ω)) ∧
    (∀ L σ a τ (K : ℕ), IsAdmissibleProfile L σ → IsSpectralData a τ →
      (∀ ω : ℝ, 0 < ω → IsMTResponse μ₀ L σ ω (stieltjesResponse a τ ω)) →
      (IsDPlus K L σ ↔ ∃ (s w : Fin K → ℝ), Function.Injective s ∧
          (∀ n, 0 ≤ s n ∧ 0 < w n) ∧
          τ = ∑ n, ENNReal.ofReal (w n) • Measure.dirac (s n)) ∧
      (IsDPlus K L σ → (L = ⊤ ↔ τ {0} ≠ 0))) ∧
    (∀ (M : ℕ) (ω : Fin M → ℝ) (c : Fin M → ℂ), StrictMono ω → (∀ j, 0 < ω j) →
      ((∃ L σ, IsAdmissibleProfile L σ ∧ ∀ j, IsMTResponse μ₀ L σ (ω j) (c j)) ↔
        ∃ K ≤ 2 * M, ∃ L σ, IsAdmissibleProfile L σ ∧ IsDPlus K L σ ∧
          ∀ j, IsMTResponse μ₀ L σ (ω j) (c j)) ∧
      ((∃ L σ, IsAdmissibleProfile L σ ∧ ∀ j, IsMTResponse μ₀ L σ (ω j) (c j)) ↔
        ∃ a τ, IsSpectralData a τ ∧ (a ≠ 0 ∨ τ ≠ 0) ∧
          ∀ j, c j = stieltjesResponse a τ (ω j))) ∧
    (∀ (M : ℕ) (ω : Fin M → ℝ) (c : Fin M → ℂ) (s : Fin M → ℝ),
      StrictMono ω → (∀ j, 0 < ω j) → (∀ j, 0 < s j) →
      let A : Set (Fin M → ℂ) := {r | ∃ L σ, IsAdmissibleProfile L σ ∧
        ∀ j, IsMTResponse μ₀ L σ (ω j) (r j)}
      let χ2 : (Fin M → ℂ) → ℝ := fun r => ∑ j, ‖r j - c j‖ ^ 2 / s j ^ 2
      (∃ r ∈ A, χ2 r < ∑ j, ‖c j‖ ^ 2 / s j ^ 2) →
      ∃ r ∈ A, (∀ r' ∈ A, χ2 r ≤ χ2 r') ∧ (∀ r' ∈ A, χ2 r' = χ2 r → r' = r) ∧
        ∃ K ≤ 2 * M, ∃ L σ, IsAdmissibleProfile L σ ∧ IsDPlus K L σ ∧
          ∀ j, IsMTResponse μ₀ L σ (ω j) (r j))

end

end WantedExt.EarthScience.SeismicElectromagneticInverseTheoryWanted
