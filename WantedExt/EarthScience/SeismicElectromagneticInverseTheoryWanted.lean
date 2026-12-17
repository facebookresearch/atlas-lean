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

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.SeismicElectromagneticInverseTheoryWanted

noncomputable section

/-! ## Travel-time inversion -/

-- Turning radius. The turning radius of the ray with ray parameter $p$ in
-- the modified-slowness profile $\eta(r) = r/v(r)$ on $[r_0, R]$:
-- $r_p = \inf\{r \in [r_0, R] : \eta(s) > p \text{ for all } s \in (r, R]\}$.
private def turningRadius (η : ℝ → ℝ) (r₀ R p : ℝ) : ℝ :=
  sInf {r : ℝ | r ∈ Icc r₀ R ∧ ∀ s ∈ Ioc r R, p < η s}

-- Epicentral distance. The epicentral distance (in radians) of the ray with
-- ray parameter $p$ turning at $r_p$:
-- $\Delta(p) = 2 \int_{r_p}^{R} \frac{p}{r \sqrt{\eta(r)^2 - p^2}} \, dr$.
private def epicentralDistance (η : ℝ → ℝ) (r₀ R p : ℝ) : ℝ :=
  2 * ∫ r in turningRadius η r₀ R p..R, p / (r * Real.sqrt (η r ^ 2 - p ^ 2))

-- Travel time. The travel time of the ray with ray parameter $p$ turning at
-- $r_p$: $T(p) = 2 \int_{r_p}^{R} \frac{\eta(r)^2}{r \sqrt{\eta(r)^2 - p^2}} \, dr$.
private def travelTime (η : ℝ → ℝ) (r₀ R p : ℝ) : ℝ :=
  2 * ∫ r in turningRadius η r₀ R p..R, η r ^ 2 / (r * Real.sqrt (η r ^ 2 - p ^ 2))

-- Inverse hyperbolic cosine. $\cosh^{-1} x = \ln(x + \sqrt{x^2 - 1})$ for
-- $x \ge 1$.
private def arcosh (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 - 1))

/-- **Herglotz–Wiechert seismic velocity Abel inversion.**
Let $0 < r_0 < R$, let $v > 0$ on $[r_0, R]$ and $\eta(r) = r/v(r)$ with
$\eta \in C^1$ and $\eta' > 0$ on $[r_0, R]$ (no low-velocity zone). For every ray
parameter $p \in (\eta(r_0), \eta(R))$:
0. the turning radius $r_p \in (r_0, R)$ satisfies $\eta(r_p) = p$;
1. (Benndorf) $\tau(p) = T(p) - p \Delta(p)$ has derivative $-\Delta(p)$, hence
   $dT/dp = p \, d\Delta/dp$ wherever $\Delta$ is differentiable;
2. $\ln(R/r_{p_1}) = \frac{1}{\pi} \int_{p_1}^{\eta(R)} \frac{\Delta(p)}{\sqrt{p^2 - p_1^2}} \, dp$
   and $v(r_{p_1}) = r_{p_1}/p_1$;
3. if moreover $\Delta$ is strictly decreasing and $C^1$ on $(\eta(r_0), \eta(R))$
   with $\Delta(p) \to 0$ as $p \to \eta(R)^-$, and $P$ inverts $\Delta$, then
   $\ln(R/r_{p_1}) = \frac{1}{\pi} \int_0^{\Delta(p_1)} \cosh^{-1}(P(\Delta)/p_1) \, d\Delta$;
4. consequently two such profiles with the same travel-time curve
   $\{(\Delta(p), T(p))\}$ coincide on $[r_0, R]$.

Sources:
- G. Herglotz, Über das Benndorfsche Problem der Fortpflanzungsgeschwindigkeit der Erdbebenstrahlen,
  *Physikalische Zeitschrift* 8 (1907), pp. 145–147, credited for items 2 and 3, as presented in
  K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §9.4.1 and Box 9.3, pp. 414–423 (not read; unverified).
- E. Wiechert and K. Zoeppritz, Über Erdbebenwellen, *Nachrichten von der Königlichen Gesellschaft
  der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse* (1907), pp. 415–549, credited
  for items 2 and 3, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed.,
  University Science Books (2002), §9.4.1 and Box 9.3, pp. 414–423 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §9.3, pp. 407–413, for item 1, and §9.4.1 with Box 9.3, pp. 414–423, for items 2 and 3
  (not read; unverified). -/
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

-- Gerver–Markushevich correction term. The correction for the waveguide
-- $(a, b)$ with edge slowness $q$:
-- $C(p_1) = \int_a^b \left[1 - \frac{2}{\pi}
-- \arcsin \sqrt{\frac{q^2 - p_1^2}{\eta(r)^2 - p_1^2}}\right] \frac{dr}{r}$.
private def lvzCorrection (η : ℝ → ℝ) (a b q p₁ : ℝ) : ℝ :=
  ∫ r in a..b,
    (1 - (2 / Real.pi) *
      Real.arcsin (Real.sqrt ((q ^ 2 - p₁ ^ 2) / (η r ^ 2 - p₁ ^ 2)))) / r

-- Slowness distribution. The distribution of slowness in the waveguide
-- $(a, b)$ with respect to $dr/r$:
-- $N(s) = \int_{\{r \in (a, b) : \eta(r) > s\}} \frac{dr}{r}$.
private def slownessDistribution (η : ℝ → ℝ) (a b s : ℝ) : ℝ :=
  ∫ r in a..b, if s < η r then 1 / r else 0

-- Visible radii. The radii $r \in [r_0, R]$ with
-- $\eta(r) = \min_{s \in [r, R]} \eta(s)$.
private def visibleSet (η : ℝ → ℝ) (r₀ R : ℝ) : Set ℝ :=
  {r | r ∈ Icc r₀ R ∧ ∀ s ∈ Icc r R, η r ≤ η s}

-- Admissible low-velocity-zone profile. A profile $\eta$, continuous and
-- piecewise $C^1$ on $[r_0, R]$, such that $r_0$ is visible, the invisible set is
-- the disjoint union of the waveguides $(a_k, b_k)$, and at each visible $r$ other
-- than the $b_k$ the one-sided derivatives of $\eta$ taken within the visible set
-- are positive.
private structure LVZProfile (r₀ R : ℝ) (K : ℕ) where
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
For an admissible profile with waveguides $(a_k, b_k)$ and $q_k = \eta(a_k)$:
0. $\eta(b_k) = q_k$ and $\eta > q_k$ on $(a_k, b_k)$;
1. for $p_1 > \max_k q_k$ the uncorrected Herglotz–Wiechert formula holds;
2. any admissible profile that agrees with $\eta$ outside $(a_k, b_k)$ and has
   the same distribution $N_k$ gives the same $\Delta(p)$ and $T(p)$; in
   particular the reflected profile $\tilde\eta(r) = \eta(a_k b_k/r)$ inside does;
3. for admissible $p_1 \notin \{q_k\}$,
   $\ln(R/r_{p_1}) = \frac{1}{\pi} \int_{p_1}^{\eta(R)} \frac{\Delta}{\sqrt{p^2 - p_1^2}} \, dp
   + \sum_{q_k > p_1} C_k(p_1)$ with $0 < C_k(p_1) < \ln(b_k/a_k)$.

Sources:
- M. L. Gerver and V. M. Markushevich, Determination of a seismic wave velocity from the travel-time
  curve, *Geophysical Journal of the Royal Astronomical Society* 11 (1966), pp. 165–173,
  [DOI:10.1111/j.1365-246x.1966.tb03498.x](https://doi.org/10.1111/j.1365-246x.1966.tb03498.x), §3
  (waveguide non-uniqueness and the bound $0<C_k(p_1)<\ln(b_k/a_k)$ in item 3), and credited for
  items 1 and 2 as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed.,
  University Science Books (2002), §9.4.1, pp. 414–423, and §9.4.2, pp. 423–429
  (not read; unverified).
- M. L. Gerver and V. M. Markushevich, On the characteristic properties of travel-time curves,
  *Geophysical Journal of the Royal Astronomical Society* 13 (1967), pp. 241–246,
  [DOI:10.1111/j.1365-246x.1967.tb02158.x](https://doi.org/10.1111/j.1365-246x.1967.tb02158.x), §2
  (properties of the delay-time jump and the bound $0<C_k(p_1)<\ln(b_k/a_k)$ in item 3)
  (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §9.4.1, pp. 414–423, for item 1, and §9.4.2, pp. 423–429, for items 2 and 3
  (not read; unverified). -/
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

-- Square integrability on an interval. The function $f$ is square
-- integrable on $(a, b)$: almost everywhere strongly measurable there, with $f^2$
-- integrable on the interval.
private def IsL2On (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioc a b)) ∧
    IntervalIntegrable (fun r => f r ^ 2) volume a b

-- The $L^2$ inner product. The inner product
-- $\langle f, g \rangle = \int_a^b f g \, dr$ on $L^2(a, b)$.
private def l2inner (a b : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ r in a..b, f r * g r

-- Quadratic form. $c^\top Q c = \sum_i \sum_j c_i Q_{ij} c_j$.
private def quadForm {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * Q i j * c j

-- Backus–Gilbert spread matrix.
-- $S_{ij} = 12 \int_a^b (r - r_0)^2 G_i G_j \, dr$.
private def spreadMatrix {N : ℕ} (a b r₀ : ℝ) (G : Fin N → ℝ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => 12 * ∫ r in a..b, (r - r₀) ^ 2 * G i r * G j r

-- Backus–Gilbert trade-off matrix.
-- $Q_\theta = \cos\theta \, S + w \sin\theta \, E$.
private def tradeoffMatrix {N : ℕ} (S E : Matrix (Fin N) (Fin N) ℝ) (w θ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Real.cos θ • S + (w * Real.sin θ) • E

-- Optimal trade-off coefficients.
-- $c(\theta) = Q_\theta^{-1} u/(u^\top Q_\theta^{-1} u)$.
private def tradeoffCoeffs {N : ℕ} (S E : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ)
    (w θ : ℝ) : Fin N → ℝ :=
  let y := Matrix.mulVec (tradeoffMatrix S E w θ)⁻¹ u
  fun i => y i / ∑ j, u j * y j

/-- **Backus–Gilbert linear inverse theory.**
For linearly independent kernels $G_1, \dots, G_N \in L^2(a, b)$ (nonsingular
Gram matrix $\Gamma$) and error covariance $E \succ 0$:
1. the minimum-norm fitting model is $m_0 = \sum_j \alpha_j G_j$ with
   $\Gamma \alpha = d$; the annihilator of the kernels contains $n$ independent
   functions for every $n$; $\int f m$ is constant on fitting models iff
   $f \in \operatorname{span}\{G_i\}$ almost everywhere;
2. for $r_0 \in [a,b]$ and $u = (\int_a^b G_i)_i \ne 0$: for $u^\top c = 1$ the
   kernel $A = \sum_i c_i G_i$ is unimodular with spread
   $12 \int (r - r_0)^2 A^2 = c^\top S c$, $S \succ 0$, and a boxcar of width $L$
   centered at $r_0$ inside $[a,b]$ has spread $L$;
3. for the same $r_0$ and $u$, $w > 0$ and $\theta \in [0, \pi/2]$, with
   $Q_\theta = \cos\theta \, S + w \sin\theta \, E$ and
   $c(\theta) = Q_\theta^{-1} u/(u^\top Q_\theta^{-1} u)$:
   $Q_\theta \succ 0$ and $c(\theta)$ is the unique minimizer of $c^\top Q_\theta c$
   on $u^\top c = 1$ with minimum $1/(u^\top Q_\theta^{-1} u)$; spread is
   nondecreasing and variance nonincreasing in $\theta$; the curve is the whole
   Pareto frontier and the region above it is convex.

Sources:
- G. Backus and F. Gilbert, The resolving power of gross Earth data, *Geophysical Journal of the
  Royal Astronomical Society* 16 (1968), pp. 169–205,
  [DOI:10.1111/j.1365-246x.1968.tb00216.x](https://doi.org/10.1111/j.1365-246x.1968.tb00216.x),
  credited for items 1 and 2, as presented in R. L. Parker, *Geophysical Inverse Theory*, Princeton
  University Press (1994), [DOI:10.1515/9780691206837](https://doi.org/10.1515/9780691206837),
  §§2.04–2.05, pp. 65–79, and §4.02, pp. 201–213 (not read; unverified).
- G. Backus and F. Gilbert, Uniqueness in the inversion of inaccurate gross Earth data,
  *Philosophical Transactions of the Royal Society of London A* 266 (1970), pp. 123–192,
  [DOI:10.1098/rsta.1970.0005](https://doi.org/10.1098/rsta.1970.0005), credited for the error
  variance in item 2 and the spread–variance trade-off curve in item 3, as presented in
  R. L. Parker, *Geophysical Inverse Theory*, Princeton University Press (1994),
  [DOI:10.1515/9780691206837](https://doi.org/10.1515/9780691206837), §§3.02–3.03, pp. 131–152, and
  §4.02, pp. 201–213 (not read; unverified). -/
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

-- Admissible conductivity profile. A pair $(L, \sigma)$ where $\sigma$ is a
-- positive Borel measure carried by $[0, L)$, finite on each $[0, z]$ with $z < L$,
-- and nonzero when $L = \infty$; when $L < \infty$ a perfect conductor terminates
-- the profile at depth $L$.
private def IsAdmissibleProfile (L : WithTop ℝ) (σ : Measure ℝ) : Prop :=
  (L ≠ ⊤ → ∃ L' : ℝ, L = L' ∧ 0 < L' ∧ σ (Ici L') = 0) ∧
  σ (Iio 0) = 0 ∧
  (∀ z : ℝ, 0 ≤ z → (z : WithTop ℝ) < L → σ (Icc 0 z) < ⊤) ∧
  (L = ⊤ → σ ≠ 0)

-- Magnetotelluric response. The complex number $c$ is the magnetotelluric
-- response at angular frequency $\omega$ of the profile $(L, \sigma)$: there is a
-- field $E$ with $E(z) = E(0) + \int_0^z E'$, satisfying the distributional equation
-- $E'(z) - E'(0^-) = i \omega \mu_0 \int_{[0, z]} E \, d\sigma$, bounded on $[0, L)$,
-- tending to $0$ at a finite $L$, with $E(0) \ne 0$ and $c = -E(0)/E'(0^-)$.
private def IsMTResponse (μ₀ : ℝ) (L : WithTop ℝ) (σ : Measure ℝ) (ω : ℝ) (c : ℂ) :
    Prop :=
  ∃ (E Ep : ℝ → ℂ) (Ep₀ : ℂ),
    (∀ z : ℝ, 0 ≤ z → (z : WithTop ℝ) < L →
      E z = E 0 + ∫ y in (0 : ℝ)..z, Ep y ∧
      Ep z - Ep₀ = Complex.I * (ω * μ₀ : ℝ) * ∫ y in Icc 0 z, E y ∂σ) ∧
    (∃ B : ℝ, ∀ z : ℝ, 0 ≤ z → (z : WithTop ℝ) < L → ‖E z‖ ≤ B) ∧
    (∀ L' : ℝ, L = L' → Tendsto E (nhdsWithin L' (Iio L')) (nhds 0)) ∧
    E 0 ≠ 0 ∧ c = -E 0 / Ep₀

-- Stieltjes response. The function
-- $a + \int_{[0, \infty)} \frac{d\tau(s)}{s + i\omega}$.
private def stieltjesResponse (a : ℝ) (τ : Measure ℝ) (ω : ℝ) : ℂ :=
  (a : ℂ) + ∫ s, 1 / ((s : ℂ) + Complex.I * ω) ∂τ

-- Admissible spectral data. A pair $(a, \tau)$ with $a \ge 0$ and $\tau$ a
-- measure carried by $[0, \infty)$ with $\int (1 + s)^{-1} \, d\tau(s) < \infty$.
private def IsSpectralData (a : ℝ) (τ : Measure ℝ) : Prop :=
  0 ≤ a ∧ τ (Iio 0) = 0 ∧ Integrable (fun s : ℝ => 1 / (1 + s)) τ

-- The $D^+$ profiles. A profile with $K$ sheets:
-- $\sigma = \sum_n \tau_n \delta_{z_n}$ with $0 \le z_1 < \dots < z_K$ and $\tau_n > 0$,
-- over an insulator ($L = \infty$) or a perfect conductor at depth $L > z_K$.
private def IsDPlus (K : ℕ) (L : WithTop ℝ) (σ : Measure ℝ) : Prop :=
  ∃ (z τ : Fin K → ℝ), StrictMono z ∧ (∀ n, 0 ≤ z n ∧ 0 < τ n) ∧
    σ = ∑ n, ENNReal.ofReal (τ n) • Measure.dirac (z n) ∧
    (L = ⊤ ∨ ∃ L' : ℝ, L = L' ∧ ∀ n, z n < L')

/-- **Weidelt–Parker $D^+$ theorem for 1D magnetotellurics.**
1. Every admissible profile has a unique response at each $\omega > 0$, of the
   form $a + \int d\tau/(s + i\omega)$ with spectral data $(a, \tau)$, where $a$ is
   the thickness of the insulating top layer;
2. every nonzero such function is the response of exactly one profile;
3. $D^+$ profiles with $K$ sheets are exactly those with $\tau$ a sum of $K$
   point masses, with an insulating base iff $\tau$ charges $0$;
4. finite data $c_j$ at $0 < \omega_1 < \dots < \omega_M$ are fitted by some
   profile iff by a $D^+$ profile with at most $2M$ sheets iff by some spectral
   data;
5. if some admissible response vector has misfit below $\sum_j |c_j|^2/s_j^2$,
   the misfit $\chi^2 = \sum_j |c(\omega_j) - c_j|^2/s_j^2$ attains its infimum at
   a unique response vector, realized by a $D^+$ profile with at most $2M$
   sheets.

Sources:
- P. Weidelt, The inverse problem of geomagnetic induction, *Zeitschrift für Geophysik* 38 (1972),
  pp. 257–289, credited for items 1 and 2, as presented in R. L. Parker, *Geophysical Inverse
  Theory*, Princeton University Press (1994),
  [DOI:10.1515/9780691206837](https://doi.org/10.1515/9780691206837), Chapter 5, §5.06, pp. 333–344
  (not read; unverified).
- R. L. Parker, The inverse problem of electromagnetic induction: existence and construction of
  solutions based on incomplete data, *Journal of Geophysical Research* 85(B8) (1980),
  pp. 4421–4428, [DOI:10.1029/jb085ib08p04421](https://doi.org/10.1029/jb085ib08p04421), credited
  for item 3 and the $2M$-sheet bounds in items 4 and 5, as presented in R. L. Parker, *Geophysical
  Inverse Theory*, Princeton University Press (1994),
  [DOI:10.1515/9780691206837](https://doi.org/10.1515/9780691206837), Chapter 5, §5.06, pp. 333–344,
  and §5.08, pp. 351–367 (not read; unverified).
- R. L. Parker and K. A. Whaler, Numerical methods for establishing solutions to the inverse problem
  of electromagnetic induction, *Journal of Geophysical Research* 86(B10) (1981), pp. 9574–9584,
  [DOI:10.1029/jb086ib10p09574](https://doi.org/10.1029/jb086ib10p09574), credited for the $D^+$
  best-fit construction in item 5, as presented in R. L. Parker, *Geophysical Inverse Theory*,
  Princeton University Press (1994),
  [DOI:10.1515/9780691206837](https://doi.org/10.1515/9780691206837), Chapter 5, §5.08, pp. 351–367
  (not read; unverified). -/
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
