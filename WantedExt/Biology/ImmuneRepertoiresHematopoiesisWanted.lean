/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Immune repertoires and hematopoiesis

Formal target statements for three theorems of mathematical immunology and hematology:

1. **Perelson–Oster shape-space covering (1979).** Receptor shapes are points of a region `S` of
   finite volume `V` in the Euclidean shape space `ℝ^d`; a clone with receptor shape `x`
   recognizes every antigen shape in the open cross-reactivity ball `B_ε(x)`, of volume
   `v_ε = ω_d ε^d`. For `N` clones with independent uniform shapes on `S`, an antigen whose
   ε-ball lies in `S` escapes the whole repertoire with probability exactly `(1 - v_ε / V)^N`,
   at most `exp(-N v_ε / V)`; escape probability at most `δ` holds once
   `N v_ε / V ≥ log (1 / δ)` and forces `N v_ε / V ≥ (1 - v_ε / V) log (1 / δ)`, so the minimal
   complete repertoire is `N_min ~ (V / v_ε) log (1 / δ)` as `v_ε / V → 0`. With `M` self
   antigens of independent uniform shapes, a single clone recognizes a given antigen and
   survives negative selection with probability `q (1 - q)^M`, `q = v_ε / V`, maximal exactly
   when `v_ε = V / (M + 1)` (the specificity trade-off of De Boer and Perelson 1993).
2. **Nowak–May antigenic diversity threshold (1991).** In the `n`-strain model
   `v̇ᵢ = vᵢ (rᵢ - p xᵢ - s z)`, `ẋᵢ = k vᵢ - u v xᵢ`, `ż = k' v - u v z`, `v = ∑ vᵢ`, the total
   viral load tends to infinity when `∑ᵢ (u rᵢ - s k') > p k` (immune responses starting at most
   at their saturation levels `∑ xᵢ = k / u`, `z = k' / u`), and tends to zero when
   `n (u rᵢ - s k') < p k` for every strain. For equal replication rates `rᵢ = r` with
   `u r > s k'` the two conditions read `n > n_c` and `n < n_c` for the diversity threshold
   `n_c = p k / (u r - s k')`, which is `p k / (u r)` when `s = 0`.
3. **Mackey–Glass hematopoiesis (1977).** The delay equation
   `Ṗ(t) = β θ^n P(t - τ) / (θ^n + P(t - τ)^n) - γ P(t)` with `β > γ > 0`, `θ > 0`, `n > 0` has the
   unique positive steady state `P* = θ (β / γ - 1)^(1 / n)`, whose linearization has the
   characteristic equation `λ + γ + B e^(-λ τ) = 0` with `B = γ (n (1 - γ / β) - 1) > -γ`. If
   `B ≤ γ` every characteristic root has negative real part for every delay; if `B > γ` the
   roots stay in the open left half-plane exactly up to the critical delay
   `τ_c = arccos (-γ / B) / √(B² - γ²)`, where the pair `± i √(B² - γ²)` crosses the imaginary
   axis transversally from left to right, and nonconstant periodic solutions of the nonlinear
   equation bifurcate from `P*` at `τ_c` (Hopf bifurcation for delay equations). The direction
   of the bifurcation and the period-doubling route to chaos reported by Mackey and Glass are
   not stated here.

Sources:
- A. S. Perelson and G. F. Oster, *Theoretical studies of clonal selection: minimal antibody
  repertoire size and reliability of self–non-self discrimination*, J. Theor. Biol. 81 (1979),
  645–670.
- R. J. De Boer and A. S. Perelson, *How diverse should the immune system be?*, Proc. R. Soc.
  Lond. B 252 (1993), 171–175.
- M. A. Nowak and R. M. May, *Mathematical biology of HIV infections: antigenic variation and
  diversity threshold*, Math. Biosci. 106 (1991), 1–21.
- M. A. Nowak, R. M. Anderson, A. R. McLean, T. F. W. Wolfs, J. Goudsmit and R. M. May,
  *Antigenic diversity thresholds and the development of AIDS*, Science 254 (1991), 963–969.
- M. C. Mackey and L. Glass, *Oscillation and chaos in physiological control systems*, Science
  197 (1977), 287–289.
- N. D. Hayes, *Roots of the transcendental equation associated with a certain
  difference-differential equation*, J. London Math. Soc. 25 (1950), 226–232.
- J. K. Hale and S. M. Verduyn Lunel, *Introduction to Functional Differential Equations*,
  Springer (1993), §11.1 (Hopf bifurcation for retarded equations).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace WantedExt.Biology.ImmuneRepertoiresHematopoiesisWanted

/-! ## Perelson–Oster shape-space covering -/

/-- The volume `v_ε` of a cross-reactivity ball of radius `ε` in the `d`-dimensional Euclidean
shape space: `volume.real (Metric.ball 0 ε)`. By translation invariance it is the volume of every
ball of radius `ε`; for `d ≥ 1` and `ε ≥ 0` it equals `ω_d ε^d` with
`ω_d = π^(d / 2) / Γ(d / 2 + 1)` (`EuclideanSpace.volume_ball`). -/
noncomputable def recognitionVolume (d : ℕ) (ε : ℝ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)

/-- The probability that an antigen of shape `y` escapes recognition by a repertoire of `N`
clones whose receptor shapes are independent and uniformly distributed on the shape-space region
`S`: the measure, under the product `Measure.pi` of `N` copies of the uniform law
`ProbabilityTheory.cond volume S` on `S`, of the configurations `x : Fin N → ℝ^d` in which no
clone's cross-reactivity ball `Metric.ball (x i) ε` contains `y` (Perelson–Oster 1979). -/
noncomputable def escapeProbability (d N : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin N => ProbabilityTheory.cond volume S).real
    {x | ∀ i, y ∉ Metric.ball (x i) ε}

/-- **Perelson–Oster escape probability and minimal repertoire size** (Perelson–Oster 1979). Let
`S` be a region of finite volume in the `d`-dimensional Euclidean shape space, let `ε > 0`, and let
`y` be an antigen shape whose cross-reactivity ball `Metric.ball y ε` lies in `S`. Write
`p = recognitionVolume d ε / volume.real S` for the fraction `v_ε / V` of shape space recognized by
one clone and `P = escapeProbability d N S y ε` for the probability that `y` escapes a repertoire
of `N` independent uniform clones. Then:

1. `0 < p ≤ 1`;
2. (exact escape probability) `P = (1 - p) ^ N`;
3. (exponential bound) `P ≤ Real.exp (-(N * p))`;
4. (completeness threshold) for every `δ ∈ (0, 1]`: if `Real.log δ⁻¹ ≤ N * p` then `P ≤ δ`; and if
   `P ≤ δ` then `(1 - p) * Real.log δ⁻¹ ≤ N * p`. -/
theorem_wanted perelson_oster_escape_probability
    (d N : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) (hS : volume S ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (hε : 0 < ε) (hyS : Metric.ball y ε ⊆ S) :
    let p := recognitionVolume d ε / volume.real S
    let P := escapeProbability d N S y ε
    0 < p ∧ p ≤ 1 ∧
    P = (1 - p) ^ N ∧
    P ≤ Real.exp (-((N : ℝ) * p)) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (Real.log δ⁻¹ ≤ (N : ℝ) * p → P ≤ δ) ∧
      (P ≤ δ → (1 - p) * Real.log δ⁻¹ ≤ (N : ℝ) * p)

/-- The probability that one clone, with receptor shape `x` uniformly distributed on `S`,
recognizes the antigen shape `y` (`dist x y < ε`) and survives negative selection against `M`
self antigens whose shapes `s j` are independent and uniformly distributed on `S`, independent of
`x` (no self antigen in its cross-reactivity ball: `ε ≤ dist x (s j)` for every `j`). It is the
measure of that event under the product of `ProbabilityTheory.cond volume S` with
`Measure.pi` of `M` copies of `ProbabilityTheory.cond volume S`. -/
noncomputable def tolerantRecognitionProbability (d M : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  ((ProbabilityTheory.cond volume S).prod
      (Measure.pi fun _ : Fin M => ProbabilityTheory.cond volume S)).real
    {q | dist q.1 y < ε ∧ ∀ j, ε ≤ dist q.1 (q.2 j)}

/-- The closed form `q * (1 - q) ^ M`, with `q = recognitionVolume d ε / volume.real S`, of the
probability that one clone of cross-reactivity radius `ε` recognizes a given antigen and survives
negative selection against `M` self antigens in a shape-space region `S`. -/
noncomputable def tolerantRecognitionFormula (d M : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) : ℝ :=
  recognitionVolume d ε / volume.real S * (1 - recognitionVolume d ε / volume.real S) ^ M

/-- **Self-tolerance and the optimal cross-reactivity radius** (Perelson–Oster 1979; De Boer and
Perelson 1993). Let `S` be a region of finite positive volume in the `d`-dimensional Euclidean
shape space, `d ≥ 1`, and let `M` be the number of self antigens. Then:

1. (exact single-clone probability) for every antigen shape `y` and every `ε > 0` with
   `Metric.ball y (2 * ε) ⊆ S`, `tolerantRecognitionProbability d M S y ε` equals
   `tolerantRecognitionFormula d M S ε`, that is, `q * (1 - q) ^ M` with
   `q = recognitionVolume d ε / volume.real S`;
2. (optimal specificity) there is `εStar > 0` with
   `recognitionVolume d εStar = volume.real S / (M + 1)` such that, among all radii `ε > 0` with
   `recognitionVolume d ε ≤ volume.real S`, the formula is maximal at `εStar` and only there;
3. (optimal value) `tolerantRecognitionFormula d M S εStar = M ^ M / (M + 1) ^ (M + 1)`. -/
theorem_wanted self_tolerance_optimal_cross_reactivity
    (d M : ℕ) (hd : 0 < d) (S : Set (EuclideanSpace ℝ (Fin d))) (hS₀ : volume S ≠ 0)
    (hS : volume S ≠ ⊤) :
    (∀ (y : EuclideanSpace ℝ (Fin d)) (ε : ℝ), 0 < ε → Metric.ball y (2 * ε) ⊆ S →
      tolerantRecognitionProbability d M S y ε = tolerantRecognitionFormula d M S ε) ∧
    ∃ εStar : ℝ, 0 < εStar ∧ recognitionVolume d εStar = volume.real S / ((M : ℝ) + 1) ∧
      (∀ ε : ℝ, 0 < ε → recognitionVolume d ε ≤ volume.real S →
        tolerantRecognitionFormula d M S ε ≤ tolerantRecognitionFormula d M S εStar ∧
        (tolerantRecognitionFormula d M S ε = tolerantRecognitionFormula d M S εStar →
          ε = εStar)) ∧
      tolerantRecognitionFormula d M S εStar = (M : ℝ) ^ M / ((M : ℝ) + 1) ^ (M + 1)

/-! ## Nowak–May antigenic diversity threshold -/

/-- `(v, x, z)` solves, for `t ≥ 0`, the Nowak–May model of `n` antigenically distinct virus
strains with densities `v i`, strain-specific immune responses `x i` and a cross-reactive response
`z`: each component is continuous on `[0, ∞)` and, for every `t > 0`,
`v̇ᵢ = vᵢ (rᵢ - p xᵢ - s z)`, `ẋᵢ = k vᵢ - u v xᵢ` and `ż = k' v - u v z`, where
`v = ∑ j, v j` is the total viral load. Here `r i` is the replication rate of strain `i`, `p` and
`s` the killing rates of the specific and cross-reactive responses, `k` and `k'` their
stimulation rates, and `u` the rate at which the total viral load impairs immune responses
(Nowak and May 1991). -/
def IsAntigenicVariationSolution (n : ℕ) (r : Fin n → ℝ) (p s k k' u : ℝ)
    (v x : Fin n → ℝ → ℝ) (z : ℝ → ℝ) : Prop :=
  (∀ i, ContinuousOn (v i) (Set.Ici 0)) ∧ (∀ i, ContinuousOn (x i) (Set.Ici 0)) ∧
    ContinuousOn z (Set.Ici 0) ∧
    ∀ t : ℝ, 0 < t →
      (∀ i, HasDerivAt (v i) (v i t * (r i - p * x i t - s * z t)) t) ∧
      (∀ i, HasDerivAt (x i) (k * v i t - u * (∑ j, v j t) * x i t) t) ∧
      HasDerivAt z (k' * (∑ j, v j t) - u * (∑ j, v j t) * z t) t

/-- **Nowak–May antigenic diversity threshold** (Nowak and May 1991; Nowak et al. 1991). Let
`p, k, u > 0` and `s ≥ 0`, and let `(v, x, z)` solve the `n`-strain model
(`IsAntigenicVariationSolution`) with every strain present initially, `v i 0 > 0`. Then:

1. (escape above the threshold) if `p * k < ∑ i, (u * r i - s * k')`, and the immune responses
   start at most at their saturation levels, `∑ i, x i 0 ≤ k / u` and `z 0 ≤ k' / u`, then the total
   viral load `∑ i, v i t` tends to infinity as `t → ∞`;
2. (control below the threshold) if `n * (u * r i - s * k') < p * k` for every strain `i`, then
   the total viral load `∑ i, v i t` tends to `0` as `t → ∞`, whatever the initial immune
   responses. -/
theorem_wanted antigenic_diversity_threshold
    (n : ℕ) (r : Fin n → ℝ) (p s k k' u : ℝ) (hp : 0 < p) (hs : 0 ≤ s) (hk : 0 < k)
    (hu : 0 < u) (v x : Fin n → ℝ → ℝ) (z : ℝ → ℝ)
    (hsol : IsAntigenicVariationSolution n r p s k k' u v x z) (hv₀ : ∀ i, 0 < v i 0) :
    (p * k < ∑ i, (u * r i - s * k') → ∑ i, x i 0 ≤ k / u → z 0 ≤ k' / u →
      Tendsto (fun t => ∑ i, v i t) atTop atTop) ∧
    ((∀ i, (n : ℝ) * (u * r i - s * k') < p * k) →
      Tendsto (fun t => ∑ i, v i t) atTop (𝓝 0))

/-! ## Mackey–Glass hematopoiesis and its delay-induced Hopf bifurcation -/

/-- The Mackey–Glass production rate `β θ^n P / (θ^n + P^n)` of circulating blood cells as a
function of the cell density `P` one maturation delay earlier, with maximal rate `β`, threshold
`θ` and Hill exponent `n` (real powers; Mackey and Glass 1977). -/
noncomputable def mackeyGlassProduction (β θ n P : ℝ) : ℝ :=
  β * θ ^ n * P / (θ ^ n + P ^ n)

/-- The positive steady state `P* = θ (β / γ - 1)^(1 / n)` of the Mackey–Glass equation with
loss rate `γ`. -/
noncomputable def mackeyGlassEquilibrium (β γ θ n : ℝ) : ℝ :=
  θ * (β / γ - 1) ^ (1 / n)

/-- The feedback gain `B = γ (n (1 - γ / β) - 1)` of the Mackey–Glass equation at its positive
steady state: the derivative of the production rate there is `-B`. -/
noncomputable def mackeyGlassFeedbackGain (β γ n : ℝ) : ℝ :=
  γ * (n * (1 - γ / β) - 1)

/-- The characteristic function `Δ(z) = z + γ + B e^(-z τ)` of the linear delay equation
`ẏ(t) = -γ y(t) - B y(t - τ)`, the linearization of the Mackey–Glass equation at its positive
steady state. -/
noncomputable def mackeyGlassCharacteristic (γ B τ : ℝ) (z : ℂ) : ℂ :=
  z + (γ : ℂ) + (B : ℂ) * Complex.exp (-(z * (τ : ℂ)))

/-- The critical maturation delay `τ_c = arccos (-γ / B) / √(B² - γ²)`. -/
noncomputable def mackeyGlassCriticalDelay (γ B : ℝ) : ℝ :=
  Real.arccos (-γ / B) / Real.sqrt (B ^ 2 - γ ^ 2)

/-- **Mackey–Glass steady state and linearization** (Mackey and Glass 1977). Let `β > γ > 0`,
`θ > 0` and `n > 0`, and write `P* = mackeyGlassEquilibrium β γ θ n` and
`B = mackeyGlassFeedbackGain β γ n`. Then:

1. `P* > 0`;
2. (unique positive steady state) a density `P > 0` is a steady state,
   `mackeyGlassProduction β θ n P = γ * P`, if and only if `P = P*`;
3. (linearization) the production rate `mackeyGlassProduction β θ n` has derivative `-B` at `P*`,
   so the linearization of the delay equation at `P*` is `ẏ(t) = -γ y(t) - B y(t - τ)`;
4. `-γ < B`. -/
theorem_wanted mackey_glass_equilibrium_and_linearization
    (β γ θ n : ℝ) (hγ : 0 < γ) (hβγ : γ < β) (hθ : 0 < θ) (hn : 0 < n) :
    let Pstar := mackeyGlassEquilibrium β γ θ n
    0 < Pstar ∧
    (∀ P : ℝ, 0 < P → (mackeyGlassProduction β θ n P = γ * P ↔ P = Pstar)) ∧
    HasDerivAt (mackeyGlassProduction β θ n) (-mackeyGlassFeedbackGain β γ n) Pstar ∧
    -γ < mackeyGlassFeedbackGain β γ n

/-- **Characteristic roots of the linearized Mackey–Glass equation** (Hayes 1950, applied to the
Mackey–Glass linearization). Let `β > γ > 0` and `n > 0`, and write
`B = mackeyGlassFeedbackGain β γ n` and `Δ = mackeyGlassCharacteristic γ B`. Then:

1. (delay-independent stability) if `B ≤ γ`, then for every delay `τ ≥ 0` every root `z` of
   `Δ τ` has `z.re < 0`;
2. if `γ < B`, write `ω₀ = √(B² - γ²)` and `τc = mackeyGlassCriticalDelay γ B`; then:
   - `τc > 0`, and for every `τ ∈ [0, τc)` every root of `Δ τ` has negative real part;
   - at `τ = τc` every root has nonpositive real part, the only roots on the imaginary axis are
     `ω₀ i` and `-ω₀ i`, and `ω₀ i` is a root;
   - for every `τ > τc` some root of `Δ τ` has positive real part;
   - (transversality) there are `δ > 0` and a function `root : ℝ → ℂ` with `root τc = ω₀ i` such
     that `root τ` is a root of `Δ τ` whenever `|τ - τc| < δ`, and `root` has derivative
     `-(ω₀ i) (ω₀ i + γ) / (1 + τc (ω₀ i + γ))` at `τc`, a number with positive real part. -/
theorem_wanted mackey_glass_characteristic_roots
    (β γ n : ℝ) (hγ : 0 < γ) (hβγ : γ < β) (hn : 0 < n) :
    let B := mackeyGlassFeedbackGain β γ n
    (B ≤ γ → ∀ τ : ℝ, 0 ≤ τ → ∀ z : ℂ, mackeyGlassCharacteristic γ B τ z = 0 → z.re < 0) ∧
    (γ < B →
      let ω₀ := Real.sqrt (B ^ 2 - γ ^ 2)
      let τc := mackeyGlassCriticalDelay γ B
      let rootSpeed : ℂ := -((ω₀ : ℂ) * Complex.I) * ((ω₀ : ℂ) * Complex.I + (γ : ℂ)) /
        (1 + (τc : ℂ) * ((ω₀ : ℂ) * Complex.I + (γ : ℂ)))
      0 < τc ∧
      (∀ τ : ℝ, 0 ≤ τ → τ < τc → ∀ z : ℂ, mackeyGlassCharacteristic γ B τ z = 0 → z.re < 0) ∧
      (∀ z : ℂ, mackeyGlassCharacteristic γ B τc z = 0 →
        z.re ≤ 0 ∧ (z.re = 0 → z = (ω₀ : ℂ) * Complex.I ∨ z = -((ω₀ : ℂ) * Complex.I))) ∧
      mackeyGlassCharacteristic γ B τc ((ω₀ : ℂ) * Complex.I) = 0 ∧
      (∀ τ : ℝ, τc < τ → ∃ z : ℂ, mackeyGlassCharacteristic γ B τ z = 0 ∧ 0 < z.re) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∃ root : ℝ → ℂ, root τc = (ω₀ : ℂ) * Complex.I ∧
        (∀ τ : ℝ, |τ - τc| < δ → mackeyGlassCharacteristic γ B τ (root τ) = 0) ∧
        HasDerivAt root rootSpeed τc) ∧
      0 < rootSpeed.re)

/-- **Mackey–Glass delay-induced Hopf bifurcation** (Mackey and Glass 1977; the Hopf bifurcation
theorem for retarded equations, Hale and Verduyn Lunel 1993, §11.1). Let `β > γ > 0` and
`θ > 0`, with feedback gain `B = mackeyGlassFeedbackGain β γ n` above `γ`, and write
`P* = mackeyGlassEquilibrium β γ θ n`, `ω₀ = √(B² - γ²)` and
`τc = mackeyGlassCriticalDelay γ B`. Then periodic oscillations of the blood-cell density bifurcate
from `P*` at `τc`: there are delays `τs m → τc`, periods `T m → 2π / ω₀` and functions `P m` such
that, for every `m`, `τs m > 0`, `T m > 0`, `P m` is periodic with least positive period `T m`,
`P m` is not constant, `P m t > 0` for all `t`, and `P m` solves the Mackey–Glass equation with
delay `τs m` on all of `ℝ`:
`HasDerivAt (P m) (mackeyGlassProduction β θ n (P m (t - τs m)) - γ * P m t) t`; moreover
`P m → P*` uniformly: for every `ε > 0`, eventually `|P m t - P*| < ε` for all `t`. -/
theorem_wanted mackey_glass_hopf_periodic_orbits
    (β γ θ n : ℝ) (hγ : 0 < γ) (hβγ : γ < β) (hθ : 0 < θ)
    (hB : γ < mackeyGlassFeedbackGain β γ n) :
    let Pstar := mackeyGlassEquilibrium β γ θ n
    let B := mackeyGlassFeedbackGain β γ n
    ∃ (τs T : ℕ → ℝ) (P : ℕ → ℝ → ℝ),
      Tendsto τs atTop (𝓝 (mackeyGlassCriticalDelay γ B)) ∧
      Tendsto T atTop (𝓝 (2 * Real.pi / Real.sqrt (B ^ 2 - γ ^ 2))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ t : ℝ, |P m t - Pstar| < ε) ∧
      ∀ m : ℕ, 0 < τs m ∧ 0 < T m ∧ Function.Periodic (P m) (T m) ∧
        (∀ T' : ℝ, 0 < T' → T' < T m → ¬ Function.Periodic (P m) T') ∧
        (∃ t₁ t₂ : ℝ, P m t₁ ≠ P m t₂) ∧ (∀ t : ℝ, 0 < P m t) ∧
        ∀ t : ℝ, HasDerivAt (P m)
          (mackeyGlassProduction β θ n (P m (t - τs m)) - γ * P m t) t

end WantedExt.Biology.ImmuneRepertoiresHematopoiesisWanted
