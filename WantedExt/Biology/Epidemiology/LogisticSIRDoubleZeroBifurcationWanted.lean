/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.LogisticSIRThresholdBelyakov
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Connected.Basic

@[expose] public noncomputable section

namespace WantedExt.Biology.Epidemiology.LogisticSIRDoubleZeroBifurcationWanted

open MeasureTheory Filter Set
open scoped Topology
open MathlibExt.Biology.Dynamics.PlanarStability

abbrev Params := LogisticSIRThresholdBelyakovWanted.Params
abbrev State := ℝ × ℝ
abbrev Evolution := State → ℝ → State

def quadrant : Set State := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

def removal (q : Params) (r : ℝ) : ℝ := q.A * q.β / r

def polynomialField (q : Params) (m r p : ℝ) (z : State) : State :=
  (z.1 * (q.A - z.1) - q.β * z.2 * z.1 - p * m,
    q.β * z.2 * z.1 - removal q r * z.2)

def extendedField (q : Params) (m r p : ℝ) (z : State) : State :=
  if z.1 = 0 then (0, -(removal q r) * z.2) else polynomialField q m r p z

def invariantRegion (q : Params) (r : ℝ) : Set State :=
  {z | z ∈ quadrant ∧ z.1 ≤ q.A ∧
    z.1 + z.2 ≤ q.A * (removal q r + q.A) / removal q r}

def IsTrajectory (q : Params) (m r p : ℝ) (x : ℝ → State) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t →
    x t ∈ quadrant ∧
    IntervalIntegrable (fun s => (extendedField q m r p (x s)).1) volume 0 t ∧
    IntervalIntegrable (fun s => (extendedField q m r p (x s)).2) volume 0 t ∧
    (x t).1 = (x 0).1 + ∫ s in 0..t, (extendedField q m r p (x s)).1 ∧
    (x t).2 = (x 0).2 + ∫ s in 0..t, (extendedField q m r p (x s)).2

def IsEvolution (q : Params) (m r p : ℝ) (φ : Evolution) : Prop :=
  (∀ z ∈ quadrant, φ z 0 = z ∧ IsTrajectory q m r p (φ z)) ∧
  (∀ z ∈ quadrant, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → φ z (s + t) = φ (φ z s) t) ∧
  (∀ z ∈ quadrant, ∀ x, IsTrajectory q m r p x → x 0 = z →
    ∀ t : ℝ, 0 ≤ t → x t = φ z t)

def pSN (q : Params) (m : ℝ) : ℝ := q.A ^ 2 / (4 * m)

def pT (q : Params) (m r : ℝ) : ℝ := q.A ^ 2 / m * (r - 1) / r ^ 2

def pH (q : Params) (m r : ℝ) : ℝ := q.A ^ 2 / (m * r ^ 2)

def pB (q : Params) (m r : ℝ) : ℝ :=
  (-2 * q.β + 1 + 2 * Real.sqrt (q.β * (r + q.β - 2))) * q.A ^ 2 / (m * r ^ 2)

def E₀ (q : Params) (m p : ℝ) : State :=
  ((q.A - Real.sqrt (q.A ^ 2 - 4 * p * m)) / 2, 0)

def E₁ (q : Params) (m p : ℝ) : State :=
  ((q.A + Real.sqrt (q.A ^ 2 - 4 * p * m)) / 2, 0)

def E₂ (q : Params) (m r p : ℝ) : State :=
  (removal q r / q.β,
    (-p * m * q.β ^ 2 + q.A * removal q r * q.β - removal q r ^ 2) /
      (q.β ^ 2 * removal q r))

def linearization (q : Params) (r : ℝ) (z : State) : Matrix (Fin 2) (Fin 2) ℝ :=
  q.jacobian z + !![0, 0; 0, q.sigma + q.g - removal q r]

def J (q : Params) (m r p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  linearization q r (E₂ q m r p)

def discriminant (q : Params) (m r p : ℝ) : ℝ :=
  (J q m r p).trace ^ 2 - 4 * (J q m r p).det

def eqType (q : Params) (r : ℝ) (z : State) : LinearType :=
  linearType (linearization q r z).trace (linearization q r z).det

def RepellingCycle (q : Params) (m r p : ℝ) (γ : ℝ → State) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ (∃ s t : ℝ, γ s ≠ γ t) ∧
  (∀ t : ℝ, 0 < (γ t).1 ∧ 0 < (γ t).2 ∧
    HasDerivAt (fun s => (γ s).1) (polynomialField q m r p (γ t)).1 t ∧
    HasDerivAt (fun s => (γ s).2) (polynomialField q m r p (γ t)).2 t) ∧
  0 < ∫ t in 0..T, (linearization q r (γ t)).trace

def SubcriticalHopf (q : Params) (m r₀ : ℝ) : Prop :=
  (J q m r₀ (pH q m r₀)).trace = 0 ∧
  0 < (J q m r₀ (pH q m r₀)).det ∧
  HasDerivAt (fun r => (J q m r (pH q m r₀)).trace) (2 * q.A / r₀ ^ 2) r₀ ∧
  HasDerivAt (fun p => (J q m r₀ p).trace) (m * r₀ / q.A) (pH q m r₀) ∧
  ∃ δ : ℝ, 0 < δ ∧ δ < r₀ - 2 ∧
    (∀ r ∈ Ioo (r₀ - δ) r₀,
      eqType q r (E₂ q m r (pH q m r₀)) = .stableFocus) ∧
    (∀ r ∈ Ioo r₀ (r₀ + δ),
      eqType q r (E₂ q m r (pH q m r₀)) = .unstableFocus) ∧
    ∃ γ : ℝ → ℝ → State, ∃ T : ℝ → ℝ,
      (∀ r ∈ Ioo (r₀ - δ) r₀, RepellingCycle q m r (pH q m r₀) (γ r) (T r)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
        ∀ r ∈ Ioo (r₀ - η) r₀, ∀ t : ℝ,
          dist (γ r t) (E₂ q m r (pH q m r₀)) < ε

def persistenceSet (q : Params) (r : ℝ) (φ : Evolution) : Set State :=
  {z | z ∈ invariantRegion q r ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ t : ℝ in atTop, ε ≤ (φ z t).2}

def endemicBasin (q : Params) (m r p : ℝ) (φ : Evolution) : Set State :=
  {z | z ∈ quadrant ∧ Tendsto (φ z) atTop (𝓝 (E₂ q m r p))}

def CycleBoundsBasin (q : Params) (m r p : ℝ) (φ : Evolution) : Prop :=
  ∃ γ : ℝ → State, ∃ T : ℝ, RepellingCycle q m r p γ T ∧
    ∃ U : Set State, IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
      U ⊆ invariantRegion q r ∧ E₂ q m r p ∈ U ∧
      frontier U = range γ ∧ endemicBasin q m r p φ = U

def numericalHeteroclinicFit : ℝ → ℝ :=
  fun r => (4495 / 1000 : ℝ) * Real.rpow r (-(2313 / 1000 : ℝ)) - 39 / 1000

structure NumericalFitReport where
  source : String
  A : ℝ
  β : ℝ
  m : ℝ
  reportedPointCount : ℕ
  fittedCurve : ℝ → ℝ
  analyticallyCertified : Bool

def heteroclinicReport (q : Params) (m : ℝ) : Option NumericalFitReport :=
  if q.A = 11 / 10 ∧ q.β = 13 / 10 ∧ m = 35 / 100 then
    some { source := "https://doi.org/10.48550/arXiv.2211.16339"
           A := q.A, β := q.β, m := m, reportedPointCount := 13
           fittedCurve := numericalHeteroclinicFit, analyticallyCertified := false }
  else none

def highVaccinationCells (q : Params) (m : ℝ) : Set (ℝ × ℝ) :=
  {θ | 0 < θ.1 ∧ 0 < θ.2 ∧
    ((2 < θ.1 ∧ pH q m θ.1 < θ.2 ∧ θ.2 < pT q m θ.1) ∨
      (pT q m θ.1 < θ.2 ∧ θ.2 < pSN q m) ∨ pSN q m < θ.2)}

def highVaccinationRegion (q : Params) (m : ℝ) : Set (ℝ × ℝ) :=
  {θ | 0 < θ.1 ∧ 0 < θ.2 ∧
    (pT q m θ.1 < θ.2 ∨ (2 < θ.1 ∧ pH q m θ.1 < θ.2) ∨ pSN q m < θ.2)}

def highVaccinationCellsInclusion (q : Params) (m : ℝ) :
    highVaccinationCells q m → highVaccinationRegion q m := by
  intro θ
  refine ⟨θ.1, ?_⟩
  rcases θ.2 with ⟨hr, hp, h⟩
  refine ⟨hr, hp, ?_⟩
  rcases h with h | h | h
  · exact Or.inr (Or.inl ⟨h.1, h.2.1⟩)
  · exact Or.inl h.1
  · exact Or.inr (Or.inr h)

structure BifurcationDiagram (q : Params) (m : ℝ) : Prop where
  original_model :
    (∀ z : State, polynomialField q m q.R₀ 0 z = q.field z) ∧
    (∀ z : State, linearization q q.R₀ z = q.jacobian z) ∧
    E₂ q m q.R₀ 0 = q.endemicEq
  boundary_extension : ∀ r p I : ℝ,
    extendedField q m r p (0, I) = (0, -(removal q r) * I)
  evolution_exists : ∀ r p : ℝ, 0 < r → 0 ≤ p → ∃ φ, IsEvolution q m r p φ
  positive_invariance : ∀ r p : ℝ, 0 < r → 0 ≤ p → ∀ φ,
    IsEvolution q m r p φ → ∀ z ∈ invariantRegion q r,
      ∀ t : ℝ, 0 ≤ t → φ z t ∈ invariantRegion q r
  equilibria : ∀ r p : ℝ, 0 < r → 0 ≤ p →
    (∀ z : State, polynomialField q m r p z = 0 ↔
      z = E₂ q m r p ∨ (p ≤ pSN q m ∧ (z = E₀ q m p ∨ z = E₁ q m p))) ∧
    ((0 < (E₂ q m r p).1 ∧ 0 < (E₂ q m r p).2) ↔ 1 < r ∧ p < pT q m r) ∧
    (∀ z ∈ quadrant, extendedField q m r p z = 0 ↔
      z = (0, 0) ∨ (0 < z.1 ∧ polynomialField q m r p z = 0))
  organizing_centre :
    E₂ q m 2 (pSN q m) = (q.A / 2, 0) ∧
    J q m 2 (pSN q m) ≠ 0 ∧
    J q m 2 (pSN q m) * J q m 2 (pSN q m) = 0 ∧
    (J q m 2 (pSN q m)).charpoly = Polynomial.X ^ 2
  saddle_node :
    (∀ p : ℝ, 0 ≤ p → p < pSN q m → E₀ q m p ≠ E₁ q m p ∧
      polynomialField q m 2 p (E₀ q m p) = 0 ∧
      polynomialField q m 2 p (E₁ q m p) = 0) ∧
    E₀ q m (pSN q m) = (q.A / 2, 0) ∧
    E₁ q m (pSN q m) = (q.A / 2, 0) ∧
    (∀ r p : ℝ, 0 < r → pSN q m < p →
      ¬ ∃ S : ℝ, 0 < S ∧ polynomialField q m r p (S, 0) = 0) ∧
    HasDerivAt (fun p => (polynomialField q m 2 p (q.A / 2, 0)).1)
      (-m) (pSN q m) ∧
    HasDerivAt (fun S => deriv (fun s => (polynomialField q m 2 (pSN q m) (s, 0)).1) S)
      (-2) (q.A / 2)
  transcritical_endpoint : E₂ q m 1 0 = E₁ q m 0 ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ r ∈ Ioo (1 - δ) 1,
        eqType q r (E₂ q m r 0) = .saddle ∧ eqType q r (E₁ q m 0) = .stableNode) ∧
      (∀ r ∈ Ioo 1 (1 + δ),
        eqType q r (E₂ q m r 0) = .stableNode ∧ eqType q r (E₁ q m 0) = .saddle)
  transcritical_lower_R₀ : ∀ r : ℝ, 1 < r → r < 2 →
    E₂ q m r (pT q m r) = E₁ q m (pT q m r) ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < pT q m r ∧ δ < pSN q m - pT q m r ∧
      (∀ p ∈ Ioo (pT q m r - δ) (pT q m r),
        eqType q r (E₂ q m r p) = .stableNode ∧ eqType q r (E₁ q m p) = .saddle) ∧
      (∀ p ∈ Ioo (pT q m r) (pT q m r + δ),
        eqType q r (E₂ q m r p) = .saddle ∧ eqType q r (E₁ q m p) = .stableNode)
  transcritical_upper_R₀ : ∀ r : ℝ, 2 < r →
    E₂ q m r (pT q m r) = E₀ q m (pT q m r) ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < pT q m r ∧ δ < pSN q m - pT q m r ∧
      (∀ p ∈ Ioo (pT q m r - δ) (pT q m r),
        eqType q r (E₂ q m r p) = .unstableNode ∧ eqType q r (E₀ q m p) = .saddle) ∧
      (∀ p ∈ Ioo (pT q m r) (pT q m r + δ),
        eqType q r (E₂ q m r p) = .saddle ∧ eqType q r (E₀ q m p) = .unstableNode)
  belyakov : ∀ r : ℝ, 0 < r → 0 < q.β * (r + q.β - 2) →
    discriminant q m r (pB q m r) = 0 ∧
    ∃ δ : ℝ, 0 < δ ∧
      (∀ p ∈ Ioo (pB q m r - δ) (pB q m r),
        discriminant q m r p < 0 ∧
        ∀ z : ℂ, IsCharRoot (J q m r p).trace (J q m r p).det z → z.im ≠ 0) ∧
      (∀ p ∈ Ioo (pB q m r) (pB q m r + δ),
        0 < discriminant q m r p ∧
        ∀ z : ℂ, IsCharRoot (J q m r p).trace (J q m r p).det z → z.im = 0)
  hopf : ∀ r : ℝ, 2 < r → SubcriticalHopf q m r
  hopf_determinant : ∀ r : ℝ, 0 < r →
    (J q m r (pH q m r)).trace = 0 ∧
    (J q m r (pH q m r)).det = removal q r ^ 2 * (r - 2) / q.β
  excluded_hopf_domain : ∀ r : ℝ, 1 < r → r < 2 →
    (E₂ q m r (pH q m r)).2 < 0 ∧
    eqType q r (E₂ q m r (pH q m r)) = .saddle
  curve_order :
    (∀ r : ℝ, 1 < r → r ≠ 2 → pT q m r < pSN q m) ∧
    pT q m 2 = pSN q m ∧ pH q m 2 = pSN q m ∧ pB q m 2 = pSN q m ∧
    (∀ r : ℝ, 2 < r → pH q m r < pT q m r ∧ pT q m r < pSN q m)
  numerical_record :
    ((q.A = 11 / 10 ∧ q.β = 13 / 10 ∧ m = 35 / 100) →
      ∃ report : NumericalFitReport, heteroclinicReport q m = some report ∧
        report.source = "https://doi.org/10.48550/arXiv.2211.16339" ∧
        report.A = q.A ∧ report.β = q.β ∧ report.m = m ∧
        report.reportedPointCount = 13 ∧ report.analyticallyCertified = false ∧
        ∀ r : ℝ, 0 < r → report.fittedCurve r =
          (4495 / 1000 : ℝ) * Real.rpow r (-(2313 / 1000 : ℝ)) - 39 / 1000) ∧
    (¬ (q.A = 11 / 10 ∧ q.β = 13 / 10 ∧ m = 35 / 100) → heteroclinicReport q m = none)
  open_persistence_region : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ V.Nonempty ∧
    ∀ θ ∈ V, 2 < θ.1 ∧ 0 < θ.2 ∧ θ.2 < pH q m θ.1 ∧
      ∀ φ, IsEvolution q m θ.1 θ.2 φ →
        MeasurableSet (persistenceSet q θ.1 φ) ∧ 0 < volume (persistenceSet q θ.1 φ)
  open_cycle_basin_region : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ V.Nonempty ∧
    ∀ θ ∈ V, 2 < θ.1 ∧ 0 < θ.2 ∧ θ.2 < pH q m θ.1 ∧
      ∀ φ, IsEvolution q m θ.1 θ.2 φ → CycleBoundsBasin q m θ.1 θ.2 φ ∧
        MeasurableSet (persistenceSet q θ.1 φ) ∧ 0 < volume (persistenceSet q θ.1 φ)
  extinction_region_open :
    IsOpen (highVaccinationRegion q m) ∧ (highVaccinationRegion q m).Nonempty
  almost_everywhere_extinction : ∀ θ : ℝ × ℝ,
    θ ∈ highVaccinationRegion q m →
    ∀ φ, IsEvolution q m θ.1 θ.2 φ →
      ∀ᵐ z ∂(volume.restrict quadrant),
        Tendsto (fun t : ℝ => (φ z t).2) atTop (𝓝 0)
  small_capacity_extinction : ∀ r p : ℝ, 0 < r → r < 1 → 0 ≤ p →
    ∀ φ, IsEvolution q m r p φ → ∀ z ∈ quadrant,
      Tendsto (fun t : ℝ => (φ z t).2) atTop (𝓝 0)

/-- **Double-zero bifurcation of the SIR model with logistic susceptibles and constant
vaccination.** For positive `A, β, m, μ, d, g`, the vaccinated field, with the absorbing
extension at `S = 0`, has the invariant region, equilibrium branches, double-zero organising
centre, saddle-node and transcritical bifurcations, Belyakov spectral transition, subcritical
Hopf bifurcation, curve ordering, persistence and extinction consequences specified by
`BifurcationDiagram`.

The parameter-plane coordinate `r = R₀` keeps `A, β, m` fixed and varies the positive removal
rate `σ + g = A β / r`; at `r = q.R₀` it recovers the prerequisite's parameters and Jacobian.
Trajectories use integral equations, allowing a corner when they reach the absorbing boundary.
The invariant region is understood inside the nonnegative quadrant. The imported classical
`SIR.IsSolution` concerns a different susceptible equation; it is not a hypothesis here.
The transcritical branch is the larger disease-free branch for `1 < r < 2` and the smaller
branch for `r > 2`. Stability exchange refers to the formal polynomial branches on both sides.
The Belyakov discriminant statement likewise includes formal branches; an interior transition
requires `0 ≤ pB < pT`. At `r > 2`, Hopf is transversal and its stable side has exact,
nonconstant periodic solutions with positive divergence integral (a transverse Floquet
multiplier greater than one), shrinking to the equilibrium as `r` increases to the Hopf point.

The optional numerical report is present exactly at `A = 1.1`, `β = 1.3`, `m = 0.35`,
and records the source DOI, those parameter values, a reported point count of thirteen,
the fitted function and `analyticallyCertified = false`. It records an external numerical
report, without raw sample data, analytic heteroclinic existence or a certified error bound.
The extinction consequence is stated on the open analytic envelope
`highVaccinationRegion = {r > 0, p > 0, p > pT or (r > 2 and p > pH) or p > pSN}`.
It contains the source's high-vaccination cells F, G and H (Sections 4.3 and 7,
Figure 5): their analytic bounds place them between H and T in the physical Hopf
domain `r > 2`, above T and below SN, or above SN. The union of these three parts is
`highVaccinationCells`, and `highVaccinationCellsInclusion` maps each point into the
stated envelope. In particular, both `1 < r < 2, pT < p < pSN` and
`r > 2, pT < p < pSN` are covered. This assertion requires no numerical location of
the heteroclinic boundary and does not identify the fitted curve with an exact boundary.
For `r < 1` extinction holds for every initial state, including at `p = 0`,
expressing the effect of small carrying capacity independently of vaccination.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "SIR model with vaccination:
bifurcation analysis", arXiv:2211.16339 (2022), Section 3, Lemma 1, Theorem A, Lemmas 3 and 8,
Sections 4.2, 4.3, 6.6 and 7, Figure 5, https://doi.org/10.48550/arXiv.2211.16339.
Published version: Qualitative Theory of Dynamical Systems 22(3) (2023), article 105,
https://doi.org/10.1007/s12346-023-00802-2. -/
theorem_wanted double_zero_bifurcation (q : Params) (m : ℝ) (hm : 0 < m) :
  BifurcationDiagram q m

end WantedExt.Biology.Epidemiology.LogisticSIRDoubleZeroBifurcationWanted
