/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

/-!
# Super-Brownian limit of long-range SIR epidemics in four or more dimensions

Statement of Theorem 1.1 of Jieliang Hong, "Rescaled SIR Epidemic Processes Converge to
Super-Brownian Motion in Four or More Dimensions" (Memoirs of the American Mathematical Society
320 (2026), https://doi.org/10.1090/memo/1629; numbering as in arXiv:2309.08926), together with
the series formula (1.5) for the constant `b_d`.

The spatial SIR epidemic runs on the range-`R` graph on `ℤ^d` (two sites adjacent when every
coordinate of their difference has absolute value at most `R`, as in
`WantedExt.Biology.RangeRSIRCriticalProbabilityWanted.rangeGraph`): we specify it, and its
rescaled empirical measure `X^N`, through the martingale problem for its generator rather than
through an explicit pathwise construction. The limit is likewise specified through its martingale
problem (continuous martingale with the stated quadratic variation, encoded as the squared
martingale minus that variation being itself a martingale), rather than through a general theory
of superprocesses, which this repository does not yet have.

Weak convergence of the rescaled empirical-measure process, in the sense of the Skorokhod space of
càdlàg paths valued in the finite measures `M_F(ℝ^d)` with the weak topology, is encoded through
the bounded-Lipschitz characterization of weak convergence (test every function of the path that
is Lipschitz, for some constant, with respect to the sup-distance over each compact time interval,
using the Lévy-Prokhorov distance `LevyProkhorov.dist` on `M_F(ℝ^d)` to compare two measures). Since
the limit `X` has continuous paths, this is equivalent to the Skorokhod topology's notion of
convergence (Billingsley, *Convergence of Probability Measures*, Ch. 3: convergence in the
Skorokhod topology to a continuous limit is equivalent to convergence in the topology of uniform
convergence on compacts), which in turn is characterized by testing against bounded
Lipschitz functionals of the uniform-on-compacts (pseudo)distance below.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology

namespace WantedExt.Biology.SuperBrownianLimitLongRangeSIRWanted

/-- The point of `EuclideanSpace ℝ (Fin d)` with every coordinate equal to `c`. -/
noncomputable def cubePt (d : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ => c)

/-- The point mass at `x`, as a finite measure. -/
noncomputable def diracFM {E : Type*} [MeasurableSpace E] (x : E) : FiniteMeasure E :=
  ⟨Measure.dirac x, inferInstance⟩

/-- The sites of the spatial epidemic: `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The range-`R` graph on `ℤ^d`: distinct sites are adjacent when every coordinate of their
difference has absolute value at most `R`. Repeats
`WantedExt.Biology.RangeRSIRCriticalProbabilityWanted.rangeGraph` locally so this module does not
depend on that one. -/
def rangeGraph (d : ℕ) (R : ℤ) : SimpleGraph (Site d) where
  Adj x y := x ≠ y ∧ ∀ i, |x i - y i| ≤ R
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, fun i => by simpa only [abs_sub_comm] using h.2 i⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

/-- The number of neighbours of any site in the range-`R` graph on `ℤ^d`: `(2R+1)^d - 1`. -/
noncomputable def rangeDegree (d : ℕ) (R : ℕ) : ℝ := (2 * (R : ℝ) + 1) ^ d - 1

/-- A site's state: susceptible (`0`), infected (`1`) or recovered (`2`). -/
abbrev SIRState := Fin 3

/-- A configuration of the spatial SIR epidemic: the state of every site. -/
abbrev SIRConfig (d : ℕ) := Site d → SIRState

open scoped Classical in
/-- The generator of the spatial SIR epidemic with infection range `R`, infection rate `β` per
neighbour pair and recovery rate `1`, applied to a function `f` of the configuration: the sum, over
currently infected sites, of the rate-`1` recovery contribution, plus the sum, over currently
infected sites and their susceptible neighbours, of the rate-`β / rangeDegree d R` infection
contribution (a uniformly chosen neighbour is infected at the overall rate `β`, so each specific
neighbour is chosen at rate `β` divided by the number of neighbours). Uses `finsum` so that it is
well-defined (and, on the relevant configurations, equal to the actual finite sum) regardless of
how many sites are not susceptible. -/
noncomputable def sirGenerator (d : ℕ) (R : ℕ) (β : ℝ) (f : SIRConfig d → ℝ) (η : SIRConfig d) :
    ℝ :=
  (∑ᶠ x : Site d, if η x = 1 then f (Function.update η x 2) - f η else 0) +
    ∑ᶠ x : Site d, if η x = 1 then
      (∑ᶠ y : Site d, if (rangeGraph d R).Adj x y ∧ η y = 0 then
        (β / rangeDegree d R) * (f (Function.update η y 1) - f η) else 0)
      else 0

/-- Rescale a site of `ℤ^d` into `ℝ^d` by `1/√N`, as the rescaled empirical measure does. -/
noncomputable def rescaleSite (d N : ℕ) (x : Site d) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => (x i : ℝ) / Real.sqrt N)

/-- The pairing of a finite measure with a test function, as a real number (the Bochner integral
of the test function against the measure). -/
noncomputable def pairing {E : Type*} [MeasurableSpace E] (μ : FiniteMeasure E) (φ : E → ℝ) : ℝ :=
  ∫ x, φ x ∂(μ : Measure E)

/-- A measure has no atoms: every singleton has measure zero. -/
def NoAtoms {E : Type*} [MeasurableSpace E] (μ : FiniteMeasure E) : Prop :=
  ∀ x : E, (μ : Measure E) {x} = 0

/-- The Lévy-Prokhorov sup-distance between two paths of finite measures over the compact time
interval `[0, T]`, as a bounded real number (the Lévy-Prokhorov distance is itself bounded by
`1`). -/
noncomputable def pathSupDist {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] (f g : ℝ → FiniteMeasure E) (T : ℝ) : ℝ :=
  ⨆ t ∈ Set.Icc (0 : ℝ) T,
    dist (LevyProkhorov.ofMeasure (f t)) (LevyProkhorov.ofMeasure (g t))

/-- A pseudodistance on paths of finite measures metrizing uniform convergence on every compact
time interval `[0, n]`, `n : ℕ`, via the usual countable combination
`∑ 2^{-(n+1)} min(1, sup-distance on [0,n])`. -/
noncomputable def pathDist {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] (f g : ℝ → FiniteMeasure E) : ℝ :=
  ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℝ) - 1) * min 1 (pathSupDist f g n)

/-- `XN` converges in law to `Xlim`, in the sense of the bounded-Lipschitz characterization of
weak convergence for the pseudodistance `pathDist`: for every real-valued functional `Φ` of a
path that is Lipschitz with some constant `K` with respect to `pathDist`, the expectations of
`Φ (XN N)` converge to the expectation of `Φ Xlim`. Since the limit `Xlim` has continuous paths,
this is equivalent to weak convergence in the Skorokhod space of càdlàg `M_F(E)`-valued paths; see
the module docstring. -/
def TendstoInLaw {E Ω Ω' : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ℕ → Measure Ω) (XN : ℕ → Ω → ℝ → FiniteMeasure E)
    (P' : Measure Ω') (Xlim : Ω' → ℝ → FiniteMeasure E) : Prop :=
  ∀ (Φ : (ℝ → FiniteMeasure E) → ℝ) (K : ℝ),
    (∀ f g, |Φ f - Φ g| ≤ K * pathDist f g) →
    Tendsto (fun N => ∫ ω, Φ (XN N ω) ∂(P N)) atTop (𝓝 (∫ ω, Φ (Xlim ω) ∂P'))

/-- A `FiniteMeasure`-valued family converges in law to the constant `x`, in the sense of the
bounded-Lipschitz characterization of weak convergence for the Lévy-Prokhorov distance: for every
real-valued `K`-Lipschitz (with respect to that distance) functional `Ψ` of a finite measure, the
expectations of `Ψ (XN N)` converge to `Ψ x`. -/
def TendstoInLawToPoint {E Ω : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (XN : ℕ → Ω → FiniteMeasure E) (x : FiniteMeasure E) : Prop :=
  ∀ (Ψ : FiniteMeasure E → ℝ) (K : ℝ),
    (∀ a b, |Ψ a - Ψ b| ≤ K * dist (LevyProkhorov.ofMeasure a) (LevyProkhorov.ofMeasure b)) →
    Tendsto (fun N => ∫ ω, Ψ (XN N ω) ∂(P N)) atTop (𝓝 (Ψ x))

/-- The random-walk hitting-probability series (1.5) defining `b_d` for `d ≥ 5`: `Y` are i.i.d.,
each equal to `0` or uniform on `[-1,1]^d` with probability `1/2` each, `V 0 = 0` and
`V (n+1) = V n + Y (n+1)`, and `W0` is uniform on `[-1,1]^d`, independent of the `Y`'s. -/
noncomputable def bdSeries (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W0 : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 : ℝ) ^ (-(d : ℝ)) *
      ∑' l : ℕ, P.real {ω | V (l + 1) ω ∈ Set.Icc (cubePt d (-1)) (cubePt d 1) \ {0}} +
    (2 : ℝ) ^ (-(d : ℝ)) *
      ∑' l : ℕ, ∑' j : ℕ,
        ((l + j).factorial : ℝ) / (2 ^ (l + j + 1) * l.factorial * j.factorial) *
          ∑' m : Fin (j + 1),
            P.real {ω | W0 ω + V (l + (m : ℕ)) ω ∈ Set.Icc (cubePt d (-1)) (cubePt d 1)}

/-- **Super-Brownian limit of long-range SIR epidemics in four or more dimensions.** Fix `d ≥ 4`
and `θ : ℝ`. For each `N`, let `R N` satisfy `(R N)^d = N log N` when `d = 4` and `(R N)^d = N`
when `d ≥ 5`, let `β N = 1 + θ/N`, and let `η N : ℝ → Ω → SIRConfig d` be the spatial SIR epidemic
on the range-`(R N)` graph with recovery rate `1` and infection rate `β N` (Definition via its
martingale problem, `hgenerator`), with no site recovered at time `0` (`hNoRecoveredAt0`) and, at
every time, finitely many sites not susceptible (`infected`/`hinfected` gives that finite set of
currently-infected sites). Let `XN N t = (1/N) ∑_{x infected at time N*t} δ_{x/√N}`, the empirical
measure of infected sites at time `N*t` rescaled into `ℝ^d` by `1/√N`.

If `XN N 0` converges in law to an atomless finite measure `X0` (`hinit`) then `XN` converges in
law (`TendstoInLaw`) to a process `X` with continuous paths, `X 0 = X0` almost surely, and, for
every `φ : ℝ^d → ℝ` that is `C^2` with `φ`, its derivative and its Laplacian all bounded, the
process `t ↦ pairing (X t) φ - pairing (X 0) φ - ∫ (σ₀²/2) (Δ φ) + θ₀ φ ∂(X s) ds` is a continuous
martingale whose square minus `γ₀ * ∫ pairing (X s) (φ^2) ds` is also a martingale, where
`γ₀ = 2`, `σ₀² = 1/3` and `θ₀ = θ - b_d`, with `b_4 = 9/(2π²)` and, for `d ≥ 5`, `b_d` given by the
series `bdSeries` above for some (equivalently, by independence and the common law, any) witnessing
i.i.d. increments `Y`, partial sums `V` and independent `W0` as in `bdSeries`. -/
theorem_wanted superBrownianLimit
    (d : ℕ) (hd : 4 ≤ d) (θ : ℝ)
    (R : ℕ → ℕ) (hR : ∀ N, 0 < N →
      ((R N : ℝ)) ^ d = if d = 4 then (N : ℝ) * Real.log N else (N : ℝ))
    {Ω Ω' ΩY : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace ΩY]
    (P : ℕ → Measure Ω) (hP : ∀ N, IsProbabilityMeasure (P N))
    (η : ℕ → ℝ → Ω → SIRConfig d) (hηmeas : ∀ N t, StronglyMeasurable (η N t))
    (infected : ℕ → ℝ → Ω → Finset (Site d))
    (hinfected : ∀ N t ω x, x ∈ infected N t ω ↔ η N t ω x = 1)
    (hNoRecoveredAt0 : ∀ N ω x, η N 0 ω x ≠ 2)
    (hgenerator : ∀ N (hN : 0 < N) (f : SIRConfig d → ℝ),
      Martingale (fun t ω => f (η N t ω) - f (η N 0 ω) -
          ∫ s in (0 : ℝ)..t, sirGenerator d (R N) (1 + θ / N) f (η N s ω))
        (Filtration.natural (η N) (hηmeas N)) (P N))
    (XN : ℕ → Ω → ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (hXN : ∀ N ω t, XN N ω t =
      ((N : ℝ≥0))⁻¹ • ∑ x ∈ infected N (N * t) ω, diracFM (rescaleSite d N x))
    (X0 : FiniteMeasure (EuclideanSpace ℝ (Fin d))) (hX0 : NoAtoms X0)
    (hinit : TendstoInLawToPoint P (fun N ω => XN N ω 0) X0)
    (bd : ℕ → ℝ) (hbd4 : bd 4 = 9 / (2 * Real.pi ^ 2))
    (Y : ℕ → ΩY → EuclideanSpace ℝ (Fin d)) (PY : Measure ΩY) [IsProbabilityMeasure PY]
    (V : ℕ → ΩY → EuclideanSpace ℝ (Fin d)) (hV0 : ∀ ω, V 0 ω = 0)
    (hVrec : ∀ n ω, V (n + 1) ω = V n ω + Y (n + 1) ω)
    (W0 : ΩY → EuclideanSpace ℝ (Fin d))
    (hYlaw : ∀ n, PY.real {ω | Y n ω = 0} = 1 / 2 ∧
      PY.real {ω | Y n ω ∈ Set.Icc (cubePt d (-1)) (cubePt d 1)} ≥ 1 / 2)
    (hYindep : iIndepFun Y PY)
    (hW0law : pdf.IsUniform W0 (Set.Icc (cubePt d (-1)) (cubePt d 1)) PY volume)
    (hW0indep : IndepFun W0 (fun ω n => Y n ω) PY)
    (hbdge5 : ∀ hd5 : 5 ≤ d, bd d = bdSeries d PY V W0) :
    ∃ (X : Ω' → ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d))) (P' : Measure Ω')
      (hXmeas : ∀ t, Measurable (X · t))
      (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω')),
      IsProbabilityMeasure P' ∧
      (∀ ω, Continuous (X ω)) ∧
      (X · 0) =ᵐ[P'] (fun _ => X0) ∧
      TendstoInLaw P XN P' X ∧
      (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 φ →
        Bornology.IsBounded (Set.range φ) →
        Bornology.IsBounded (Set.range (fderiv ℝ φ)) →
        Bornology.IsBounded (Set.range (Δ φ)) →
        Martingale
          (fun t ω => pairing (X ω t) φ - pairing (X ω 0) φ -
            ∫ s in (0 : ℝ)..t,
              pairing (X ω s) (fun x => (1 / 3 / 2) * Δ φ x + (θ - bd d) * φ x))
          ℱ P' ∧
        Martingale
          (fun t ω => (pairing (X ω t) φ - pairing (X ω 0) φ -
              ∫ s in (0 : ℝ)..t,
                pairing (X ω s) (fun x => (1 / 3 / 2) * Δ φ x + (θ - bd d) * φ x)) ^ 2 -
            2 * ∫ s in (0 : ℝ)..t, pairing (X ω s) (fun x => φ x ^ 2))
          ℱ P')

end WantedExt.Biology.SuperBrownianLimitLongRangeSIRWanted
