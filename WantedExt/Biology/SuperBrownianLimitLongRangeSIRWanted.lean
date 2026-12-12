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
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

/-!
# Super-Brownian limit of long-range SIR epidemics in four or more dimensions

Statement of Theorem 1.1 of Jieliang Hong, "Rescaled SIR Epidemic Processes Converge to
Super-Brownian Motion in Four or More Dimensions" (Memoirs of the American Mathematical Society
320 (2026), https://doi.org/10.1090/memo/1629; numbering as in arXiv:2309.08926), together with
the series formula (1.5) for the constant `b_d`.

The epidemic runs on the range-`R` graph on `ℤ^d` (two sites adjacent when every coordinate of
their difference has absolute value at most `R`, as in
`WantedExt.Biology.RangeRSIRCriticalProbabilityWanted.rangeGraph`), indexed directly by its range
`R : ℕ`, with the scaling parameter `Nr R` given by the real solution of `(1.1)` tied to `R`. Time
runs over `ℝ≥0`, as in the source's `[0, ∞)`: both martingale problems below are stated for
nonnegative time only, since a martingale indexed by all of `ℝ` and vanishing at `0` would, by the
martingale property alone, have to vanish identically. We specify the epidemic, and its rescaled
empirical measure, through the martingale problem for its generator, restricted to bounded cylinder
test functions (`IsCylinderTestFunction`), rather than through an explicit pathwise construction,
and require its paths to be piecewise constant with finitely many jumps on every bounded time
interval (`hcadlag`), which is what "càdlàg" means for a process valued in a discrete space. The
limit is likewise specified through its own martingale problem (a continuous martingale with the
stated quadratic variation, encoded as the squared martingale minus that variation being itself a
martingale), rather than through a general theory of superprocesses, which this repository does
not yet have.

Weak convergence of the rescaled empirical-measure process, in the sense of the Skorokhod space of
càdlàg paths valued in the finite measures `M_F(ℝ^d)` with the weak topology, is encoded through
the bounded-Lipschitz characterization of weak convergence (test every bounded, measurable,
real-valued functional of the path that is Lipschitz, for some constant, with respect to the
pseudodistance `pathDist` metrizing uniform convergence on each compact time interval, itself built
from the Lévy-Prokhorov distance on `M_F(ℝ^d)`). Since the limit `X` has continuous paths, this is
equivalent to the Skorokhod topology's own notion of convergence (Billingsley, *Convergence of
Probability Measures*, Ch. 3: convergence in the Skorokhod topology to a continuous limit is
equivalent to convergence in the topology of uniform convergence on compacts, which the
bounded-Lipschitz functionals of `pathDist` test). The initial condition is the plain convergence,
in the existing weak topology on `M_F(ℝ^d)`, of the deterministic initial empirical measures.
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

/-- A bounded cylinder test function: a real-valued function of a configuration that is bounded
and depends only on the states of a finite set of sites. The martingale problem for a jump process
on a discrete space is stated for functions of this class. -/
def IsCylinderTestFunction {d : ℕ} (f : SIRConfig d → ℝ) : Prop :=
  (∃ C, ∀ η, |f η| ≤ C) ∧
    ∃ S : Finset (Site d), ∀ η₁ η₂ : SIRConfig d, (∀ x ∈ S, η₁ x = η₂ x) → f η₁ = f η₂

open scoped Classical in
/-- The generator of the spatial SIR epidemic with infection range `R`, infection rate `β` per
neighbour pair and recovery rate `1`, applied to a function `f` of the configuration: the sum, over
currently infected sites, of the rate-`1` recovery contribution, plus the sum, over currently
infected sites and their susceptible neighbours, of the rate-`β / rangeDegree d R` infection
contribution (a uniformly chosen neighbour is infected at the overall rate `β`, so each specific
neighbour is chosen at rate `β` divided by the number of neighbours). Uses `finsum` so that it is
well-defined (and, on the relevant configurations, equal to the actual finite sum) regardless of
how many sites are not susceptible; on a cylinder test function and a configuration with finitely
many non-susceptible sites, only finitely many terms are nonzero. -/
noncomputable def sirGenerator (d : ℕ) (R : ℕ) (β : ℝ) (f : SIRConfig d → ℝ) (η : SIRConfig d) :
    ℝ :=
  (∑ᶠ x : Site d, if η x = 1 then f (Function.update η x 2) - f η else 0) +
    ∑ᶠ x : Site d, if η x = 1 then
      (∑ᶠ y : Site d, if (rangeGraph d R).Adj x y ∧ η y = 0 then
        (β / rangeDegree d R) * (f (Function.update η y 1) - f η) else 0)
      else 0

/-- Rescale a site of `ℤ^d` into `ℝ^d` by `1/(R√Nr)`: the epidemic lives on `ℤ^d/R`, and the
empirical measure further rescales that space by `1/√Nr`. -/
noncomputable def rescaleSite (d R : ℕ) (Nr : ℝ) (x : Site d) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => (x i : ℝ) / (R * Real.sqrt Nr))

/-- The pairing of a finite measure with a test function, as a real number (the Bochner integral
of the test function against the measure). -/
noncomputable def pairing {E : Type*} [MeasurableSpace E] (μ : FiniteMeasure E) (φ : E → ℝ) : ℝ :=
  ∫ x, φ x ∂(μ : Measure E)

/-- A measure has no atoms: every singleton has measure zero. -/
def NoAtoms {E : Type*} [MeasurableSpace E] (μ : FiniteMeasure E) : Prop :=
  ∀ x : E, (μ : Measure E) {x} = 0

/-- The Lévy-Prokhorov sup-distance between two paths of finite measures over the compact time
interval `[0, T]`, as a real number in `[0, 1]` (each term is clamped to `1` before the
supremum, so the value is well-defined and bounded even though the Lévy-Prokhorov distance itself
is only bounded by the larger of the two measures' total masses). -/
noncomputable def pathSupDist {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] (f g : ℝ≥0 → FiniteMeasure E) (T : ℝ≥0) : ℝ :=
  ⨆ t ∈ Set.Icc (0 : ℝ≥0) T,
    min 1 (dist (LevyProkhorov.ofMeasure (f t)) (LevyProkhorov.ofMeasure (g t)))

/-- A pseudodistance on paths of finite measures metrizing uniform convergence on every compact
time interval `[0, n]`, `n : ℕ`, via the usual countable combination
`∑ 2^{-(n+1)} min(1, sup-distance on [0,n])`. -/
noncomputable def pathDist {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] (f g : ℝ≥0 → FiniteMeasure E) : ℝ :=
  ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℝ) - 1) * min 1 (pathSupDist f g (n : ℝ≥0))

/-- `XN` converges in law to `Xlim`, in the sense of the bounded-Lipschitz characterization of
weak convergence for the pseudodistance `pathDist`: for every bounded, measurable (for the
product σ-algebra of evaluations), real-valued functional `Φ` of a path that is Lipschitz with
some constant `K` with respect to `pathDist`, the expectations of `Φ (XN n)` converge to the
expectation of `Φ Xlim`. Since the limit `Xlim` has continuous paths, this is equivalent to weak
convergence in the Skorokhod space of càdlàg `M_F(E)`-valued paths; see the module docstring. -/
def TendstoInLaw {E Ω Ω' : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ℕ → Measure Ω) (XN : ℕ → Ω → ℝ≥0 → FiniteMeasure E)
    (P' : Measure Ω') (Xlim : Ω' → ℝ≥0 → FiniteMeasure E) : Prop :=
  ∀ (Φ : (ℝ≥0 → FiniteMeasure E) → ℝ) (C K : ℝ), Measurable Φ →
    (∀ f, |Φ f| ≤ C) → (∀ f g, |Φ f - Φ g| ≤ K * pathDist f g) →
    Tendsto (fun n => ∫ ω, Φ (XN n ω) ∂(P n)) atTop (𝓝 (∫ ω, Φ (Xlim ω) ∂P'))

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
          ∑ m ∈ Finset.range (j + 1),
            P.real {ω | W0 ω + V (l + m) ω ∈ Set.Icc (cubePt d (-1)) (cubePt d 1)}

/-- **Super-Brownian limit of long-range SIR epidemics in four or more dimensions.** Fix `d ≥ 4`
and `θ : ℝ`. The epidemic is indexed directly by its range `R : ℕ`; `Nr R` is the positive real
scaling parameter solving `(R)^d = Nr R * log (Nr R)` when `d = 4` and `(R)^d = Nr R` when `d ≥ 5`
(for `R > 0`), and `β R = 1 + θ/(Nr R)`. Time runs over `ℝ≥0`. `η R : ℝ≥0 → Ω → SIRConfig d` is
the spatial SIR epidemic on the range-`R` graph with recovery rate `1` and infection rate `β R`:
its martingale problem holds for every bounded cylinder test function (`hgenerator`), its paths
are piecewise constant with finitely many jumps on every bounded interval (`hcadlag`), no site is
recovered at time `0` (`hNoRecoveredAt0`), and at every time, `infected`/`hinfected` gives the
finite set of currently infected sites. `XN R t = (1/Nr R) ∑_{x infected at time (Nr R)·t}
δ_{x/(R√(Nr R))}` is the empirical measure of infected sites at time `(Nr R)·t`, rescaled into
`ℝ^d` by `1/(R√(Nr R))`. The epidemic starts, for every `R`, from the deterministic configuration
`η0 R` (`hη0`/`infected0`/`hinfected0`).

If the deterministic initial empirical measures converge to an atomless finite measure `X0`
(`hinit`) then `XN` converges in law (`TendstoInLaw`) to a process `X` with continuous paths,
`X 0 = X0` almost surely, and, for every `φ : ℝ^d → ℝ` that is `C^2` with `φ`, its derivative and
its second derivative all bounded (so that `φ ∈ C_b^2`), the process
`t ↦ pairing (X t) φ - pairing (X 0) φ - ∫₀ᵗ (σ₀²/2) (Δ φ) + θ₀ φ ∂(X s) ds` is a continuous
martingale, for `t ≥ 0`, whose square minus `γ₀ * ∫₀ᵗ pairing (X s) (φ^2) ds` is also a martingale,
where `γ₀ = 2`, `σ₀² = 1/3` and `θ₀ = θ - b_d`, with `b_4 = 9/(2π²)` and, for `d ≥ 5`, `b_d` given
by the series `bdSeries` above for some (equivalently, by independence and the common law, any)
witnessing i.i.d. increments `Y`, partial sums `V` and independent `W0` as in `bdSeries`. -/
theorem_wanted superBrownianLimit
    (d : ℕ) (hd : 4 ≤ d) (θ : ℝ)
    (Nr : ℕ → ℝ) (hNr : ∀ R, 0 < R →
      0 < Nr R ∧ (R : ℝ) ^ d = if d = 4 then Nr R * Real.log (Nr R) else Nr R)
    {Ω ΩY : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩY]
    (P : ℕ → Measure Ω) (hP : ∀ R, IsProbabilityMeasure (P R))
    (η : ℕ → ℝ≥0 → Ω → SIRConfig d) (hηmeas : ∀ R t, StronglyMeasurable (η R t))
    (hcadlag : ∀ R ω, ∃ jumps : ℕ → ℝ≥0, Monotone jumps ∧ jumps 0 = 0 ∧
      Tendsto jumps atTop atTop ∧
      ∀ k t, t ∈ Set.Ico (jumps k) (jumps (k + 1)) → η R t ω = η R (jumps k) ω)
    (infected : ℕ → ℝ≥0 → Ω → Finset (Site d))
    (hinfected : ∀ R t ω x, x ∈ infected R t ω ↔ η R t ω x = 1)
    (hNoRecoveredAt0 : ∀ R ω x, η R 0 ω x ≠ 2)
    (hgenerator : ∀ R (hR : 0 < R) (f : SIRConfig d → ℝ), IsCylinderTestFunction f →
      Martingale (fun (t : ℝ≥0) ω => f (η R t ω) - f (η R 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ), sirGenerator d R (1 + θ / Nr R) f (η R s.toNNReal ω))
        (Filtration.natural (η R) (hηmeas R)) (P R))
    (XN : ℕ → Ω → ℝ≥0 → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (hXN : ∀ R ω (t : ℝ≥0), XN R ω t =
      (Real.toNNReal (Nr R))⁻¹ •
        ∑ x ∈ infected R (Real.toNNReal (Nr R * (t : ℝ))) ω, diracFM (rescaleSite d R (Nr R) x))
    (η0 : ℕ → SIRConfig d) (hη0 : ∀ R ω, η R 0 ω = η0 R)
    (infected0 : ℕ → Finset (Site d)) (hinfected0 : ∀ R x, x ∈ infected0 R ↔ η0 R x = 1)
    (X0 : FiniteMeasure (EuclideanSpace ℝ (Fin d))) (hX0 : NoAtoms X0)
    (hinit : Tendsto (fun R =>
        (Real.toNNReal (Nr R))⁻¹ • ∑ x ∈ infected0 R, diracFM (rescaleSite d R (Nr R) x))
      atTop (𝓝 X0))
    (bd : ℕ → ℝ) (hbd4 : bd 4 = 9 / (2 * Real.pi ^ 2))
    (Y : ℕ → ΩY → EuclideanSpace ℝ (Fin d)) (PY : Measure ΩY) [IsProbabilityMeasure PY]
    (hYmeas : ∀ n, Measurable (Y n))
    (hYlaw : ∀ n, PY.map (Y n) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) +
        (2⁻¹ : ℝ≥0∞) • ProbabilityTheory.cond volume (Set.Icc (cubePt d (-1)) (cubePt d 1)))
    (hYindep : iIndepFun Y PY)
    (V : ℕ → ΩY → EuclideanSpace ℝ (Fin d)) (hV0 : ∀ ω, V 0 ω = 0)
    (hVrec : ∀ n ω, V (n + 1) ω = V n ω + Y (n + 1) ω)
    (W0 : ΩY → EuclideanSpace ℝ (Fin d))
    (hW0law : pdf.IsUniform W0 (Set.Icc (cubePt d (-1)) (cubePt d 1)) PY volume)
    (hW0indep : IndepFun W0 (fun ω n => Y n ω) PY)
    (hbdge5 : 5 ≤ d → bd d = bdSeries d PY V W0) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω')
      (X : Ω' → ℝ≥0 → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
      (hXmeas : ∀ t : ℝ≥0, Measurable (X · t)) (ℱ : Filtration ℝ≥0 mΩ'),
      IsProbabilityMeasure P' ∧
      (∀ ω, Continuous (X ω)) ∧
      (X · 0) =ᵐ[P'] (fun _ => X0) ∧
      TendstoInLaw P XN P' X ∧
      (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 φ →
        Bornology.IsBounded (Set.range φ) →
        Bornology.IsBounded (Set.range (fderiv ℝ φ)) →
        Bornology.IsBounded (Set.range (iteratedFDeriv ℝ 2 φ)) →
        Martingale
          (fun (t : ℝ≥0) ω => pairing (X ω t) φ - pairing (X ω 0) φ -
            ∫ s in (0 : ℝ)..(t : ℝ),
              pairing (X ω s.toNNReal) (fun x => (1 / 3 / 2) * Δ φ x + (θ - bd d) * φ x))
          ℱ P' ∧
        Martingale
          (fun (t : ℝ≥0) ω => (pairing (X ω t) φ - pairing (X ω 0) φ -
              ∫ s in (0 : ℝ)..(t : ℝ),
                pairing (X ω s.toNNReal) (fun x => (1 / 3 / 2) * Δ φ x + (θ - bd d) * φ x)) ^ 2 -
            2 * ∫ s in (0 : ℝ)..(t : ℝ), pairing (X ω s.toNNReal) (fun x => φ x ^ 2))
          ℱ P')

end WantedExt.Biology.SuperBrownianLimitLongRangeSIRWanted
