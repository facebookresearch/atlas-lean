/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GammaMoments
public import MathlibExt.Probability.Process.PoissonProcess
public import Domains.Biology.PopulationGenetics.Linkage
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace WantedExt.Biology.GammaChiasmaWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- A chromatid is its homolog label followed by its sister label. -/
abbrev Chromatid := Bool × Bool

/-- Coordinates for the origin-containing gap, its uniform fractional position, the two
outward gap sequences, the chiasma choices, and independent bivalent segregations. -/
abbrev Sample := ℝ × ℝ × ((Bool × ℕ) → ℝ) ×
  ((Bool × ℕ) → Chromatid) × (ℕ → Chromatid)

/-- Independent coordinates. For positive shape `v` and rate `r`, the gap containing a
stationary origin has the length-biased law `Gamma(v + 1, r)`; the origin is uniform in it.
Ordinary gaps have law `Gamma(v, r)`. Each chiasma chooses one sister from each homolog
uniformly; each bivalent independently segregates one of its four chromatids. -/
noncomputable def modelMeasure (v r : ℝ) : Measure Sample :=
  (gammaMeasure (v + 1) r).prod
    ((volume.restrict (Icc (0 : ℝ) 1)).prod
      ((Measure.infinitePi fun _ : Bool × ℕ => gammaMeasure v r).prod
        ((Measure.infinitePi fun _ : Bool × ℕ => uniformOn (univ : Set Chromatid)).prod
          (Measure.infinitePi fun _ : ℕ => uniformOn (univ : Set Chromatid)))))

def gap (side : Bool) (n : ℕ) (ω : Sample) : ℝ := ω.2.2.1 (side, n)

def chiasmaChoice (i : Bool × ℕ) (ω : Sample) : Chromatid := ω.2.2.2.1 i

def segregation (b : ℕ) (ω : Sample) : Chromatid := ω.2.2.2.2 b

/-- The stationary renewal epochs on both sides of the origin. The gap straddling zero
is length-biased, whereas all subsequent inter-chiasma gaps have the ordinary gamma law. -/
noncomputable def epoch (side : Bool) (n : ℕ) (ω : Sample) : ℝ :=
  if side then (1 - ω.2.1) * ω.1 + PoissonProcess.arrivalTime (gap side) n ω
  else -ω.2.1 * ω.1 - PoissonProcess.arrivalTime (gap side) n ω

/-- Chiasma indices in a chromosome window `(a, a + ℓ]`, with lengths in Morgans.
`ncard` is zero on infinite sets; finiteness is a conclusion of the wanted statement. -/
def windowIndices (a : ℝ) (ℓ : ℝ≥0) (ω : Sample) : Set (Bool × ℕ) :=
  {i | a < epoch i.1 i.2 ω ∧ epoch i.1 i.2 ω ≤ a + ℓ}

noncomputable def windowCount (a : ℝ) (ℓ : ℝ≥0) (ω : Sample) : ℕ :=
  (windowIndices a ℓ ω).ncard

noncomputable def chiasmaCount (t : ℝ≥0) (ω : Sample) : ℕ := windowCount 0 t ω

/-- Participation of a fixed chromatid in the `n`-th chiasma to the right of zero. -/
def participates (c : Chromatid) (n : ℕ) (ω : Sample) : Bool :=
  decide ((if c.1 then (chiasmaChoice (true, n) ω).2
    else (chiasmaChoice (true, n) ω).1) = c.2)

noncomputable def crossoverCount (c : Chromatid) : ℝ≥0 → Sample → ℕ :=
  PoissonProcess.thinning chiasmaCount (participates c)

noncomputable def segregatedCount (t : ℝ≥0) (ω : Sample) : ℕ :=
  crossoverCount (segregation 0 ω) t ω

/-- Standard deviation divided by the mean of an inter-chiasma gap. -/
noncomputable def gapCV (v r : ℝ) : ℝ :=
  Real.sqrt (variance id (gammaMeasure v r)) / (∫ x, x ∂gammaMeasure v r)

/-- The obligate variant anchors a uniform first chiasma inside the chromosome and
runs independent ordinary gamma renewals outward. The anchor occurs only once. -/
noncomputable def obligateIndices (ℓ : ℝ≥0) (ω : Sample) : Set (Option (Bool × ℕ)) :=
  {i | match i with
    | none => True
    | some (side, n) =>
      let x := if side then (ℓ : ℝ) * ω.2.1 +
          PoissonProcess.arrivalTime (gap side) (n + 1) ω
        else (ℓ : ℝ) * ω.2.1 - PoissonProcess.arrivalTime (gap side) (n + 1) ω
      0 < x ∧ x < ℓ}

noncomputable def obligateCount (ℓ : ℝ≥0) (ω : Sample) : ℕ :=
  (obligateIndices ℓ ω).ncard

/-- Simulated count mean on a 100 cM (one Morgan) bivalent. -/
noncomputable def obligateMean (v r : ℝ) : ℝ :=
  ∫ ω, (obligateCount 1 ω : ℝ) ∂modelMeasure v r

noncomputable def obligateSD (v r : ℝ) : ℝ :=
  Real.sqrt (variance (fun ω => (obligateCount 1 ω : ℝ)) (modelMeasure v r))

/-- Simulation discrepancy targeting two chiasmata on a one-Morgan bivalent. -/
noncomputable def calibrationDiscrepancy (u δ : ℝ) : ℝ :=
  (2 - u) ^ 2 / ((0.05 : ℝ) ^ 2 + δ ^ 2)

noncomputable def calibrationLikelihood (u δ : ℝ) : ℝ :=
  Real.exp (-calibrationDiscrepancy u δ)

/-- **Gamma chiasma model, Morgan calibration, and no-interference limit.**
For every real shape `v ≥ 1`, ordinary gaps have shape `v` and scale `1 / (2v)`.
The independent product construction uses the length-biased origin-containing gap and a
uniform origin within it to realize stationarity, rather than starting an ordinary renewal
at the chromosome boundary. Its finite window counts have intensity two per Morgan.
Independent uniform chromatid choices give half-thinning, intensity one and expected
crossover count equal to map length, also for the independently segregated chromatid.
Gap mean, variance and coefficient of variation are `1/2`, `1/(4v)` and `v^(-1/2)`.
At shape one, chiasmata and crossovers are Poisson of rates two and one; odd crossover
counts give Haldane's recombination fraction. The obligate uniform-anchor variant has
at least one point and changes the count law: at shape one and rate two its one-Morgan
mean is three, so its parameters require simulation calibration. The discrepancy and
pseudo-likelihood use simulated mean `u` and standard deviation `δ`, without assuming
that the obligate mean already equals two.

Source: W. Wong, E. A. Wenger, D. L. Hartl and D. F. Wirth, "Modeling the genetic relatedness
of Plasmodium falciparum parasites following meiotic recombination and cotransmission",
PLoS Computational Biology 14 (2018), e1005923, https://doi.org/10.1371/journal.pcbi.1005923,
Methods, "Simulating meiosis and recombination" and "Model selection: Non-obligate vs
obligate chiasma model". Stationary calibration, thinning and the Haldane connection are
the derived consequences stated here. -/
theorem_wanted gamma_chiasma_calibration (v : ℝ) (hv : 1 ≤ v) :
    let P := modelMeasure v (2 * v)
    IsProbabilityMeasure P ∧
    (∀ i : Bool × ℕ, HasLaw (gap i.1 i.2) (gammaMeasure v (2 * v)) P) ∧
    iIndepFun (fun i : Bool × ℕ => gap i.1 i.2) P ∧
    (∀ a : ℝ, ∀ ℓ : ℝ≥0, Measurable (windowCount a ℓ) ∧
      (∀ᵐ ω ∂P, (windowIndices a ℓ ω).Finite) ∧
      Integrable (fun ω => (windowCount a ℓ ω : ℝ)) P ∧
      (∫ ω, (windowCount a ℓ ω : ℝ) ∂P) = 2 * ℓ) ∧
    (∀ a : ℝ, ∀ n : ℕ, ∀ s : Fin n → ℝ, ∀ ℓ : Fin n → ℝ≥0,
      P.map (fun ω i => windowCount (a + s i) (ℓ i) ω) =
        P.map (fun ω i => windowCount (s i) (ℓ i) ω)) ∧
    (∀ᵐ ω ∂P, Monotone fun t => chiasmaCount t ω) ∧
    (∀ i : Bool × ℕ, HasLaw (chiasmaChoice i) (uniformOn univ) P) ∧
    iIndepFun chiasmaChoice P ∧
    (∀ b : ℕ, HasLaw (segregation b) (uniformOn univ) P) ∧
    iIndepFun segregation P ∧
    IndepFun (fun ω b => segregation b ω)
      (fun ω => (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1)) P ∧
    (∀ c : Chromatid,
      (∀ n : ℕ, Measurable (participates c n) ∧ P {ω | participates c n ω} = 1 / 2) ∧
      iIndepFun (participates c) P ∧
      IndepFun (fun ω t => chiasmaCount t ω) (fun ω n => participates c n ω) P ∧
      (∀ ℓ : ℝ≥0, Measurable (crossoverCount c ℓ) ∧
        Integrable (fun ω => (crossoverCount c ℓ ω : ℝ)) P ∧
        (∫ ω, (crossoverCount c ℓ ω : ℝ) ∂P) = ℓ)) ∧
    (∀ ℓ : ℝ≥0, Integrable (fun ω => (segregatedCount ℓ ω : ℝ)) P ∧
      (∫ ω, (segregatedCount ℓ ω : ℝ) ∂P) = ℓ) ∧
    (∫ x, x ∂gammaMeasure v (2 * v)) = 1 / 2 ∧
    variance id (gammaMeasure v (2 * v)) = 1 / (4 * v) ∧
    gapCV v (2 * v) = v ^ (-(1 / 2 : ℝ)) ∧
    (1 < v → gapCV v (2 * v) < gapCV 1 2) ∧
    (v = 1 → gammaMeasure v (2 * v) = expMeasure 2 ∧
      IsPoissonProcess chiasmaCount 2 P ∧
      (∀ c : Chromatid, IsPoissonProcess (crossoverCount c) 1 P ∧
        ∀ s d : ℝ≥0,
          HasLaw (fun ω => crossoverCount c (s + d) ω - crossoverCount c s ω)
            (poissonMeasure d) P ∧
          P.real {ω | Odd (crossoverCount c (s + d) ω - crossoverCount c s ω)} =
            MathlibExt.Biology.PopulationGenetics.Linkage.haldane d ∧
          P.real {ω | Odd (crossoverCount c (s + d) ω - crossoverCount c s ω)} =
            (1 - Real.exp (-2 * (d : ℝ))) / 2) ∧
      IsPoissonProcess segregatedCount 1 P) ∧
    (∀ r : ℝ, 0 < r → ∀ ℓ : ℝ≥0, 0 < ℓ →
      ∀ᵐ ω ∂modelMeasure v r, (obligateIndices ℓ ω).Finite ∧ 1 ≤ obligateCount ℓ ω) ∧
    obligateMean 1 2 = 3 ∧
    (∀ u δ : ℝ, 0 < calibrationLikelihood u δ ∧ calibrationLikelihood u δ ≤ 1 ∧
      (calibrationLikelihood u δ = 1 ↔ u = 2))

end WantedExt.Biology.GammaChiasmaWanted
