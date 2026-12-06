/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Poisson snapshots of birth–diffusion–death particles

The population is constructed from independent clocks and diffusion paths before its law
and absorbing stationary intensity are stated.
-/

@[expose] public section

namespace WantedExt.Biology.PoissonSnapshotWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.FokkerPlanck
open scoped NNReal ENNReal BigOperators Topology

/-- Spatial coordinates, with Lebesgue volume. -/
abbrev Space (d : ℕ) := Fin d → ℝ

/-- Independent birth clocks, initial positions, diffusion seeds, and degradation clocks. -/
abbrev Noise (d : ℕ) (S : Type*) :=
  (ℕ → ℝ) × (ℕ → Space d) × (ℕ → S) × (ℕ → ℝ)

/-- All clocks have unit exponential law; division by the respective rate rescales them.
The product supplies independence both between particles and between the four noise families. -/
noncomputable def noiseLaw {d : ℕ} {S : Type*} [MeasurableSpace S]
    (source : Measure (Space d)) [IsProbabilityMeasure source]
    (Q : Measure S) [IsProbabilityMeasure Q] : Measure (Noise d S) := by
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  exact (Measure.infinitePi fun _ : ℕ => expMeasure 1).prod
    ((Measure.infinitePi fun _ : ℕ => source).prod
      ((Measure.infinitePi fun _ : ℕ => Q).prod
        (Measure.infinitePi fun _ : ℕ => expMeasure 1)))

/-- The age of particle `i` at time zero; its birth time is the negative of this value.
For a positive birth rate these are the ordered points of the negative-half-line Poisson process. -/
noncomputable def age {d : ℕ} {S : Type*} (birthRate : ℝ≥0) (ω : Noise d S) (i : ℕ) : ℝ :=
  PoissonProcess.arrivalTime (fun k (_ : Unit) => ω.1 k / birthRate) (i + 1) ()

/-- The degradation lifetime, with infinite lifetime when the degradation rate is zero. -/
noncomputable def lifetime {d : ℕ} {S : Type*} (μ : ℝ≥0)
    (ω : Noise d S) (i : ℕ) : ℝ≥0∞ :=
  if μ = 0 then ∞ else ENNReal.ofReal (ω.2.2.2 i / μ)

/-- First exit, measured from birth. An absent exit has value infinity. -/
noncomputable def exitTime {d : ℕ} (Ω : Set (Space d))
    (path : ℝ≥0 → Space d) : ℝ≥0∞ :=
  hittingAfter (fun t (_ : Unit) => path t) Ωᶜ 0 ()

/-- The actual snapshot count. The extended sum retains infinity on an infinite population.
The first-exit comparison permanently removes a particle even if its path later re-enters. -/
noncomputable def snapshotCount {d : ℕ} {S : Type*} (Ω A : Set (Space d))
    (birthRate μ : ℝ≥0) (X : Space d → ℝ≥0 → S → Space d) (ω : Noise d S) : ℝ≥0∞ := by
  classical
  exact ∑' i : ℕ,
    if ENNReal.ofReal (age birthRate ω i) < lifetime μ ω i ∧
        ENNReal.ofReal (age birthRate ω i) <
          exitTime Ω (fun t => X (ω.2.1 i) t (ω.2.2.1 i)) ∧
        X (ω.2.1 i) (age birthRate ω i).toNNReal (ω.2.2.1 i) ∈ A
    then 1 else 0

/-- A weak SDE realization, for every starting point. Brownian coordinates are independent;
their vector increments are independent of the filtration's past, and the solution is
progressive. The drift integral is required to exist, so its totalized value cannot hide
divergence. The filtered realization permits weak solutions. -/
def IsDiffusion {d : ℕ} {S : Type*} [mS : MeasurableSpace S]
    (Q : Measure S) (F : Filtration ℝ≥0 mS) (α : Space d → Space d)
    (B : ℝ≥0 → S → Space d) (X : Space d → ℝ≥0 → S → Space d) : Prop :=
  Measurable α ∧
  Measurable (fun p : Space d × ℝ≥0 × S => X p.1 p.2.1 p.2.2) ∧
  (∀ j : Fin d, IsBrownianReal (fun t ω => B t ω j) Q) ∧
  iIndepFun (fun j : Fin d => fun ω t => B t ω j) Q ∧
  Adapted F B ∧
  (∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) Q) ∧
  (∀ x, IsProgressive F (X x)) ∧
  ∀ x, ∀ᵐ ω ∂Q, Continuous (fun t => X x t ω) ∧
    ∀ t : ℝ≥0,
      IntervalIntegrable (fun s : ℝ => α (X x s.toNNReal ω)) volume 0 t ∧
      X x t ω = x + (∫ s in (0 : ℝ)..t, α (X x s.toNNReal ω)) +
        Real.sqrt 2 • B t ω

/-- Probabilistic boundary regularity: the diffusion started at a boundary point visits
the complement at arbitrarily small strictly positive times, almost surely. -/
def HasRegularBoundary {d : ℕ} {S : Type*} [MeasurableSpace S]
    (Ω : Set (Space d)) (Q : Measure S) (X : Space d → ℝ≥0 → S → Space d) : Prop :=
  ∀ x ∈ frontier Ω, ∀ᵐ ω ∂Q, ∀ ε : ℝ≥0, 0 < ε →
    ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ X x t ω ∉ Ω

/-- The source is a normalized density, or the paper's one-dimensional point source
in an interval with zero drift. -/
def IsSource {d : ℕ} (Ω : Set (Space d)) (α : Space d → Space d)
    (source : Measure (Space d)) : Prop :=
  (∃ f : Space d → ℝ, Measurable f ∧ (∀ x ∈ Ω, 0 ≤ f x) ∧
    IntegrableOn f Ω ∧ (∫ x in Ω, f x) = 1 ∧
    source = (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (f x))) ∨
  (∃ (hd : d = 1) (L z : ℝ),
    let j : Fin d := ⟨0, hd.symm ▸ Nat.zero_lt_one⟩
    0 < L ∧ z ∈ Ioo 0 L ∧ Ω = {x | x j ∈ Ioo 0 L} ∧
      (∀ x ∈ Ω, α x = 0) ∧ source = Measure.dirac (fun _ : Fin d => z))

/-- The absorbing adjoint equation in transposition form. Testing against compactly
supported `C²` functions that vanish on the boundary encodes the homogeneous Dirichlet
condition, without imposing classical differentiability on the source or intensity.
For a source density `f`, the right side is `-birthRate * ∫ x in Ω, f x * h x`.
For a Dirac source at `z`, it is `-birthRate * h z`. Here `divergence (grad h)` is the Laplacian. -/
def IsDirichletIntensity {d : ℕ} (Ω : Set (Space d)) (birthRate μ : ℝ≥0)
    (α : Space d → Space d) (source : Measure (Space d)) (u : Space d → ℝ) : Prop :=
  Measurable u ∧ (∀ x, 0 ≤ u x) ∧ IntegrableOn u Ω ∧
  (∀ x ∈ frontier Ω, u x = 0) ∧
  ∀ h : Space d → ℝ, ContDiff ℝ 2 h → HasCompactSupport h →
    (∀ x ∈ frontier Ω, h x = 0) →
    IntegrableOn (fun x => u x *
      (fderiv ℝ h x (α x) + divergence (grad h) x - μ * h x)) Ω ∧
    (∫ x in Ω, u x *
      (fderiv ℝ h x (α x) + divergence (grad h) x - μ * h x)) =
        -(birthRate : ℝ) * ∫ x, h x ∂source

/-- **Poisson snapshot theorem for birth–diffusion–death particles.** Exponential birth
gaps give stationary rate-`birthRate` births on the negative half-line. Initial positions have
the probability law `source`, independently of the independent SDE realizations and
rate-`μ` degradation clocks. Particles are permanently removed at their first exit.
In a positive-dimensional open domain with compact closure and diffusion-regular boundary,
the time-zero population is almost surely finite and its counts in every finite disjoint
Borel family are independent Poisson variables with parameters `∫ x in A, u x`.
The intensity solves `-div (α u) + Δ u - μ u = -birthRate source` with absorbing boundary
conditions, in the transposition sense `IsDirichletIntensity`. This weak formulation
avoids adding smoothness assumptions absent from the source. Counts are embedded in
`ℝ≥0∞`, so an infinite population cannot be represented as zero.

The density-source statement uses the first alternative of `IsSource`, with
`source = (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (f x))`, for a
measurable nonnegative density `f` of integral one. The second alternative covers only
the paper's one-dimensional Dirac-source specialization. In dimension one, for
`Ω = (0,L)`, zero drift, and `source = δ_z`, the displayed hyperbolic intensity holds
when `μ > 0`; the general result includes `μ = 0`.

Sources: C. E. Miles, S. A. McKinley, F. Ding and R. B. Lehoucq,
"Inferring stochastic rates from heterogeneous snapshots of particle positions",
arXiv:2311.04880, Sections 2.2 (Theorem 2.1 and Remark 2.2), 3 (equations (9)–(10)),
and 4.1, https://doi.org/10.48550/arXiv.2311.04880.
Published in Bulletin of Mathematical Biology 86 (2024), 74,
https://doi.org/10.1007/s11538-024-01301-4. -/
theorem_wanted poisson_snapshot {d : ℕ} (hdim : 0 < d)
    {S : Type*} [mS : MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 mS) (Ω : Set (Space d)) (hopen : IsOpen Ω)
    (hcompact : IsCompact (closure Ω)) (birthRate μ : ℝ≥0) (hbirthRate : 0 < birthRate)
    (source : Measure (Space d)) [IsProbabilityMeasure source]
    (hsource : source Ωᶜ = 0) (α : Space d → Space d)
    (hsourceForm : IsSource Ω α source)
    (B : ℝ≥0 → S → Space d) (X : Space d → ℝ≥0 → S → Space d)
    (hdiffusion : IsDiffusion Q F α B X) (hregular : HasRegularBoundary Ω Q X) :
    (∀ᵐ ω ∂noiseLaw source Q, snapshotCount Ω Ω birthRate μ X ω < ∞) ∧
    ∃ u : Space d → ℝ, IsDirichletIntensity Ω birthRate μ α source u ∧
      (∀ (K : ℕ) (A : Fin K → Set (Space d)),
        (∀ k, MeasurableSet (A k) ∧ A k ⊆ Ω) →
        Pairwise (fun j k => Disjoint (A j) (A k)) →
        iIndepFun (fun k => snapshotCount Ω (A k) birthRate μ X) (noiseLaw source Q) ∧
        ∀ k, HasLaw (snapshotCount Ω (A k) birthRate μ X)
          (Measure.map (fun n : ℕ => (n : ℝ≥0∞))
            (poissonMeasure (Real.toNNReal (∫ x in A k, u x)))) (noiseLaw source Q)) ∧
      (∀ (hd : d = 1) (L z : ℝ), 0 < L → z ∈ Ioo 0 L → 0 < μ →
        let j : Fin d := ⟨0, hd.symm ▸ Nat.zero_lt_one⟩
        Ω = {x | x j ∈ Ioo 0 L} → (∀ x ∈ Ω, α x = 0) →
        source = Measure.dirac (fun _ : Fin d => z) →
        ∀ x ∈ Ω, u x = (birthRate : ℝ) / Real.sqrt μ *
          (Real.sinh (Real.sqrt μ * min (x j) z) *
            Real.sinh (Real.sqrt μ * (L - max (x j) z))) /
          Real.sinh (Real.sqrt μ * L))

end WantedExt.Biology.PoissonSnapshotWanted
