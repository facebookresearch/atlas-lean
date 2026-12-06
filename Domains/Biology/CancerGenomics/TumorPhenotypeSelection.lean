/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Phenotype-structured model of oxygen- and lactate-driven selection

The fields are a tumour cell distribution `n` and the oxygen, glucose and lactate
concentrations. The first phenotype coordinate represents resistance to acidity and the
second resistance to hypoxia. The trait Laplacian is the sum of the two pure second
partial derivatives on the open unit square. `totalDensity` integrates against product
Lebesgue measure on the closed square; `meanTraits` returns the two normalized moments
only where the total density is positive.

The fields are defined on `[0,T]` and the equations hold at positive times up to `T` in the
spatial interior. Ambient real functions are used for the fields, but all derivatives are
computed within the physical interval of their coordinate. In particular, `T` and the
reflecting faces use one-sided derivatives; derivatives are not prescribed at time zero.
The classical formulation requires joint continuity on the closed domain, time
differentiability at PDE points, twice continuously differentiable spatial and trait
slices there, and the stated first derivatives on the reflecting faces. It requires no
mixed partial derivatives and does not prescribe initial profiles.

`thresholdRamp` rises from 0 to 1 between its thresholds. Oxygen uses this ramp for
oxidative proliferation and its complement for glycolytic proliferation and the fittest
hypoxia-resistance trait. Lactate uses the ramp for the fittest acidity-resistance trait.
`BoundaryConditions` distinguishes the two Dirichlet conditions for each of oxygen and
glucose from the Dirichlet–Neumann conditions for lactate, and states the zero-flux
conditions for cells separately in physical space and in each trait coordinate.

## Reference

* G. Fiandaca, M. E. Delitala and T. Lorenzi, *A Mathematical Study of the Influence of
  Hypoxia and Acidity on the Evolutionary Dynamics of Cancer*, Bull. Math. Biol. 83 (2021),
  equations (1), (4)–(17), <https://doi.org/10.1007/s11538-021-00914-3>.
-/

@[expose] public section

open MeasureTheory Set

namespace Domains.Biology.CancerGenomics.TumorPhenotypeSelection

abbrev traitInterval : Set ℝ := unitInterval

abbrev traitSquare : Set (ℝ × ℝ) := traitInterval ×ˢ traitInterval

-- Diffusion: βn is cell motility and θ is trait diffusion; βo, βg and βl are solute diffusion.
-- The α and γ parameters are half-saturation levels and maximal proliferation rates;
-- ηo, ηl and κ are the fitness penalties and competition coefficient.
-- The λ parameters are solute decay rates and the ζ parameters are reaction yields.
structure Parameters where
  (βn θ βo βg βl : ℝ)
  (αo αg γo γg : ℝ)
  (ηo ηl κ : ℝ)
  (decayOxygen decayGlucose decayLactate ζo ζg ζl : ℝ)
  (oxygenLow oxygenHigh lactateLow lactateHigh : ℝ)

-- The five prescribed concentrations. There is no prescribed lactate value at x = L.
structure BoundaryValues where
  (oxygenVessel glucoseVessel lactateVessel oxygenFar glucoseFar : ℝ)

structure Fields where
  n : ℝ → ℝ → ℝ × ℝ → ℝ
  (oxygen glucose lactate : ℝ → ℝ → ℝ)

noncomputable def thresholdRamp (lo hi s : ℝ) : ℝ :=
  if s ≤ lo then 0 else if hi ≤ s then 1 else (s - lo) / (hi - lo)

noncomputable def Parameters.oxygenWeight (p : Parameters) (oxygen : ℝ) : ℝ :=
  thresholdRamp p.oxygenLow p.oxygenHigh oxygen

noncomputable def Parameters.optimalHypoxiaResistance (p : Parameters) (oxygen : ℝ) : ℝ :=
  1 - p.oxygenWeight oxygen

noncomputable def Parameters.optimalAcidityResistance (p : Parameters) (lactate : ℝ) : ℝ :=
  thresholdRamp p.lactateLow p.lactateHigh lactate

noncomputable def Parameters.oxidativeProliferation (p : Parameters) (oxygen : ℝ) : ℝ :=
  p.γo * (oxygen / (p.αo + oxygen)) * p.oxygenWeight oxygen

noncomputable def Parameters.glycolyticProliferation (p : Parameters) (oxygen glucose : ℝ) : ℝ :=
  p.γg * (glucose / (p.αg + glucose)) * (1 - p.oxygenWeight oxygen)

noncomputable def Parameters.fitness (p : Parameters) (oxygen glucose lactate ρ : ℝ)
    (y : ℝ × ℝ) : ℝ :=
  p.oxidativeProliferation oxygen + p.glycolyticProliferation oxygen glucose -
    p.ηo * (y.2 - p.optimalHypoxiaResistance oxygen) ^ 2 -
    p.ηl * (y.1 - p.optimalAcidityResistance lactate) ^ 2 - p.κ * ρ

noncomputable def Fields.totalDensity (u : Fields) (t x : ℝ) : ℝ :=
  ∫ y in traitSquare, u.n t x y

noncomputable def Fields.meanTraits (u : Fields) (t x : ℝ) : Option (ℝ × ℝ) :=
  let ρ := u.totalDensity t x
  if 0 < ρ then
    some ((∫ y in traitSquare, y.1 * u.n t x y) / ρ, (∫ y in traitSquare, y.2 * u.n t x y) / ρ)
  else none

-- The threshold orderings and the positive coefficients from §2.
def Parameters.Admissible (p : Parameters) : Prop :=
  0 < p.oxygenLow ∧ p.oxygenLow < p.oxygenHigh ∧
  0 < p.lactateLow ∧ p.lactateLow < p.lactateHigh ∧
  0 < p.βn ∧ 0 < p.θ ∧ 0 < p.βo ∧ 0 < p.βg ∧ 0 < p.βl ∧
  0 < p.αo ∧ 0 < p.αg ∧ 0 < p.γo ∧ 0 < p.γg ∧
  0 < p.ηo ∧ 0 < p.ηl ∧ 0 < p.κ ∧
  0 < p.decayOxygen ∧ 0 < p.decayGlucose ∧ 0 < p.decayLactate ∧
  0 < p.ζo ∧ 0 < p.ζg ∧ 0 < p.ζl

def BoundaryValues.Admissible (b : BoundaryValues) (p : Parameters) : Prop :=
  p.oxygenHigh < b.oxygenVessel ∧ 0 < b.glucoseVessel ∧
  0 < b.lactateVessel ∧ b.lactateVessel < p.lactateLow ∧
  0 < b.oxygenFar ∧ b.oxygenFar < p.oxygenLow ∧
  0 < b.glucoseFar ∧ b.glucoseFar < b.glucoseVessel

structure BoundaryConditions (T L : ℝ) (b : BoundaryValues) (u : Fields) : Prop where
  cellSpace : ∀ t ∈ Ioc 0 T, ∀ y ∈ traitSquare, ∀ x ∈ ({0, L} : Set ℝ),
    HasDerivWithinAt (fun z ↦ u.n t z y) 0 (Icc 0 L) x
  cellAcidity : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 L, ∀ y₁ ∈ ({0, 1} : Set ℝ), ∀ y₂ ∈ traitInterval,
    HasDerivWithinAt (fun z ↦ u.n t x (z, y₂)) 0 traitInterval y₁
  cellHypoxia : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 L, ∀ y₁ ∈ traitInterval, ∀ y₂ ∈ ({0, 1} : Set ℝ),
    HasDerivWithinAt (fun z ↦ u.n t x (y₁, z)) 0 traitInterval y₂
  oxygenVessel : ∀ t ∈ Ioc 0 T, u.oxygen t 0 = b.oxygenVessel
  glucoseVessel : ∀ t ∈ Ioc 0 T, u.glucose t 0 = b.glucoseVessel
  lactateVessel : ∀ t ∈ Ioc 0 T, u.lactate t 0 = b.lactateVessel
  oxygenFar : ∀ t ∈ Ioc 0 T, u.oxygen t L = b.oxygenFar
  glucoseFar : ∀ t ∈ Ioc 0 T, u.glucose t L = b.glucoseFar
  lactateFar : ∀ t ∈ Ioc 0 T, HasDerivWithinAt (u.lactate t) 0 (Icc 0 L) L

def SoluteRegularity (T L : ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun z : ℝ × ℝ ↦ s z.1 z.2) (Icc 0 T ×ˢ Icc 0 L) ∧
  ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
    DifferentiableWithinAt ℝ (fun τ ↦ s τ x) (Ioc 0 T) t ∧
    ContDiffWithinAt ℝ 2 (s t) (Icc 0 L) x

def CellRegularity (T L : ℝ) (u : Fields) : Prop :=
  ContinuousOn (fun z : ℝ × ℝ × (ℝ × ℝ) ↦ u.n z.1 z.2.1 z.2.2)
    (Icc 0 T ×ˢ Icc 0 L ×ˢ traitSquare) ∧
  ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (fun τ ↦ u.n τ x y) (Ioc 0 T) t ∧
    ContDiffWithinAt ℝ 2 (fun z ↦ u.n t z y) (Icc 0 L) x ∧
    ContDiffWithinAt ℝ 2 (fun z ↦ u.n t x (z, y.2)) traitInterval y.1 ∧
    ContDiffWithinAt ℝ 2 (fun z ↦ u.n t x (y.1, z)) traitInterval y.2

/-- A classical solution of the phenotype-structured tumour model on `[0,T] × [0,L]`, with
nonnegative cell density on the trait square `[0,1]²` and nonnegative oxygen, glucose and
lactate concentrations. The equations hold for `0 < t ≤ T` in the spatial and trait interiors
(the solute equations have no trait coordinate). The density integral couples the cell and
solute equations. Only lactate has a Neumann condition at the far end among the three solutes;
cells are reflected at both ends and on every face of the trait square. No existence or
steady-state claim is part of the model. -/
structure IsClassicalSolution
    (T L : ℝ) (p : Parameters) (b : BoundaryValues) (u : Fields) : Prop where
  time_pos : 0 < T
  length_pos : 0 < L
  parameters : p.Admissible
  boundaryValues : b.Admissible p
  cellRegular : CellRegularity T L u
  oxygenRegular : SoluteRegularity T L u.oxygen
  glucoseRegular : SoluteRegularity T L u.glucose
  lactateRegular : SoluteRegularity T L u.lactate
  cellNonneg : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, ∀ y ∈ traitSquare, 0 ≤ u.n t x y
  solutesNonneg : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
    0 ≤ u.oxygen t x ∧ 0 ≤ u.glucose t x ∧ 0 ≤ u.lactate t x
  cellEquation : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
    derivWithin (fun τ ↦ u.n τ x y) (Ioc 0 T) t =
      p.βn * iteratedDerivWithin 2 (fun z ↦ u.n t z y) (Icc 0 L) x +
      p.θ * (iteratedDerivWithin 2 (fun z ↦ u.n t x (z, y.2)) traitInterval y.1 +
        iteratedDerivWithin 2 (fun z ↦ u.n t x (y.1, z)) traitInterval y.2) +
      p.fitness (u.oxygen t x) (u.glucose t x) (u.lactate t x) (u.totalDensity t x) y * u.n t x y
  oxygenEquation : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
    derivWithin (fun τ ↦ u.oxygen τ x) (Ioc 0 T) t =
      p.βo * iteratedDerivWithin 2 (u.oxygen t) (Icc 0 L) x - p.decayOxygen * u.oxygen t x -
      p.ζo * p.oxidativeProliferation (u.oxygen t x) * u.totalDensity t x
  glucoseEquation : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
    derivWithin (fun τ ↦ u.glucose τ x) (Ioc 0 T) t =
      p.βg * iteratedDerivWithin 2 (u.glucose t) (Icc 0 L) x - p.decayGlucose * u.glucose t x -
      p.ζg * p.glycolyticProliferation (u.oxygen t x) (u.glucose t x) * u.totalDensity t x
  lactateEquation : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L,
    derivWithin (fun τ ↦ u.lactate τ x) (Ioc 0 T) t =
      p.βl * iteratedDerivWithin 2 (u.lactate t) (Icc 0 L) x - p.decayLactate * u.lactate t x +
      p.ζl * p.glycolyticProliferation (u.oxygen t x) (u.glucose t x) * u.totalDensity t x
  boundary : BoundaryConditions T L b u

end Domains.Biology.CancerGenomics.TumorPhenotypeSelection
