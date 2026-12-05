/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Exponential

/-! # Virus reproduction through normal and tumour cells -/

@[expose] public section

namespace WantedExt.Biology.VirusReproductionNumberWanted

open MeasureTheory ProbabilityTheory

/-- Expected virion output from one infected cell emitting at a constant rate until removal.
For a positive removal rate, the lifetime has the exponential probability distribution. -/
noncomputable def expectedCellOutput (productionRate removalRate : ℝ) : ℝ :=
  ∫ lifetime : ℝ, productionRate * lifetime ∂expMeasure removalRate

/-- Expected offspring virions through one cell type, from one free virion. During its
exponential lifetime, the virion initiates infections at `infectionRate`; each infected cell
has exponential lifetime with `removalRate` and emits virions at `productionRate`.
The two lifetimes are independent; both removal rates must be positive. -/
noncomputable def expectedVirionOutput
    (infectionRate productionRate clearanceRate removalRate : ℝ) : ℝ :=
  ∫ lifetime : ℝ,
    infectionRate * lifetime * expectedCellOutput productionRate removalRate
      ∂expMeasure clearanceRate

/-- Expected total offspring from one virion, with both infection routes active. The free-virus
clearance rate is `clearanceRate`; infection does not add another virus-loss term. -/
noncomputable def reproductionNumber
    (normalInfectionRate tumourInfectionRate normalProductionRate tumourProductionRate
      clearanceRate normalRemovalRate tumourRemovalRate : ℝ) : ℝ :=
  ∫ lifetime : ℝ,
    normalInfectionRate * lifetime * expectedCellOutput normalProductionRate normalRemovalRate +
      tumourInfectionRate * lifetime * expectedCellOutput tumourProductionRate tumourRemovalRate
        ∂expMeasure clearanceRate

/-- At a virus-free population (`N_I = T_I = V = Y_V = 0`), the basic reproduction number
splits into expected offspring through normal-cell and tumour-cell infection. Parameters are
positive; susceptible populations and tumour immunity may be zero. With these populations
frozen, infected normal cells are removed at rate `lambdaN`, infected tumour cells at rate
`lambdaT + γT * YT / (h + YT)`, and virus is cleared at rate `ω`. Virus production rates are
`bN * lambdaN` and `bT * lambdaT`. The expectation definitions use the corresponding independent
exponential lifetimes and constant infection and production rates.

The normal contribution is `bN * βN * NS / ω`. The tumour contribution is
`bT * βT * TS / ω` times `lambdaT * (YT + h) / (lambdaT * (YT + h) + γT * YT)`.
When `NS > 0`, the normal contribution is positive and the ratio of tumour to normal
expected output measures tumour specificity. No specificity ratio is asserted when `NS = 0`.

Source: K. J. Mahasa, A. Eladdadi, L. de Pillis and R. Ouifki,
"Oncolytic potency and reduced virus tumor-specificity in oncolytic virotherapy.
A mathematical modelling approach", PLoS ONE 12 (2017), e0184347,
Equations (1)–(7) and (11), https://doi.org/10.1371/journal.pone.0184347. -/
public theorem_wanted reproductionNumber_split
    (bN βN lambdaN bT βT lambdaT γT h ω NS TS YT : ℝ)
    (hbN : 0 < bN) (hβN : 0 < βN) (hlambdaN : 0 < lambdaN)
    (hbT : 0 < bT) (hβT : 0 < βT) (hlambdaT : 0 < lambdaT)
    (hγT : 0 < γT) (hh : 0 < h) (hω : 0 < ω)
    (hNS : 0 ≤ NS) (hTS : 0 ≤ TS) (hYT : 0 ≤ YT) :
    let tumourRemoval := lambdaT + γT * YT / (h + YT)
    let R0N := expectedVirionOutput (βN * NS) (bN * lambdaN) ω lambdaN
    let R0T := expectedVirionOutput (βT * TS) (bT * lambdaT) ω tumourRemoval
    let R0 := reproductionNumber (βN * NS) (βT * TS) (bN * lambdaN) (bT * lambdaT)
      ω lambdaN tumourRemoval
    R0 = R0N + R0T ∧
      R0N = bN * βN * NS / ω ∧
      R0T = bT * βT * TS / ω *
        (lambdaT * (YT + h) / (lambdaT * (YT + h) + γT * YT)) ∧
      (0 < NS → 0 < R0N ∧
        R0T / R0N = (bT * βT * TS / (bN * βN * NS)) *
          (lambdaT * (YT + h) / (lambdaT * (YT + h) + γT * YT)))

end WantedExt.Biology.VirusReproductionNumberWanted
