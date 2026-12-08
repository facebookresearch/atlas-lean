/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Economics

open Convexity MeasureTheory
open scoped BigOperators

def interventionIndicator (J T T₀ : ℕ) (i : Fin (J + 1)) (t : Fin T) : ℝ :=
  if i = 0 ∧ T₀ ≤ t.val then 1 else 0

def treatmentEffect {J T : ℕ} {Ω : Type*}
    (YI YN : Fin (J + 1) → Fin T → Ω → ℝ)
    (i : Fin (J + 1)) (t : Fin T) (ω : Ω) : ℝ :=
  YI i t ω - YN i t ω

structure PanelFactorModel (J T r F : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) where
  donors_pos : 0 < J
  cutoff : ℕ
  cutoff_pos : 1 ≤ cutoff
  cutoff_lt : cutoff < T
  probability : IsProbabilityMeasure P
  interventionOutcome : Fin (J + 1) → Fin T → Ω → ℝ
  untreatedOutcome : Fin (J + 1) → Fin T → Ω → ℝ
  outcome : Fin (J + 1) → Fin T → Ω → ℝ
  interventionCovariates : Fin (J + 1) → Fin r → ℝ
  covariates : Fin (J + 1) → Fin r → ℝ
  covariates_unaffected : interventionCovariates = covariates
  timeEffect : Fin T → ℝ
  covariateCoefficients : Fin T → Fin r → ℝ
  factors : Fin T → Fin F → ℝ
  loadings : Fin (J + 1) → Fin F → ℝ
  shock : Fin (J + 1) → Fin T → Ω → ℝ
  shock_integrable : ∀ i t, Integrable (shock i t) P
  shock_mean_zero : ∀ i t, ∫ ω, shock i t ω ∂P = 0
  factor_model : ∀ i t ω, untreatedOutcome i t ω =
    timeEffect t + (∑ q, covariateCoefficients t q * covariates i q) +
      (∑ f, factors t f * loadings i f) + shock i t ω
  outcome_eq : ∀ i t ω, outcome i t ω = untreatedOutcome i t ω +
    treatmentEffect interventionOutcome untreatedOutcome i t ω *
      interventionIndicator J T cutoff i t

noncomputable def preOutcomeCombination {J T r F : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (d : PanelFactorModel J T r F Ω P)
    (M : ℕ) (K : Fin M → {t : Fin T // t.val < d.cutoff} → ℝ)
    (ω : Ω) (i : Fin (J + 1)) (m : Fin M) : ℝ :=
  ∑ s : {t : Fin T // t.val < d.cutoff}, K m s * d.outcome i s.val ω

noncomputable def characteristics {J T r F : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (d : PanelFactorModel J T r F Ω P)
    (M : ℕ) (K : Fin M → {t : Fin T // t.val < d.cutoff} → ℝ)
    (ω : Ω) (i : Fin (J + 1)) : Fin r ⊕ Fin M → ℝ :=
  Sum.elim (d.covariates i) (preOutcomeCombination d M K ω i)

noncomputable def donorCharacteristics {J T r F : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (d : PanelFactorModel J T r F Ω P)
    (M : ℕ) (K : Fin M → {t : Fin T // t.val < d.cutoff} → ℝ)
    (ω : Ω) : Matrix (Fin r ⊕ Fin M) (Fin J) ℝ :=
  fun q j => characteristics d M K ω j.succ q

noncomputable def matchingObjective {J T r F : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (d : PanelFactorModel J T r F Ω P)
    (M : ℕ) (K : Fin M → {t : Fin T // t.val < d.cutoff} → ℝ)
    (ω : Ω) (V : Matrix (Fin r ⊕ Fin M) (Fin r ⊕ Fin M) ℝ)
    (W : StdSimplex ℝ (Fin J)) : ℝ :=
  let residual := characteristics d M K ω 0 -
    (donorCharacteristics d M K ω).mulVec (fun j => W.weights j)
  Real.sqrt (dotProduct residual (V.mulVec residual))

/-- The synthetic control estimator under a linear factor model selects nonnegative donor
weights summing to one that minimize the square root of the positive-semidefinite quadratic
matching loss, and subtracts the resulting weighted donor outcomes from the treated outcome
in each post-intervention period. Ties between minimizing weights are allowed.

Units and periods use zero-based `Fin` indices: unit `0` is the treated unit, donor `j` is
unit `j.succ`, and period `t` denotes period `t.val + 1`. Predictor rows use `Fin r ⊕ Fin M`,
with the covariates first and the prescribed pre-intervention outcome combinations second.
There is at least one donor. The panel identities hold at each sample point of a probability
space; shocks are integrable and have expectation zero. Covariates and factor coefficients
are fixed inputs, and intervention and untreated covariates agree.

Source: A. Abadie, A. Diamond and J. Hainmueller, "Synthetic control methods for comparative
case studies: estimating the effect of California's tobacco control program", Journal of the
American Statistical Association 105(490):493–505 (2010), Sections 2.2–2.3,
doi:10.1198/jasa.2009.ap08746.
-/
def_wanted syntheticControlEstimator {J T r F : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (d : PanelFactorModel J T r F Ω P)
    (M : ℕ) (K : Fin M → {t : Fin T // t.val < d.cutoff} → ℝ)
    (ω : Ω) (V : Matrix (Fin r ⊕ Fin M) (Fin r ⊕ Fin M) ℝ)
    (_hV : V.PosSemidef) :
    {result : StdSimplex ℝ (Fin J) × ({t : Fin T // d.cutoff ≤ t.val} → ℝ) //
      IsMinOn (matchingObjective d M K ω V) Set.univ result.1 ∧
      ∀ t, result.2 t = d.outcome 0 t.val ω -
        ∑ j : Fin J, result.1.weights j * d.outcome j.succ t.val ω}

end WantedExt.Economics
