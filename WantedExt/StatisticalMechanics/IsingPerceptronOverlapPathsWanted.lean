/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.EReal.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.StatisticalMechanics.IsingPerceptronOverlapPaths

/-- Lebesgue almost-everywhere classes on `(0,1)` admitting a nondecreasing representative
with values in `[0,1]`. -/
def OverlapPath :=
  {q : ℝ →ₘ[volume.restrict (Set.Ioo 0 1)] ℝ //
    ∃ r : ℝ → ℝ, MonotoneOn r (Set.Ioo 0 1) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, r u ∈ Set.Icc (0 : ℝ) 1) ∧
      (q : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] r}

/-- An arbitrary finite partition and ordered nonnegative field heights. -/
structure FieldSteps where
  count : ℕ
  count_pos : 0 < count
  cuts : Fin (count + 1) → ℝ
  cuts_strictMono : StrictMono cuts
  cuts_zero : cuts 0 = 0
  cuts_one : cuts (Fin.last count) = 1
  heights : Fin count → ℝ
  heights_nonneg : ∀ i, 0 ≤ heights i
  heights_monotone : Monotone heights

/-- The first listed transform is outermost. -/
def composeTransforms (T : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (steps : List (ℝ × ℝ)) (f : ℝ → ℝ) : ℝ → ℝ :=
  steps.foldr (fun sd U => T sd.1 sd.2 U) f

/-- The `k + 1` transforms indexed by `0,...,k`, evaluated at zero. -/
noncomputable def patternApproximation (T : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (v : ℤ → ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  composeTransforms T ((List.range (k + 1)).map fun i =>
    (v (i : ℤ) - v ((i : ℤ) - 1), (i : ℝ) / (k : ℝ))) f 0

/-- A total indexing convention; only indices below `count` occur in the field value. -/
noncomputable def heightAt (h : FieldSteps) (i : ℕ) : ℝ :=
  if hi : i < h.count then h.heights ⟨i, hi⟩ else 0

/-- The field composition with terminal function `log cosh x - h_last / 2`. -/
noncomputable def fieldComposition (T : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (h : FieldSteps) : ℝ :=
  composeTransforms T ((List.finRange h.count).map fun (i : Fin h.count) =>
    (heightAt h i - (if i.val = 0 then 0 else heightAt h (i.val - 1)),
      h.cuts i.castSucc))
    (fun x => Real.log (Real.cosh x) - heightAt h (h.count - 1) / 2) 0

/-- Data specifying the Gaussian field transform, pattern limit and field-step supremum. -/
structure IsingPerceptronFunctionals where
  transform : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  transform_positive : ∀ (s d : ℝ) (U : ℝ → ℝ) (x : ℝ), 0 < d →
    transform s d U x = d⁻¹ * Real.log
      (∫ z, Real.exp (d * U (x + Real.sqrt s * z)) ∂gaussianReal 0 1)
  transform_zero : ∀ (s : ℝ) (U : ℝ → ℝ) (x : ℝ),
    transform s 0 U x = ∫ z, U (x + Real.sqrt s * z) ∂gaussianReal 0 1
  levels : OverlapPath → ℕ+ → ℤ → ℝ
  levels_neg_one : ∀ (q : OverlapPath) (k : ℕ+), levels q k (-1) = 0
  levels_last : ∀ (q : OverlapPath) (k : ℕ+), levels q k (k : ℕ) = 1
  levels_cell : ∀ (q : OverlapPath) (k : ℕ+) (i : Fin (k : ℕ)),
    levels q k (i : ℕ) = (k : ℝ) *
      ∫ u in Set.Ioo ((i : ℝ) / (k : ℝ)) (((i : ℝ) + 1) / (k : ℝ)), q.val u
  pattern : (ℝ → ℝ) → OverlapPath → ℝ
  pattern_limit : ∀ (f : ℝ → ℝ) (q : OverlapPath),
    pattern f q = Filter.limUnder Filter.atTop (fun n : ℕ =>
      patternApproximation transform (levels q ⟨n + 1, Nat.succ_pos n⟩) (n + 1) f)
  fieldValue : FieldSteps → ℝ
  fieldValue_eq : ∀ h : FieldSteps, fieldValue h = fieldComposition transform h
  stepFunction : FieldSteps → ℝ → ℝ
  stepFunction_cell : ∀ (h : FieldSteps) (i : Fin h.count) (u : ℝ),
    u ∈ Set.Ioo (h.cuts i.castSucc) (h.cuts i.succ) → stepFunction h u = h.heights i
  stepFunction_cut : ∀ (h : FieldSteps) (i : Fin (h.count + 1)),
    stepFunction h (h.cuts i) = 0
  entropy : OverlapPath → EReal
  entropy_supremum : ∀ q : OverlapPath,
    entropy q = sSup (Set.range fun h : FieldSteps =>
      ((fieldValue h + (1 / 2 : ℝ) *
        ∫ u in Set.Ioo (0 : ℝ) 1, stepFunction h u * q.val u : ℝ) : EReal))

/-- Construct the Ising perceptron overlap-path and field-step functionals. The transform has
its logarithmic Gaussian expectation branch for `d > 0` and its expectation branch for `d = 0`.
Overlap paths are almost-everywhere classes with nondecreasing `[0,1]` representatives.
Their equal-cell averages have appended levels `v_{-1} = 0` and `v_k = 1`; the pattern
functional is the filter limit of the `k + 1` transforms, with index zero outermost.
`Filter.limUnder` supplies an unspecified value when no limit exists. Every finite strictly
increasing partition of `[0,1]` and ordered nonnegative collection of heights contributes
its field composition and open-cell step function, zero at the cuts, to the extended-real
entropy supremum. Open-cell Lebesgue integrals agree with the displayed interval integrals.
The behavior of the transform for negative `d` is unspecified, as in the statement.

Source: [Pinned model definitions, lines 11–84][source].

[source]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/IsingFiniteness.lean#L11-L84 -/
def_wanted isingPerceptronOverlapPathsAndFieldSteps : IsingPerceptronFunctionals

end WantedExt.StatisticalMechanics.IsingPerceptronOverlapPaths
