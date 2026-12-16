/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Greedy-order inverse Gram-volume moment -/

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Probability.GreedyInverseGramVolumeMoment

/-- **Greedy-order inverse Gram-volume moment under all-scale ball control.**
For natural numbers `d ≥ 1` and `k ≥ 3` with `10k ≤ (d - 1) / 2`, a probability law `ν`
on Euclidean `ℝᵈ` satisfying `ν (ball x r) ≤ r ^ ((d - 1) / 2)` for every `x` and `r > 0`
has the following bound, for every fixed `u`. Under `νᵏ`, put `Yᵢ = Zᵢ - u` and
`V = sqrt (det (⟨Yᵢ, Yⱼ⟩))`. On the event `G` that the given order greedily maximizes distance
to the span of preceding vectors, the integral of `(V⁻¹)^k` is at most
`exp (k * (k * log 5 + ((d - 1) / 2) * log 3) + k² * log 2) * 3^k`.
Dimension arithmetic is real-valued. The initial span is `{0}`, and ties are allowed.
The reciprocal is taken in `ℝ≥0∞`, so zero volume has infinite reciprocal. The restricted
integral takes the integrand as zero outside `G`, without conditioning. No support or density
hypothesis is imposed.

Source: OpenAI, [fixed-release inverse moments][source], `lintegral_greedy_raw_le`.

[source]: https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianInformation/Inverse/InverseMoments.lean#L69-L106 -/
public theorem_wanted lintegral_greedy_inverse_gramVolume_le
    (d k : ℕ) (hd : 1 ≤ d) (hk : 3 ≤ k)
    (hdk : 10 * (k : ℝ) ≤ ((d : ℝ) - 1) / 2)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hball : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      ν (Metric.ball x r) ≤ ENNReal.ofReal (r ^ (((d : ℝ) - 1) / 2)))
    (u : EuclideanSpace ℝ (Fin d)) :
    let Y := fun (z : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) => z i - u
    let V := fun z => ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ (Y z)).det)
    let G : Set (Fin k → EuclideanSpace ℝ (Fin d)) :=
      {z | ∀ (i j : Fin k), i ≤ j →
        Metric.infDist (Y z j)
          (Submodule.span ℝ (Y z '' {l : Fin k | l < i}) :
            Set (EuclideanSpace ℝ (Fin d))) ≤
        Metric.infDist (Y z i)
          (Submodule.span ℝ (Y z '' {l : Fin k | l < i}) :
            Set (EuclideanSpace ℝ (Fin d)))}
    (∫⁻ z in G, (V z)⁻¹ ^ k ∂(Measure.pi (fun _ : Fin k => ν))) ≤
      ENNReal.ofReal (Real.exp
        ((k : ℝ) * ((k : ℝ) * Real.log 5 + (((d : ℝ) - 1) / 2) * Real.log 3) +
          (k : ℝ) ^ 2 * Real.log 2)) * (3 : ℝ≥0∞) ^ k

end WantedExt.Probability.GreedyInverseGramVolumeMoment
