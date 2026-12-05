/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.BranchingProcess.SplittingClocks
public import MathlibExt.Probability.BranchingProcess.SplittingScale
public import MathlibExt.Probability.BranchingProcess.StoppedNodeDepths

/-!
# The reduced splitting tree as a coalescent point process

A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1,
pp. 2–6, properties (⋆), Theorem 1 and equations (1)–(4).
Only the full reduced plane tree is considered.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.ReducedSplitting

namespace WantedExt.Probability.ReducedSplitting

/-- **Lambert's reduced splitting-tree law on a finite horizon** (arXiv:1710.02220v1, Theorem 1).
Start with one root at time zero and observe at `T > 0`. Assume the birth rate `λ` is
nonnegative, measurable and integrable on `[0,T]`. The nonnegative death rate `μ(v,x)` is
measurable on `0 ≤ x ≤ v ≤ T`, and `v ↦ μ(v,v−b)` is integrable on `[b,T]` for each birth
time `b ∈ [0,T]`. These are assumptions on rates, not on the inverse tail or the tree law.

The finite-fuel lists eventually equal the reduced tree almost surely. Survival at `T` is
measurable and has positive probability. Conditional on survival, each measurable plane-order
rectangle of length `k` has the probability that an i.i.d. sequence of common positive depth
law `ν` falls in the prescribed sets at its first `k` coordinates, all at most `T`, and then
exceeds `T` at coordinate `k`. Thus the tree has `k+1` tips on that event. Independence
refers to the driving sequence, not to a random-length list after observing its stopping time.
The measure `ν` is absolutely continuous and its strict tail at `T` is positive. Set
`F(t) = 1/ν((t,∞))`. The nonnegative integrable density `f` on `(0,T)` represents all
retained mass: `∫_{A ∩ (0,T)} f(x) dx = ν.real(A ∩ (−∞,T])` for each measurable `A`.
It satisfies `f = F′/F²` almost everywhere on `(0,T)`.

For `0 ≤ b ≤ v ≤ T`, put `g(b,v) = μ(v,v−b) exp(−∫_b^v μ(y,y−b) dy)`. For a candidate
`U`, write `R_U(t) = λ(T−t) · (U(t) − ∫₀ᵗ U(s) g(T−t,T−s) ds)`. The inverse tail `F`
is the unique solution **on `[0,T]`** of `F(t) = 1 + ∫₀ᵗ R_F(u) du` among continuous
solutions with integrable right-hand side. If the rates are continuous on their respective
domains, `F(0) = 1` and `F′(t) = R_F(t)` pointwise within `[0,T]`, one-sided at its
endpoints; this classical initial-value problem also has a unique solution on that interval.
Neither uniqueness conclusion fixes an extension past `T`.

If `μ(v,v−b) = d(v)` throughout the cohort triangle, then for `0 ≤ t ≤ T`,
`F(t) = 1 + ∫_{T−t}^T λ(s) exp(∫_s^T (λ(u)−d(u)) du) ds`. No constancy in calendar
time is required for this specialization.

Source: A. Lambert, *The genealogy of a sample from a binary branching process*,
arXiv:1710.02220v1, pp. 2–6, properties (⋆), coalescent point processes, Theorem 1 and equations
(1)–(4). -/
public theorem_wanted reducedSplittingTree_isCPP (birth : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) (T : ℝ)
    (hT : 0 < T)
    (hb : Measurable (fun u : Icc 0 T => birth u))
    (hm : Measurable (fun p : {p : ℝ × ℝ // p.1 ∈ Icc 0 T ∧ p.2 ∈ Icc 0 p.1} =>
      μ p.val.1 p.val.2))
    (hb0 : ∀ u ∈ Icc 0 T, 0 ≤ birth u)
    (hm0 : ∀ b ∈ Icc 0 T, ∀ v ∈ Icc b T, 0 ≤ μ v (v - b))
    (hbi : IntervalIntegrable birth volume 0 T)
    (hmi : ∀ b ∈ Icc 0 T, IntervalIntegrable (fun v => μ v (v - b)) volume b T) :
    let G := reducedTree birth μ T
    let surv := {u | G u ≠ none}
    MeasurableSet surv ∧ 0 < clockLaw surv ∧
    (∀ᵐ u ∂clockLaw, ∃ D, ∀ d ≥ D, explore birth μ T u d 0 0 0 = G u) ∧
    ∃ (ν : Measure ℝ) (f : ℝ → ℝ),
      let F := inverseTail ν
      IsProbabilityMeasure ν ∧ ν ≪ volume ∧ ν (Iic 0) = 0 ∧ 0 < ν.real (Ioi T) ∧
      Measurable f ∧ (∀ x ∈ Ioo 0 T, 0 ≤ f x) ∧ IntegrableOn f (Ioo 0 T) ∧
      (∀ A, MeasurableSet A → (∫ x in A ∩ Ioo 0 T, f x) = ν.real (A ∩ Iic T)) ∧
      (∀ᵐ x ∂volume.restrict (Ioo 0 T), f x = deriv F x / F x ^ 2) ∧
      (∀ k (B : ℕ → Set ℝ), (∀ i, MeasurableSet (B i)) →
        MeasurableSet (G ⁻¹' treeRectangle k B) ∧
        cond clockLaw surv (G ⁻¹' treeRectangle k B) =
          Measure.infinitePi (fun _ : ℕ => ν) (stoppedCylinder T k B)) ∧
      SolvesIntegratedTail birth μ T F ∧
      (∀ U, SolvesIntegratedTail birth μ T U → EqOn U F (Icc 0 T)) ∧
      ((ContinuousOn birth (Icc 0 T) ∧
        ContinuousOn (Function.uncurry μ) {p : ℝ × ℝ | p.1 ∈ Icc 0 T ∧ p.2 ∈ Icc 0 p.1}) →
        SolvesInverseTail birth μ T F ∧
          ∀ U, SolvesInverseTail birth μ T U → EqOn U F (Icc 0 T)) ∧
      (∀ death : ℝ → ℝ, (∀ b ∈ Icc 0 T, ∀ v ∈ Icc b T, μ v (v - b) = death v) →
        EqOn F (ageIndependentScale birth death T) (Icc 0 T))

end WantedExt.Probability.ReducedSplitting
