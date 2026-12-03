/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Wanted: gluing the flow segments of a hybrid execution

The flow segments of a hybrid execution over a finite hybrid time set glue
into a single continuous trajectory satisfying an integral equation driven
by the active vector field.
-/

open Set
open scoped BigOperators

@[expose] public section

namespace MathlibExt.Analysis.HybridExecutionGluingWanted

/-- **Gluing the flow segments of a hybrid execution.** Let `τ = (Iᵢ)ᵢ₌₀ᴺ`
be a hybrid time set with closed intervals `Iᵢ = [τᵢ, τ'ᵢ]`, consecutive
intervals sharing endpoints (`τ'ᵢ = τᵢ₊₁`), at least one of positive length,
and let `xᵢ : Iᵢ → ℝⁿ` be continuously differentiable with
`ẋᵢ(t) = fᵢ(xᵢ(t))` on `Iᵢ` (one-sided within `Iᵢ` at the endpoints) for
continuous vector fields `fᵢ`, such that consecutive segments match
(`xᵢ₊₁(τᵢ₊₁) = xᵢ(τ'ᵢ)`). Then the values on the intervals of positive
length glue into a continuous trajectory `z : [τ₀, τ'ₙ] → ℝⁿ`; with `σ(t)`
the index of the last positive-length interval containing `t`, `z` satisfies
the integral equation `z(t) = z(τ₀) + ∫ f_{σ(s)}(z(s)) ds` over `[τ₀, t]`,
hence is Lipschitz and differentiable with `ż(t) = f_{σ(t)}(z(t))` away from
the switching times, with the expected one-sided derivatives at switching
times. The total elapsed time telescopes, and the positive-length intervals
cover `[τ₀, τ'ₙ]` with overlaps only at endpoints.

Source: J. Lygeros, *Lecture Notes on Hybrid Systems*, ENSIETA, 2004,
`https://people.eecs.berkeley.edu/~sastry/ee291e/lygeros.pdf`, Definitions
3.2 (hybrid time sets) and 3.3 (hybrid trajectories); the gluing statement
is proved on the ATLAS page from the matching condition and the
fundamental theorem of calculus. -/
theorem_wanted hybrid_execution_gluing
    {n N : ℕ} (τ τ' : Fin (N + 1) → ℝ)
    (f : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : Fin (N + 1) → ℝ → EuclideanSpace ℝ (Fin n))
    (hI : ∀ i, τ i ≤ τ' i)
    (hlink : ∀ i : Fin N, τ' i.castSucc = τ i.succ)
    (hpos : ∃ i, τ i < τ' i)
    (hf : ∀ i, Continuous (f i))
    (hxd : ∀ i, ContDiffOn ℝ 1 (x i) (Icc (τ i) (τ' i)))
    (hode : ∀ i, ∀ t ∈ Icc (τ i) (τ' i),
      HasDerivWithinAt (x i) (f i (x i t)) (Icc (τ i) (τ' i)) t)
    (hmatch : ∀ i : Fin N, x i.succ (τ i.succ) = x i.castSucc (τ' i.castSucc)) :
    (τ' (Fin.last N) - τ 0 = ∑ i, (τ' i - τ i)) ∧
    (∀ t ∈ Icc (τ 0) (τ' (Fin.last N)), ∃ i, τ i < τ' i ∧ t ∈ Icc (τ i) (τ' i)) ∧
    (∀ i j, τ i < τ' i → τ j < τ' j → i ≠ j →
      ∀ t ∈ Icc (τ i) (τ' i) ∩ Icc (τ j) (τ' j),
        (t = τ i ∨ t = τ' i) ∧ (t = τ j ∨ t = τ' j)) ∧
    ∃ z : ℝ → EuclideanSpace ℝ (Fin n), ∃ σ : ℝ → Fin (N + 1),
      (∀ i, τ i < τ' i → ∀ t ∈ Icc (τ i) (τ' i), z t = x i t) ∧
      (∀ t ∈ Icc (τ 0) (τ' (Fin.last N)),
        τ (σ t) < τ' (σ t) ∧ t ∈ Icc (τ (σ t)) (τ' (σ t)) ∧
        ∀ i, τ i < τ' i → t ∈ Icc (τ i) (τ' i) → i ≤ σ t) ∧
      ContinuousOn z (Icc (τ 0) (τ' (Fin.last N))) ∧
      (∀ t ∈ Icc (τ 0) (τ' (Fin.last N)),
        z t = z (τ 0) + ∫ s in (τ 0)..t, f (σ s) (z s)) ∧
      (∃ C : NNReal, LipschitzOnWith C z (Icc (τ 0) (τ' (Fin.last N)))) ∧
      (∀ t ∈ Ioo (τ 0) (τ' (Fin.last N)), (∀ i, t ≠ τ' i) →
        DifferentiableAt ℝ z t ∧ deriv z t = f (σ t) (z t)) ∧
      ∀ i, τ i < τ' i → τ' i < τ' (Fin.last N) →
        ∃ j, i < j ∧ τ j < τ' j ∧ (∀ k, i < k → k < j → ¬ τ k < τ' k) ∧
          HasDerivWithinAt z (f i (x i (τ' i))) (Iic (τ' i)) (τ' i) ∧
          HasDerivWithinAt z (f j (x j (τ j))) (Ici (τ' i)) (τ' i)

end MathlibExt.Analysis.HybridExecutionGluingWanted
