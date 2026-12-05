/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ControlTheory.Hybrid.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Wanted: gluing the flow segments of a hybrid execution

The flow segments of a hybrid trajectory over a finite hybrid time set glue
into a single continuous trajectory satisfying an integral equation driven
by the active vector field. The time set and the segments are those of
`ControlTheory.Hybrid.Trajectory`.
-/

open Set
open scoped BigOperators

@[expose] public section

namespace MathlibExt.Analysis.HybridExecutionGluingWanted

/-- **Gluing the flow segments of a hybrid execution.** Let `tr` be a hybrid trajectory
(`ControlTheory.Hybrid.Trajectory`) over a finite hybrid time set with intervals `Iᵢ`,
`i = 0, …, N`, indexed by `Fin (N + 1)` through `slot`. Write `τᵢ` for the start of `Iᵢ` and
`xᵢ` for the continuous-state curve `tr.state` of segment `i`. Assume every interval is closed
with a finite right endpoint `b i`, so `Iᵢ = [τᵢ, τ'ᵢ]` with `τ'ᵢ = b i` (consecutive intervals
share endpoints by `ControlTheory.Hybrid.TimeSet.joins`), and at least one has positive length.
Let each `xᵢ` be continuously differentiable on `Iᵢ` with `ẋᵢ(t) = fᵢ(xᵢ(t))` there (one-sided
within `Iᵢ` at its endpoints) for continuous vector fields `fᵢ` given per segment, and let
consecutive segments match (`xᵢ₊₁(τᵢ₊₁) = xᵢ(τ'ᵢ)`). Then the values on the intervals of positive
length glue into a continuous trajectory `z` on `[τ₀, τ'_N]`; with `σ(t)` the index of the last
positive-length interval containing `t`, `z` satisfies the integral equation
`z(t) = z(τ₀) + ∫ f_{σ(s)}(z(s)) ds` over `[τ₀, t]`, hence is Lipschitz and differentiable with
`ż(t) = f_{σ(t)}(z(t))` away from the switching times. At a switching time `τ'ᵢ < τ'_N` that
ends a positive-length interval `i`, `z` has left derivative `fᵢ(xᵢ(τ'ᵢ))` and right derivative
`fⱼ(xⱼ(τⱼ))` for the next positive-length interval `j`. The total elapsed time telescopes, and
the positive-length intervals cover `[τ₀, τ'_N]` with overlaps only at endpoints. The modes of
`tr` play no role: the fields are supplied per segment.

Source: J. Lygeros, *Lecture Notes on Hybrid Systems*, ENSIETA, 2004,
`https://people.eecs.berkeley.edu/~sastry/ee291e/lygeros.pdf`, Definitions
3.2 (hybrid time sets) and 3.3 (hybrid trajectories); the gluing statement
is proved on the ATLAS page from the matching condition and the
fundamental theorem of calculus. -/
theorem_wanted hybrid_execution_gluing
    {Q : Type*} {n N : ℕ} (tr : ControlTheory.Hybrid.Trajectory Q n N)
    (f : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (b : Fin (N + 1) → ℝ) :
    let slot (k : Fin (N + 1)) : {i : ℕ // (i : WithTop ℕ) ≤ N} :=
      ⟨k.val, WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp k.isLt)⟩
    let τ (k : Fin (N + 1)) : ℝ := (tr.time.interval (slot k)).start
    let x (k : Fin (N + 1)) : ℝ → EuclideanSpace ℝ (Fin n) := tr.state (slot k)
    (∀ i, (tr.time.interval (slot i)).rightClosed ∧ (tr.time.interval (slot i)).stop = b i) →
    (∃ i, τ i < b i) →
    (∀ i, Continuous (f i)) →
    (∀ i, ContDiffOn ℝ 1 (x i) (Icc (τ i) (b i))) →
    (∀ i, ∀ t ∈ Icc (τ i) (b i), HasDerivWithinAt (x i) (f i (x i t)) (Icc (τ i) (b i)) t) →
    (∀ i : Fin N, x i.succ (τ i.succ) = x i.castSucc (b i.castSucc)) →
    (b (Fin.last N) - τ 0 = ∑ i, (b i - τ i)) ∧
    (∀ t ∈ Icc (τ 0) (b (Fin.last N)), ∃ i, τ i < b i ∧ t ∈ Icc (τ i) (b i)) ∧
    (∀ i j, τ i < b i → τ j < b j → i ≠ j →
      ∀ t ∈ Icc (τ i) (b i) ∩ Icc (τ j) (b j),
        (t = τ i ∨ t = b i) ∧ (t = τ j ∨ t = b j)) ∧
    ∃ z : ℝ → EuclideanSpace ℝ (Fin n), ∃ σ : ℝ → Fin (N + 1),
      (∀ i, τ i < b i → ∀ t ∈ Icc (τ i) (b i), z t = x i t) ∧
      (∀ t ∈ Icc (τ 0) (b (Fin.last N)),
        τ (σ t) < b (σ t) ∧ t ∈ Icc (τ (σ t)) (b (σ t)) ∧
        ∀ i, τ i < b i → t ∈ Icc (τ i) (b i) → i ≤ σ t) ∧
      ContinuousOn z (Icc (τ 0) (b (Fin.last N))) ∧
      (∀ t ∈ Icc (τ 0) (b (Fin.last N)),
        z t = z (τ 0) + ∫ s in (τ 0)..t, f (σ s) (z s)) ∧
      (∃ C : NNReal, LipschitzOnWith C z (Icc (τ 0) (b (Fin.last N)))) ∧
      (∀ t ∈ Ioo (τ 0) (b (Fin.last N)), (∀ i, t ≠ b i) →
        DifferentiableAt ℝ z t ∧ deriv z t = f (σ t) (z t)) ∧
      ∀ i, τ i < b i → b i < b (Fin.last N) →
        ∃ j, i < j ∧ τ j < b j ∧ (∀ k, i < k → k < j → ¬ τ k < b k) ∧
          HasDerivWithinAt z (f i (x i (b i))) (Iic (b i)) (b i) ∧
          HasDerivWithinAt z (f j (x j (τ j))) (Ici (b i)) (b i)

end MathlibExt.Analysis.HybridExecutionGluingWanted
