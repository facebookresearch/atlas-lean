/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Adaptive value-and-gradient sampling of a normalized Gibbs law: wanted

The first-order oracle model for sampling the Gibbs law of a normalized potential on `ℝᵈ`: an
admissible `C²` potential with value and gradient zero at the origin and Hessian quadratic forms
between identity and twice identity, the target density `e^{-V}` normalized against Euclidean
volume, value-and-gradient replies, adaptive measurable queries from a seed and transcript, and
the query complexity as the infimum over feasible budgets in `ℕ∞`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Probability.FirstOrderSamplingModelWanted

open MeasureTheory
open scoped ENNReal

/-- `ℝᵈ` as a Euclidean space. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A first-order oracle reply: the value and gradient at the queried point. -/
abbrev Reply (d : ℕ) := ℝ × Point d

/-- A length-`q` transcript of oracle replies. -/
abbrev Transcript (d q : ℕ) := Fin q → Reply d

/-- Normalized twice continuously differentiable potentials with Hessian between the identity and
twice the identity. -/
structure Admissible {d : ℕ} (V : Point d → ℝ) : Prop where
  smooth : ContDiff ℝ 2 V
  value_zero : V 0 = 0
  gradient_zero : gradient V 0 = 0
  hessian_bounds : ∀ x v : Point d,
    ‖v‖ ^ 2 ≤ inner ℝ v (fderiv ℝ (gradient V) x v) ∧
    inner ℝ v (fderiv ℝ (gradient V) x v) ≤ 2 * ‖v‖ ^ 2

/-- The unnormalized Gibbs density relative to Euclidean volume. -/
def gibbsDensity {d : ℕ} (V : Point d → ℝ) (x : Point d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-V x))

/-- The partition function: total mass of the unnormalized Gibbs density. -/
def partition {d : ℕ} (V : Point d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, gibbsDensity V x ∂volume

/-- The Gibbs probability law, normalized by its partition function. -/
def gibbs {d : ℕ} (V : Point d → ℝ) : Measure (Point d) :=
  (partition V)⁻¹ • volume.withDensity (gibbsDensity V)

/-- Total-variation error bound: every measurable event's probability differs by at most `ε`. -/
def TVAtMost {E : Type*} [MeasurableSpace E] (μ ν : Measure E) (ε : ℝ) : Prop :=
  ∀ s : Set E, MeasurableSet s → |μ.real s - ν.real s| ≤ ε

/-- A query at `x` returns the value and gradient at `x`. -/
def firstOrderReply {d : ℕ} (V : Point d → ℝ) (x : Point d) : Reply d :=
  (V x, gradient V x)

/-- Measurable adaptive queries and output, parametrized by private randomness. -/
structure OracleAlgorithm (Ω : Type*) [MeasurableSpace Ω] (d q : ℕ) where
  query : Fin q → Ω × Transcript d q → Point d
  query_measurable : ∀ i, Measurable (query i)
  output : Ω × Transcript d q → Point d
  output_measurable : Measurable output

/-- The transcript after `n` queries: padded with zero pairs, each query filling its own slot. -/
def OracleAlgorithm.history {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (A : OracleAlgorithm Ω d q) (V : Point d → ℝ) (ω : Ω) : ℕ → Transcript d q
  | 0 => 0
  | n + 1 =>
      let h := A.history V ω n
      if hn : n < q then
        Function.update h ⟨n, hn⟩ (firstOrderReply V (A.query ⟨n, hn⟩ (ω, h)))
      else h

/-- The terminal output of a run against `V` with seed `ω`. -/
def OracleAlgorithm.run {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (A : OracleAlgorithm Ω d q) (V : Point d → ℝ) (ω : Ω) : Point d :=
  A.output (ω, A.history V ω q)

/-- A uniform sampler with a deterministic query budget on every execution and total-variation
error at most one tenth. -/
def CanSample (d q : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (A : OracleAlgorithm Ω d q),
    ∀ V : Point d → ℝ, Admissible V →
      Measurable (A.run V) ∧ TVAtMost (μ.map (A.run V)) (gibbs V) (1 / 10)

/-- **Adaptive first-order query complexity of Gibbs sampling.** The smallest feasible integer
query budget, or infinity when no budget is feasible: the infimum in `ℕ∞` of the feasible natural
budgets `q` with `CanSample d q` (one uniform algorithm, measurability of every run, and
total-variation error at most `1 / 10` from the normalized Gibbs target on every admissible
potential). The subtype pins the value to that infimum, so the declaration carries the page's
primary claim; the empty infimum is `⊤`, matching infinity when no budget is feasible. Total
variation is the source's pointwise bound `TVAtMost` (every measurable event's probability differs
by at most the error), equivalent to the page's supremum phrasing.

Source: `LogConcaveQuery.lean` in openai/math at pinned commit `3344da5`
(`lean/ComparatorChallenges/LogConcaveQuery.lean`, lines 12-72), `queryComplexity`. -/
def_wanted queryComplexity (d : ℕ) :
    {c : ℕ∞ // c = sInf ((fun q : ℕ => (q : ℕ∞)) '' {q | CanSample d q})}

end MathlibExt.Probability.FirstOrderSamplingModelWanted
