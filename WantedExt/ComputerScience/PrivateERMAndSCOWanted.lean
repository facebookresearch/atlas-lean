/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Topology.Order.Compact

/-!
# Private empirical risk minimization and stochastic convex optimization

The performance measures and well-posedness of the private convex optimization setup.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Cslib.Crypto.Privacy CSLibExt.MachineLearning.GeneralizationBounds
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace CSLibExt.MachineLearning.PrivateConvexOptimization

/-- Expected excess empirical risk for a fixed sample `S`:
`E_{w∼A(S)}[F̂_S(w)] − inf_{v∈W} F̂_S(v)`, where `F̂_S` is the average loss over the `n` examples
of `S` and the expectation is over the mechanism's randomness.
Source: Bassily, Smith and Thakurta, FOCS (2014), arXiv:1405.7085. -/
noncomputable def excessEmpiricalRisk {d n : ℕ} [NeZero n] {Z : Type*}
    [MeasurableSpace Z] {W : Set (EuclideanSpace ℝ (Fin d))}
    (loss : EuclideanSpace ℝ (Fin d) → Z → ℝ) (A : Kernel (Fin n → Z) W)
    [IsMarkovKernel A] (S : Fin n → Z) : ℝ :=
  (∫ w, empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d)) ∂A S) -
    ⨅ w : W, empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d))

/-- Expected excess population risk: `E_{S∼νⁿ} E_{w∼A(S)}[F(w)] − inf_{v∈W} F(v)`, where
`F(v) = E_{z∼ν}[ℓ(v, z)]`, averaging over independent training examples and the mechanism's
randomness. Source: Bassily, Feldman, Talwar and Thakurta, NeurIPS (2019),
arXiv:1908.09970. -/
noncomputable def excessPopulationRisk {d n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {W : Set (EuclideanSpace ℝ (Fin d))} (loss : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (ν : Measure Z) [IsProbabilityMeasure ν] (A : Kernel (Fin n → Z) W)
    [IsMarkovKernel A] : ℝ :=
  (∫ S, (∫ w, risk loss ν (w : EuclideanSpace ℝ (Fin d)) ∂A S)
    ∂Measure.pi (fun _ : Fin n ↦ ν)) -
    ⨅ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d))

/-- **Private ERM and DP-SCO setup.** On a nonempty closed convex feasible set of diameter at
most `D` in Euclidean space, convex `L`-Lipschitz losses have attained empirical and population
minima, and Euclidean projection is unique. Population finiteness is expressed by integrability
at one feasible point and measurable losses at every feasible point; Lipschitzness propagates
integrability. Both risks are continuous and their randomized expectations are integrable.

A private optimization mechanism is a Markov kernel from datasets to the feasible set,
with differential privacy required on every pair of replacement neighbours. Its performance
measures are expected excess empirical risk on a fixed dataset and expected excess population
risk under independent sampling from `ν`, using both sources of randomness.

For derivative-based algorithms, a fixed rule `g w z`, independent of the remaining dataset,
must give gradients or subgradients with norm at most `L`. The norm bound is explicit also in
the gradient case: Lipschitzness on a constrained set alone does not bound an ambient gradient.
Such sums have replacement sensitivity at most `2 * L`.

Sources: R. Bassily, A. Smith and A. Thakurta, "Differentially Private Empirical Risk
Minimization: Efficient Algorithms and Tight Error Bounds", FOCS (2014), arXiv:1405.7085;
R. Bassily, V. Feldman, K. Talwar and A. Thakurta, "Private Stochastic Convex Optimization
with Optimal Rates", NeurIPS (2019), arXiv:1908.09970. -/
public theorem_wanted private_erm_and_sco_setup {d n : ℕ} [NeZero n] {Z : Type*}
    [MeasurableSpace Z] (W : Set (EuclideanSpace ℝ (Fin d))) (D L : ℝ≥0)
    (loss : EuclideanSpace ℝ (Fin d) → Z → ℝ) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hW : W.Nonempty) (hclosed : IsClosed W) (hconvex : Convex ℝ W)
    (hdiam : ∀ u ∈ W, ∀ v ∈ W, dist u v ≤ D)
    (hloss : ∀ z, ConvexOn ℝ W (fun w ↦ loss w z))
    (hlip : ∀ z, LipschitzOnWith L (fun w ↦ loss w z) W)
    (hmeas : ∀ w ∈ W, Measurable (loss w))
    (hfinite : ∃ w ∈ W, Integrable (loss w) ν)
    (A : Kernel (Fin n → Z) W) [IsMarkovKernel A] (ε : ℝ) (δ : ℝ≥0∞)
    (hε : 0 ≤ ε)
    (hprivate : DifferentiallyPrivate hammingAdj (fun S ↦ A S) ε δ) :
    IsCompact W ∧
    (∀ w ∈ W, Integrable (loss w) ν) ∧
    (∀ S : Fin n → Z, ContinuousOn (empiricalRisk loss S) W) ∧
    ContinuousOn (risk loss ν) W ∧
    (∃ empiricalMin : (Fin n → Z) → W, ∃ populationMin : W,
      (∀ S, IsMinOn (empiricalRisk loss S) W
        (empiricalMin S : EuclideanSpace ℝ (Fin d))) ∧
      IsMinOn (risk loss ν) W (populationMin : EuclideanSpace ℝ (Fin d)) ∧
      (∀ S, Integrable (fun w : W ↦
        empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d))) (A S)) ∧
      (∀ S, Integrable (fun w : W ↦
        risk loss ν (w : EuclideanSpace ℝ (Fin d))) (A S)) ∧
      Integrable (fun S ↦ ∫ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d)) ∂A S)
        (Measure.pi (fun _ : Fin n ↦ ν)) ∧
      (∀ S, excessEmpiricalRisk loss A S =
        (∫ w : W, empiricalRisk loss S (w : EuclideanSpace ℝ (Fin d)) ∂A S) -
          empiricalRisk loss S (empiricalMin S : EuclideanSpace ℝ (Fin d))) ∧
      excessPopulationRisk loss ν A =
        (∫ S, (∫ w : W, risk loss ν (w : EuclideanSpace ℝ (Fin d)) ∂A S)
          ∂Measure.pi (fun _ : Fin n ↦ ν)) -
          risk loss ν (populationMin : EuclideanSpace ℝ (Fin d))) ∧
    (∀ u : EuclideanSpace ℝ (Fin d), ∃! p : W,
      ∀ v : W, dist u (p : EuclideanSpace ℝ (Fin d)) ≤
        dist u (v : EuclideanSpace ℝ (Fin d))) ∧
    (∀ g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d),
      (∀ w ∈ W, ∀ z, ‖g w z‖ ≤ L) →
      ((∀ w ∈ W, ∀ z, HasGradientAt (fun v ↦ loss v z) (g w z) w) ∨
        (∀ w ∈ W, ∀ z, ∀ v ∈ W, loss w z + ⟪g w z, v - w⟫ ≤ loss v z)) →
      ∀ w ∈ W, ∀ S S' : Fin n → Z, hammingAdj S S' →
        ‖(∑ i, g w (S i)) - ∑ i, g w (S' i)‖ ≤ 2 * (L : ℝ))

end CSLibExt.MachineLearning.PrivateConvexOptimization
