/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph.AlgebraicConnectivity
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

namespace WantedExt.Analysis.AverageConsensusWanted

open EndpointMapMultigraph Filter Matrix Set
open scoped BigOperators Topology

/-- The constant Euclidean vector at the average of the coordinates of `x₀`. -/
noncomputable def averageConsensusVector {V : Type*} [Fintype V]
    (x₀ : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun _ ↦ 𝔼 i, x₀ i)

/-- The average on the connected component containing `a`. -/
noncomputable def componentAverage {V E : Type*} [Fintype V]
    (end₁ end₂ : E → V) (a : V) (x : EuclideanSpace ℝ V) : ℝ := by
  classical
  exact 𝔼 i ∈ Finset.univ with (underlyingGraph end₁ end₂).Reachable a i, x i

/-- The integrator equation `x' = -Lx` on the nonnegative real half-line. -/
def IsLaplacianFlow {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (end₁ end₂ : E → V) (w : E → ℝ)
    (x : ℝ → EuclideanSpace ℝ V) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt x (-(toEuclideanLin (laplacian end₁ end₂ w) (x t))) (Ici 0) t

/-- The matrix-exponential trajectory with initial state `x₀`. -/
noncomputable def laplacianTrajectory {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (end₁ end₂ : E → V) (w : E → ℝ)
    (x₀ : EuclideanSpace ℝ V) (t : ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (NormedSpace.exp ((-t) • laplacian end₁ end₂ w) *ᵥ WithLp.ofLp x₀)

/-- Average consensus for a finite loopless undirected multigraph with positive edge weights
and at least two vertices. Endpoint maps retain parallel-edge multiplicities, and `laplacian`
is the weighted Laplacian. The matrix exponential supplies a solution for every initial state.
Every solution on `[0, ∞)` conserves the sum of its coordinates and each component average.
If the graph is connected, every solution tends to the constant vector at its initial average,
and `exp (-tL)` tends to the matrix with all entries `1 / |V|`. The Euclidean disagreement norm
is bounded by its initial norm times `exp (-λ₂ t)`, where the existing `algebraicConnectivity`
is the second-smallest Laplacian eigenvalue and is positive exactly when the graph is connected.
On a disconnected graph, distinct initial component averages prevent any common constant limit.
Here `𝔼 i, x₀ i = (∑ i, x₀ i) / |V|`; derivatives are taken within the closed half-line.

Source: R. Olfati-Saber and R. M. Murray, *Consensus Problems in Networks of Agents with
Switching Topology and Time-Delays*, IEEE Transactions on Automatic Control 49(9), 1520–1533
(2004), Theorem 1 and Remark 4, equation (14), and Theorems 4 and 8,
[preprint](https://www.cds.caltech.edu/~murray/preprints/om04-tac.pdf).
Componentwise conservation gives the disconnected-graph obstruction. -/
public theorem_wanted average_consensus {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (end₁ end₂ : E → V) (w : E → ℝ)
    (hV : 2 ≤ Fintype.card V) (hloop : ∀ e, end₁ e ≠ end₂ e) (hw : ∀ e, 0 < w e) :
    (∀ x₀ : EuclideanSpace ℝ V,
      laplacianTrajectory end₁ end₂ w x₀ 0 = x₀ ∧
        IsLaplacianFlow end₁ end₂ w (laplacianTrajectory end₁ end₂ w x₀)) ∧
    (0 < algebraicConnectivity end₁ end₂ w ↔ (underlyingGraph end₁ end₂).Connected) ∧
    ((underlyingGraph end₁ end₂).Connected →
      Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • laplacian end₁ end₂ w)) atTop
        (𝓝 (Matrix.of (fun _ _ : V ↦ (Fintype.card V : ℝ)⁻¹)))) ∧
    (∀ x : ℝ → EuclideanSpace ℝ V, IsLaplacianFlow end₁ end₂ w x →
      (∀ t : ℝ, 0 ≤ t → (∑ i, x t i) = ∑ i, x 0 i) ∧
      ((underlyingGraph end₁ end₂).Connected →
        Tendsto x atTop (𝓝 (averageConsensusVector (x 0)))) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖x t - averageConsensusVector (x 0)‖ ≤
          Real.exp (-algebraicConnectivity end₁ end₂ w * t) *
            ‖x 0 - averageConsensusVector (x 0)‖) ∧
      (∀ (a : V) (t : ℝ), 0 ≤ t →
        componentAverage end₁ end₂ a (x t) = componentAverage end₁ end₂ a (x 0)) ∧
      (¬(underlyingGraph end₁ end₂).Connected → ∀ a b : V,
        componentAverage end₁ end₂ a (x 0) ≠ componentAverage end₁ end₂ b (x 0) →
          ∀ r : ℝ, ¬Tendsto x atTop (𝓝 (WithLp.toLp 2 (fun _ : V ↦ r)))))

end WantedExt.Analysis.AverageConsensusWanted
