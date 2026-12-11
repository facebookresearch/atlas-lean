/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.AverageConsensus

/-!
# Average consensus on a connected undirected graph

The four parts of average consensus for the network of integrators `x' = -Lx` on a finite
loopless multigraph with positive edge weights and at least two vertices, in one statement:
conservation of the coordinate sum, convergence to the initial average on a connected graph,
decay of the disagreement at the rate of the algebraic connectivity, and conservation of each
component average. The parts are proved in `MathlibExt.Analysis.Control.AverageConsensus` and
`MathlibExt.Combinatorics.EndpointMapMultigraph.AlgebraicConnectivity`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace EndpointMapMultigraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Average consensus on a connected undirected graph.** Let a finite multigraph with vertex
type `V`, `2 ≤ |V|`, be given by endpoint maps `end₁ end₂ : E → V` with no loops
(`end₁ e ≠ end₂ e`) and positive edge weights `w`, and let `L` be its weighted Laplacian. A
solution of `x' = -Lx` is a path `x` with `IsLaplacianFlow end₁ end₂ w x`: it solves the
equation for `t ≥ 0`, with the derivative taken within the closed half-line. Then:

1. for every solution `x` and every `t ≥ 0`, the coordinate sum `∑ i, x t i` equals
   `∑ i, x 0 i`;
2. if the underlying simple graph is connected, every solution `x` tends to the constant vector
   whose entries are the vertex average of `x 0`, and the matrix exponential `exp (-tL)` tends
   to the matrix with every entry `1 / |V|` as `t → ∞`;
3. for every solution `x` and every `t ≥ 0`, the distance from `x t` to that constant vector is
   at most `exp (-λ₂ t)` times the distance from `x 0`, where `λ₂` is the algebraic
   connectivity (the second-smallest eigenvalue of `L`); and `λ₂ > 0` if and only if the graph
   is connected;
4. for every solution `x`, every vertex `a` and every `t ≥ 0`, the average of the coordinates
   of `x t` over the connected component of `a` equals that of `x 0`; and if two components
   have different averages at `t = 0`, then `x` tends to no constant vector. Part 4 holds
   whether or not the graph is connected.

Source: R. Olfati-Saber and R. M. Murray, *Consensus Problems in Networks of Agents with
Switching Topology and Time-Delays*, preprint submitted to IEEE Transactions on Automatic
Control, 23 April 2003, Theorem 4 (protocol (A1) solves average consensus on a strongly
connected balanced digraph) and Theorem 8 (the disagreement satisfies
`‖δ(t)‖ ≤ ‖δ(0)‖ exp (-κ t)` with `κ` the algebraic connectivity of the mirror graph),
specialized to a fixed undirected weighted multigraph. The convergence of `exp (-tL)`, the
characterization of `λ₂ > 0` and part 4 are derived here. -/
theorem average_consensus (end₁ end₂ : E → V) (w : E → ℝ) (hw : ∀ e, 0 < w e)
    (hloop : ∀ e, end₁ e ≠ end₂ e) (hV : 2 ≤ Fintype.card V) :
    (∀ x : ℝ → EuclideanSpace ℝ V, IsLaplacianFlow end₁ end₂ w x →
      ∀ t, 0 ≤ t → ∑ i, x t i = ∑ i, x 0 i) ∧
    ((underlyingGraph end₁ end₂).Connected →
      (∀ x : ℝ → EuclideanSpace ℝ V, IsLaplacianFlow end₁ end₂ w x →
        Tendsto x atTop (𝓝 (averageConsensusVector (x 0)))) ∧
      Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-t) • laplacian end₁ end₂ w)) atTop
        (𝓝 (Matrix.of fun _ _ : V ↦ (Fintype.card V : ℝ)⁻¹))) ∧
    (∀ x : ℝ → EuclideanSpace ℝ V, IsLaplacianFlow end₁ end₂ w x → ∀ t, 0 ≤ t →
      ‖x t - averageConsensusVector (x 0)‖ ≤
        Real.exp (-algebraicConnectivity end₁ end₂ w * t) *
          ‖x 0 - averageConsensusVector (x 0)‖) ∧
    (0 < algebraicConnectivity end₁ end₂ w ↔ (underlyingGraph end₁ end₂).Connected) ∧
    (∀ x : ℝ → EuclideanSpace ℝ V, IsLaplacianFlow end₁ end₂ w x →
      (∀ a t, 0 ≤ t →
        componentAverage end₁ end₂ a (x t) = componentAverage end₁ end₂ a (x 0)) ∧
      ∀ a b, componentAverage end₁ end₂ a (x 0) ≠ componentAverage end₁ end₂ b (x 0) →
        ∀ r : ℝ, ¬ Tendsto x atTop (𝓝 (WithLp.toLp 2 (fun _ ↦ r)))) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < Fintype.card V by omega).ne'
  refine ⟨fun x hx t ht ↦ ?_, fun hconn ↦ ⟨fun x hx ↦
      hx.tendsto_averageConsensusVector hw hloop hV hconn,
      tendsto_exp_neg_laplacian hw hloop hV hconn⟩,
    fun x hx t ht ↦ hx.norm_sub_averageConsensusVector_le (fun e ↦ (hw e).le) (by omega) ht,
    algebraicConnectivity_pos_iff end₁ end₂ hw hloop hV,
    fun x hx ↦ ⟨fun a t ht ↦ hx.componentAverage_eq_initial hw hloop a ht,
      fun a b hab r ↦ hx.not_tendsto_const_of_componentAverage_ne hw hloop hab r⟩⟩
  have h := hx.vertexAverage_eq_initial ht
  simp only [vertexAverage] at h
  exact (div_left_inj₀ hcard).mp h

end EndpointMapMultigraph
