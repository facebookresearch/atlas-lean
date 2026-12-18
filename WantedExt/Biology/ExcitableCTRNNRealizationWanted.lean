/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.ExcitableCTRNN.Field
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Realization of directed graphs as excitable networks in CTRNNs

Ashwin and Postlethwaite show that every finite directed graph without loops of order one or two
and without `Δ`-cliques is realized, in an open set of parameters, by the excitable network
attractor of an input-free continuous-time recurrent neural network (CTRNN)
`ẏᵢ = -yᵢ + ∑ⱼ wᵢⱼ φ(yⱼ)` with the piecewise affine activation `φ` of
`Domains.Biology.Neuroscience.ExcitableCTRNN.rampActivation` and the weights
`Domains.Biology.Neuroscience.ExcitableCTRNN.graphWeight`. A *network attractor* consists of one
asymptotically stable equilibrium `ξ_k` for every vertex `k`, and an *excitable connection*
`ξ_k → ξ_l` of amplitude `δ` (the theorem's "threshold `δ`") is a trajectory that starts within
distance `δ` of `ξ_k` and converges to `ξ_l`. The network realizes the graph when every edge is
such a connection; the converse, that there is no connection along a non-edge, is not claimed (the
source rules it out only in the plane of the two cells involved).

* `Params6`: the six parameters `(ε, θ, w_s, w_m, w_t, w_p)`; `Params6.field`: the input-free
  vector field of the network on the vertices of a finite digraph.
* `IsExcitableNetworkAttractor`: stable equilibria `ξ_k` with an excitable connection of threshold
  `δ` along every edge.
* `exists_open_parameters`: the realization theorem (Theorem 1 of the source).

The module `Domains.Biology.Neuroscience.ExcitableCTRNN` proves the construction for one explicit
parameter family: the column states are equilibria, and a kick of size `7δ / 8` along an edge
passes to the successor.

## Reference

* Peter Ashwin and Claire Postlethwaite, *Excitable networks for finite state computation with
  continuous time recurrent neural networks*, Biological Cybernetics 115 (2021), Equations
  (1)–(8), Theorem 1 and Appendix B, <https://doi.org/10.1007/s00422-021-00895-5>.
-/

@[expose] public section

namespace WantedExt.Biology.ExcitableCTRNNRealizationWanted

open Set Filter Topology
open MathlibExt.Analysis.ODE (IsForwardSolution IsLyapunovStable)
open Domains.Biology.Neuroscience.ExcitableCTRNN

/-- The six parameters `(ε, θ, w_s, w_m, w_t, w_p)` of the network: the steepness `ε` and the
threshold `θ` of the activation, and the self-excitation `w_s`, the weight `w_m` of an edge
`i → j` seen from `i`, the weight `w_t` of unconnected cells and the weight `w_p` of an edge
`j → i` seen from `i`. -/
abbrev Params6 : Type := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

namespace Params6

/-- The steepness `ε`. -/
def eps (p : Params6) : ℝ := p.1

/-- The threshold `θ`. -/
def theta (p : Params6) : ℝ := p.2.1

/-- The self-excitation `w_s`. -/
def ws (p : Params6) : ℝ := p.2.2.1

/-- The weight `w_m`. -/
def wm (p : Params6) : ℝ := p.2.2.2.1

/-- The weight `w_t`. -/
def wt (p : Params6) : ℝ := p.2.2.2.2.1

/-- The weight `w_p`. -/
def wp (p : Params6) : ℝ := p.2.2.2.2.2

variable {V : Type*} [Fintype V]

/-- **The input-free CTRNN** of a digraph `G` with the parameters `p`:
`ẏᵢ = -yᵢ + ∑ⱼ wᵢⱼ φ_P(yⱼ)` with the weights `wᵢⱼ = graphWeight G w_s w_t w_p w_m i j`, so that
`wᵢᵢ = w_s`, `wᵢⱼ = w_p` if `G` has an edge `j → i`, `wᵢⱼ = w_m` if `G` has an edge `i → j` and
`wᵢⱼ = w_t` otherwise, and with the piecewise affine activation
`φ_P = rampActivation ε θ` (`φ_P(y) = 0` for `y - θ < -2ε`, `(y - θ) / (4ε) + 1/2` for
`|y - θ| ≤ 2ε`, `1` for `y - θ > 2ε`). -/
noncomputable def field (G : Digraph V) (p : Params6) (y : V → ℝ) : V → ℝ :=
  networkField (graphWeight G p.ws p.wt p.wp p.wm) (rampActivation p.eps p.theta) 0 y

end Params6

/-- **Asymptotic stability** of a point `xs` for `y' = f y`: it is Lyapunov stable
(`MathlibExt.Analysis.ODE.IsLyapunovStable`) and every forward solution that starts close enough
converges to it. -/
def IsAsymptoticallyStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (xs : E) : Prop :=
  IsLyapunovStable f xs ∧ ∃ r > 0, ∀ y : ℝ → E, IsForwardSolution f y → ‖y 0 - xs‖ < r →
    Tendsto y atTop (𝓝 xs)

/-- **An excitable network attractor that realizes `G`, with threshold `δ`.** The vector field
`f` on the vertices of `G` has an asymptotically stable equilibrium `ξ k` for every vertex `k`
(and these are pairwise distinct), and for every edge `k → l` of `G` an *excitable connection*
`ξ k → ξ l` with threshold `δ`: some forward solution starts at Euclidean distance less than `δ`
from `ξ k` and converges to `ξ l`. -/
def IsExcitableNetworkAttractor {V : Type*} [Fintype V] (G : Digraph V) (δ : ℝ)
    (f : (V → ℝ) → V → ℝ) : Prop :=
  ∃ ξ : V → V → ℝ, Function.Injective ξ ∧ (∀ k, f (ξ k) = 0 ∧ IsAsymptoticallyStable f (ξ k)) ∧
    ∀ k l, G.Adj k l → ∃ y : ℝ → V → ℝ, IsForwardSolution f y ∧
      dist (WithLp.toLp 2 (y 0)) (WithLp.toLp 2 (ξ k)) < δ ∧ Tendsto y atTop (𝓝 (ξ l))

/-- **Realization of directed graphs as excitable networks.** Let `G` be a finite digraph on
`V` with no loops of order one (`a_ii = 0`), no loops of order two (`a_ij a_ji = 0`) and no
`Δ`-cliques (`a_ij a_ik a_jk = 0` for all `i, j, k`), that is, `Admissible G`. For every
sufficiently small `δ > 0` there is a nonempty open set `W` of parameters
`(ε, θ, w_s, w_m, w_t, w_p) ∈ ℝ⁶` with `ε > 0` such that, for every parameter in `W`, the
input-free CTRNN with the activation `φ_P` and the weights `graphWeight` has an excitable
network attractor with threshold `δ` that realizes `G`, with one asymptotically stable
equilibrium for every vertex.

Source: Ashwin and Postlethwaite, Biological Cybernetics 115 (2021), Theorem 1. -/
theorem_wanted exists_open_parameters {V : Type*} [Fintype V] (G : Digraph V)
    (hG : Admissible G) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∃ W : Set Params6, IsOpen W ∧ W.Nonempty ∧
        ∀ p ∈ W, 0 < p.eps ∧ IsExcitableNetworkAttractor G δ (Params6.field G p)

end WantedExt.Biology.ExcitableCTRNNRealizationWanted
