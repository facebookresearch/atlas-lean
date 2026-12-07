/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Acyclic threshold-linear networks have a globally stable fixed point

Zang, Liu, Helson and Kumar (2024) study threshold-linear networks `TLN(W, b)` on
`n` excitatory and inhibitory populations, evolving by
`ẋᵢ = -xᵢ + [∑ⱼ Wᵢⱼ xⱼ + bᵢ]₊` with constant inputs `b`. Each directed edge
`i ← j` of a graph `G` carries a signed weight `Wᵢⱼ = wᵢⱼ(-1)^δⱼ` with positive
magnitude `wᵢⱼ`, the sign set by the presynaptic population `j`; weights off `G`
are zero. Their Theorem 1 says that when `G` has no directed cycle, the network
has a unique globally asymptotically stable fixed point for any such weights and
any inputs, so no acyclic excitatory-inhibitory threshold-linear network can
oscillate. The dynamics, signed weights and stability notion below are the
proved `ThresholdLinear` domain model's; finiteness of the node type is the
source's standing `[n]` assumption.

Sources: J. Zang, S. Liu, P. Helson and A. Kumar, "Structural constraints on the
emergence of oscillations in multi-population neural networks", eLife 13 (2024)
RP88777, equation (1) and Theorem 1 with its proof,
https://doi.org/10.7554/eLife.88777, PMCID PMC10937037.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Basic
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Domains.Biology.Neuroscience.ThresholdLinear.Field

@[expose] public section

namespace WantedExt.Biology.AcyclicThresholdLinearNetworkWanted

open Domains.Biology.Neuroscience.ThresholdLinear

/-- **Unique globally asymptotically stable fixed point of an acyclic
threshold-linear network** (Zang-Liu-Helson-Kumar 2024, Theorem 1: "If `G`
contains no directed cycle, then for any positive weights and any inputs `b`,
`TLN(W, b)` has a unique globally asymptotically stable fixed point"). On a
finite vertex type `V` (the source's nodes `[n] = {1, …, n}`) with an acyclic
digraph `G`, give every edge `j → i` a strictly positive magnitude `w i j`,
signed by its source `j` (`-w i j` when `j` is inhibitory, `+w i j` otherwise;
`W = signedWeights G inhibitory w`, zero off `G`). For any constant real bias
`b`, the unit-leak threshold-linear field `field` has exactly one zero `e`, and
`e` is globally asymptotically stable (`GloballyStableEquilibrium`: a field
zero, Lyapunov stable, and attracting every forward solution from every real
initial state). In particular, convergence of every trajectory to a single
fixed point leaves no room for sustained oscillations, whatever the signs and
strengths of the connections.

Source: J. Zang, S. Liu, P. Helson and A. Kumar, "Structural constraints on the
emergence of oscillations in multi-population neural networks", eLife 13 (2024)
RP88777, equation (1) and Theorem 1 with its proof,
https://doi.org/10.7554/eLife.88777, PMCID PMC10937037. -/
public theorem_wanted unique_globally_stable_fixed_point
    {V : Type*} [Fintype V] (G : Digraph V) (hg : G.IsAcyclic)
    (inhibitory : V → Bool) (w : Matrix V V ℝ)
    (hw : ∀ i j, G.Adj j i → 0 < w i j) (b : V → ℝ) :
    let W := signedWeights G inhibitory w
    ∃ e, GloballyStableEquilibrium W b e ∧ ∀ z, field W b z = 0 → z = e

end WantedExt.Biology.AcyclicThresholdLinearNetworkWanted
