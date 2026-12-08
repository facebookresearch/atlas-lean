/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.PublicGoodsDiffusion

@[expose] public section

namespace WantedExt.Biology.PublicGoodsDiffusionWanted

open Finset Filter Topology
open Domains.Biology.Ecology.PublicGoodsDiffusion

/-- Public-goods diffusion equilibrium and retention on a finite connected bi-transitive
weighted graph. The weights are symmetric, nonnegative, loop-free and normalized by row.
Bi-transitivity is expressed by a weight-preserving permutation interchanging each pair of
vertices; `Connected` includes nonemptiness. Binary states produce at unit rate for cooperators
and zero for defectors, utilization has unit rate, and diffusion has rate `lam > 0`.

The stationary recurrence is strictly diagonally dominant and has a unique nonnegative
solution. For one producer, `retentionSelf` and `retentionNeighbour` are its concentration and
outgoing-edge-weighted neighbour concentration, independent of the producer's location, and
satisfy `(1 + lam) * retentionSelf = 1 + lam * retentionNeighbour`. As diffusion tends to zero
from above the good stays at its producer; as diffusion tends to infinity it is uniform over
all vertices, and both retention fractions tend to the reciprocal population size.

Decay at rate `d ≥ 0` rescales concentration by `1 + d` and diffusion by its reciprocal.
Consequently a linear benefit `b * ψ i` equals the benefit in the model without decay at
`lam / (1 + d)`, with benefit coefficient `b / (1 + d)`.

Source: B. Allen, J. Gore and M. A. Nowak, "Spatial dilemmas of diffusible public goods",
eLife 2 (2013), e01169, Model and Results, Eqs. (1) and (3), definitions of the retention
fractions, and Materials and methods, "Decay of the public good",
https://doi.org/10.7554/elife.01169. -/
public theorem_wanted stationaryState_spec (V : Type*) [Fintype V] [DecidableEq V]
    (e : Matrix V V ℝ) (hnonneg : ∀ i j, 0 ≤ e i j) (hsymm : e.IsSymm)
    (hdiag : ∀ i, e i i = 0) (hrow : ∀ i, ∑ j, e i j = 1)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < e i j).Connected)
    (hbitrans : ∀ i j, ∃ σ : V ≃ V,
      (∀ a b, e (σ a) (σ b) = e a b) ∧ σ i = j ∧ σ j = i) :
    (∀ lam : ℝ, 0 < lam →
      (∀ i : V, ∑ j ∈ univ.erase i, |lam * e j i| < |1 + lam|) ∧
      ∀ s : V → ℝ, (∀ i, s i = 0 ∨ s i = 1) →
        (∀ ψ : V → ℝ, stationaryState.rate e lam s ψ = 0 ↔
          ∀ i, (1 + lam) * ψ i = s i + lam * ∑ j, e j i * ψ j) ∧
        (∃! ψ : V → ℝ, stationaryState.rate e lam s ψ = 0) ∧
        stationaryState.rate e lam s (stationaryState e lam s) = 0 ∧
        (∀ i, 0 ≤ stationaryState e lam s i) ∧
        ∀ d : ℝ, 0 ≤ d → ∀ ψ : V → ℝ,
          ((∀ i, s i - ψ i - d * ψ i - lam * ψ i + lam * ∑ j, e j i * ψ j = 0) ↔
            stationaryState.rate e (lam / (1 + d)) s ((1 + d) • ψ) = 0) ∧
          ((∀ i, s i - ψ i - d * ψ i - lam * ψ i + lam * ∑ j, e j i * ψ j = 0) ↔
            ψ = (1 + d)⁻¹ • stationaryState e (lam / (1 + d)) s) ∧
          ((∀ i, s i - ψ i - d * ψ i - lam * ψ i + lam * ∑ j, e j i * ψ j = 0) →
            ∀ (b : ℝ) (i : V),
              b * ψ i = (b / (1 + d)) * stationaryState e (lam / (1 + d)) s i)) ∧
    (∀ lam : ℝ, 0 < lam → ∀ i j : V,
      (1 + lam) * retentionSelf e lam i = 1 + lam * retentionNeighbour e lam i ∧
      retentionSelf e lam i = retentionSelf e lam j ∧
      retentionNeighbour e lam i = retentionNeighbour e lam j) ∧
    ∀ i : V,
      Tendsto (fun lam => retentionSelf e lam i) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun lam => retentionNeighbour e lam i) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun lam => stationaryState e lam (Pi.single i 1)) (𝓝[>] 0)
        (𝓝 (Pi.single i 1)) ∧
      Tendsto (fun lam => retentionSelf e lam i) atTop (𝓝 (1 / Fintype.card V)) ∧
      Tendsto (fun lam => retentionNeighbour e lam i) atTop (𝓝 (1 / Fintype.card V)) ∧
      Tendsto (fun lam => stationaryState e lam (Pi.single i 1)) atTop
        (𝓝 fun _ => 1 / Fintype.card V)

end WantedExt.Biology.PublicGoodsDiffusionWanted
