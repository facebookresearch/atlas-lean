/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.MutationWeightedReproductiveValue
public import Domains.Economics.InputOutput.LeontiefNeumann
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic

/-!
# Mutation-weighted reproductive value

A population of fixed size `N` occupies the sites `Fin N` and is updated by replacement
events. Under neutral drift, `e i j` is the probability that the individual at site `i`
replaces the one at site `j` in one step, `d°_i = ∑ j, e j i` (`deathProb e i`) is the
probability that site `i` dies, and each offspring mutates with probability `u ∈ (0, 1]`.
The ancestral walk `A i j = e j i / d°_i` (`ancestralWalk e`), the mean first-mutation
weights `z^mut_i = (1 / N) ∑ j, u ((1 - (1 - u) A)⁻¹) j i`
(`meanFirstMutationWeight e u`), and the mutation-weighted reproductive value
`π^mut_i = z^mut_i / d°_i` (`mutationWeightedReproductiveValue e u`) are the definitions of
`Domains.Biology.Ecology.MutationWeightedReproductiveValue`, reused here. The statement
below records the page's claims: `A` is stochastic; under the propagation hypothesis (some
site reaches every site through replacements of positive probability) `A` has a unique
stationary distribution `z`, and the classical reproductive value `πᵢ = zᵢ / d°_i` solves the
balance equation; the first-mutation series sums to the resolvent (the Neumann series of
`(1 - u) A`, whose row sums are `1 - u < 1`); each resolvent row and `z^mut` are probability
distributions; `z^mut → z` and `π^mut → π` as `u → 0⁺` under the propagation hypothesis;
and at `u = 1` the weights are uniform with the stated limits as `u → 1` from below. The
classical background and the full specification are proved as
`Domains.Biology.Ecology.MutationWeightedReproductiveValue.mutationWeightedReproductiveValue_spec`.

Source: A. McAvoy and J. Wakeley, *Evaluating the structure-coefficient theorem of
evolutionary game theory*, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119,
https://doi.org/10.1073/pnas.2119656119, section "Modeling population dynamics" (Eq. (6))
and section "Reproductive value and identity by descent" (Eqs. (7) and (8) and the limits
stated after them).
-/

@[expose] public section

open Filter Matrix Topology

namespace WantedExt.Biology.MutationWeightedReproductiveValueWanted

open Filter Matrix Topology
open Domains.Biology.Ecology.MutationWeightedReproductiveValue (deathProb ancestralWalk
  meanFirstMutationWeight mutationWeightedReproductiveValue)

/-- **Mutation-weighted reproductive value** (McAvoy–Wakeley 2022, Eqs. (7)–(8)). Let
`e : Matrix (Fin N) (Fin N) ℝ` be nonnegative replacement weights on `N ≥ 1` sites with
every death weight `d°_i = ∑ j, e j i` positive, and write `A = ancestralWalk e`,
`z^mut = meanFirstMutationWeight e`, `π^mut = mutationWeightedReproductiveValue e`. Then
`A` is stochastic; if some site propagates its offspring to every site, `A` has exactly
one stationary distribution `z`; every such `z` gives a classical reproductive value
`πᵢ = zᵢ / d°_i` solving the balance equation; the first-mutation series sums to the
resolvent; each resolvent row and `z^mut` are probability distributions; `z^mut → z` and
`π^mut → π` as `u → 0⁺` under the propagation hypothesis; and at `u = 1` the weights are
uniform with the stated one-sided limits. The ancestral-walk definitions are reused from
`Domains.Biology.Ecology.MutationWeightedReproductiveValue`.

Source: A. McAvoy and J. Wakeley, *Evaluating the structure-coefficient theorem of
evolutionary game theory*, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119,
https://doi.org/10.1073/pnas.2119656119. -/
public theorem_wanted mutation_weighted_reproductive_value {N : ℕ} [NeZero N]
    {e : Matrix (Fin N) (Fin N) ℝ} (he : ∀ i j, 0 ≤ e i j)
    (hd : ∀ i, 0 < deathProb e i) :
    ((∀ i j, 0 ≤ ancestralWalk e i j) ∧ ∀ i, ∑ j, ancestralWalk e i j = 1) ∧
    ((∃ k, ∀ j, Relation.ReflTransGen (fun a b => 0 < e a b) k j) →
      ∃! z : Fin N → ℝ, (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1 ∧
        ∀ i, z i = ∑ j, z j * ancestralWalk e j i) ∧
    (∀ z : Fin N → ℝ, (∀ i, z i = ∑ j, z j * ancestralWalk e j i) → ∀ i,
      z i / deathProb e i =
        (1 - deathProb e i) * (z i / deathProb e i) + ∑ j, e i j * (z j / deathProb e j)) ∧
    (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j i,
      HasSum (fun t : ℕ => u * (1 - u) ^ t * (ancestralWalk e ^ t) j i)
        ((u • (1 - (1 - u) • ancestralWalk e)⁻¹) j i)) ∧
    (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j,
      (∀ i, 0 ≤ (u • (1 - (1 - u) • ancestralWalk e)⁻¹) j i) ∧
        ∑ i, (u • (1 - (1 - u) • ancestralWalk e)⁻¹) j i = 1) ∧
    (∀ u : ℝ, 0 < u → u ≤ 1 →
      (∀ i, 0 ≤ meanFirstMutationWeight e u i) ∧ ∑ i, meanFirstMutationWeight e u i = 1) ∧
    ((∃ k, ∀ j, Relation.ReflTransGen (fun a b => 0 < e a b) k j) →
      ∀ z : Fin N → ℝ, (∀ i, 0 ≤ z i) → ∑ i, z i = 1 →
        (∀ i, z i = ∑ j, z j * ancestralWalk e j i) →
        Tendsto (meanFirstMutationWeight e) (𝓝[>] 0) (𝓝 z) ∧
        Tendsto (mutationWeightedReproductiveValue e) (𝓝[>] 0)
          (𝓝 fun i => z i / deathProb e i)) ∧
    (meanFirstMutationWeight e 1 = (fun _ => 1 / (N : ℝ)) ∧
      mutationWeightedReproductiveValue e 1 = (fun i => 1 / (N * deathProb e i)) ∧
      Tendsto (meanFirstMutationWeight e) (𝓝[≤] 1) (𝓝 fun _ => 1 / (N : ℝ)) ∧
      Tendsto (mutationWeightedReproductiveValue e) (𝓝[≤] 1)
        (𝓝 fun i => 1 / (N * deathProb e i)))

end WantedExt.Biology.MutationWeightedReproductiveValueWanted
