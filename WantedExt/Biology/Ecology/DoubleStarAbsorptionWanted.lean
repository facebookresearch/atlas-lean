/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cubic absorption time of the Moran process on the double star

For an integer `k ≥ 1`, the double star `D_k` has vertex set `L₁ ∪ L₂ ∪ {x₁, x₂}`
with `|L₁| = |L₂| = k`; every vertex of `Lᵢ` is joined to the centre `xᵢ`, and `x₁`
is joined to `x₂`. Thus `|V(D_k)| = 2k + 2`: two `k`-leaf stars joined at their centres.

The Moran process (Birth-death updating: at each step a reproducer is chosen with
probability proportional to fitness, and its offspring is placed on a uniformly random
neighbour, copying the reproducer's mutant/resident status) starts from a single mutant
of fitness `r > 1` at a uniformly random vertex. The expected absorption time (number of
steps to fixation or extinction) is at least `(r - 1)^2 / (2^5 * r^4) * |V(D_k)|^3`.

The one-step fitness and replacement functions are those of the proved death-Birth
model `Domains.Biology.Ecology.DeathBirthMoran`, which are updating-agnostic; the
absorption-time equations `IsAbsorptionTimeFunction` characterize the expected
absorption time (existence and uniqueness of the solution are part of the eventual
proof), and the theorem is stated for every solution, as in the isothermal theorem
(`Domains.Biology.Ecology.IsothermalTheorem`). The double star is connected for
`k ≥ 1`, so absorption is almost sure.

Sources: Leslie Ann Goldberg, John Lapinskas and David Richerby, *Phase Transitions
of the Moran Process and Algorithmic Consequences*, arXiv:1804.02293, Theorem 44
(Section 5), https://doi.org/10.48550/arXiv.1804.02293. Published version: Random
Structures & Algorithms 56 (2019) 597–647, https://doi.org/10.1002/rsa.20890.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.DeathBirthMoran
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

namespace WantedExt.Biology.Ecology.DoubleStarAbsorptionWanted

open Finset
open Domains.Biology.Ecology.DeathBirthMoran (fitness replace)

/-- The vertex set of the double star `D_k`: the centres `x₁` (`center1`) and `x₂`
(`center2`), the `k` leaves `L₁` (`leaf1`) joined to `x₁`, and the `k` leaves `L₂`
(`leaf2`) joined to `x₂`. Thus `|V(D_k)| = 2 * k + 2`. -/
inductive DoubleStar (k : ℕ) : Type
  | center1 : DoubleStar k
  | center2 : DoubleStar k
  | leaf1 : Fin k → DoubleStar k
  | leaf2 : Fin k → DoubleStar k
deriving DecidableEq, Fintype

/-- The neighbours of a vertex in `D_k`: each leaf is joined only to its centre, and
each centre is joined to the other centre and to its `k` leaves. -/
def neighbors (k : ℕ) : DoubleStar k → Finset (DoubleStar k)
  | .center1 => {DoubleStar.center2} ∪ univ.image DoubleStar.leaf1
  | .center2 => {DoubleStar.center1} ∪ univ.image DoubleStar.leaf2
  | .leaf1 _ => {DoubleStar.center1}
  | .leaf2 _ => {DoubleStar.center2}

/-- Total fitness `∑ i, fᵢ` of the population when the mutants occupy `S`. -/
def totalFitness (k : ℕ) (r : ℝ) (S : Finset (DoubleStar k)) : ℝ :=
  ∑ i, fitness r S i

/-- `t` solves the **absorption-time equations** of the Moran process (Birth-death
updating) on `D_k` with mutant fitness `r`: `t ∅ = 0` and `t univ = 0` (fixation and
extinction are absorbing, so no further steps are taken), and for every other mutant
set `S`, `t S = 1 + ∑ i, ∑ j ∈ neighbors k i, (fᵢ / ∑ f) * (1 / deg i) * t (replace S i j)`,
where `i` ranges over all vertices (the reproducer is chosen with probability
proportional to fitness) and `j` over the neighbours of `i` (the offspring is placed
on a uniformly random neighbour). -/
def IsAbsorptionTimeFunction (k : ℕ) (r : ℝ) (t : Finset (DoubleStar k) → ℝ) : Prop :=
  t ∅ = 0 ∧ t univ = 0 ∧ ∀ S : Finset (DoubleStar k), S ≠ ∅ → S ≠ univ →
    t S = 1 + ∑ i, ∑ j ∈ neighbors k i,
      fitness r S i / totalFitness k r S * ((neighbors k i).card : ℝ)⁻¹ * t (replace S i j)

/-- **Cubic absorption time of the Moran process on the double star.** Let `k ≥ 1` and
`r > 1`. For every solution `t` of the absorption-time equations on `D_k`, the expected
absorption time from a single mutant at a uniformly random vertex — the average
`(∑ v, t {v}) / |V(D_k)|` over the starting vertices, where `|V(D_k)| = 2 * k + 2` —
is at least `(r - 1)^2 / (2^5 * r^4) * |V(D_k)|^3`.

Source: Goldberg, Lapinskas and Richerby, arXiv:1804.02293, Theorem 44 (Section 5). -/
public theorem_wanted absorption_time_ge (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 1 < r)
    (t : Finset (DoubleStar k) → ℝ) (ht : IsAbsorptionTimeFunction k r t) :
    (∑ v, t {v}) / ((2 * k + 2 : ℕ) : ℝ)
      ≥ (r - 1)^2 / (2^5 * r^4) * ((2 * k + 2 : ℕ) : ℝ)^3

end WantedExt.Biology.Ecology.DoubleStarAbsorptionWanted
