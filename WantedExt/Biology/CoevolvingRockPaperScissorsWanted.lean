/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Replicator
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Map

/-! # Recurrence of replicator dynamics with coevolving rock–paper–scissors payoffs -/

@[expose] public section

namespace WantedExt.Biology.CoevolvingRockPaperScissorsWanted

open Filter MeasureTheory Topology
open MathlibExt.Biology.Dynamics

/-- Joint state: the left coordinates are population frequencies `x`, the right ones are
payoff weights `w`. Each block is normalized separately. -/
abbrev State (n : ℕ) := (Fin n ⊕ Fin n) → ℝ

/-- Relative interior of the product of the two frequency simplexes. -/
def InInterior (n : ℕ) (z : State n) : Prop :=
  (∀ i, 0 < z i) ∧ (∑ i, z (Sum.inl i)) = 1 ∧ (∑ i, z (Sum.inr i)) = 1

/-- The perturbed cyclic payoff, for weights `w` and strength `μ`:
`payoff n μ w i j = μ (w i - w j) + [(j + 1) mod n = i] - [(i + 1) mod n = j]`
for `i, j ∈ {0, …, n - 1}`, where `[P]` is `1` if `P` holds and `0` otherwise.
For `n ≥ 3`, the two indicators are disjoint and give `1` when `j = i - 1` and `-1`
when `j = i + 1`, with indices modulo `n`. -/
def payoff (n : ℕ) (μ : ℝ) (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  μ * (w i - w j) + (if (j.val + 1) % n = i.val then 1 else 0) -
    (if (i.val + 1) % n = j.val then 1 else 0)

/-- Autonomous fitness on the joint state. Both blocks have zero weighted mean, by
antisymmetry, so `Replicator.IsSolution (jointFitness n μ)` gives exactly
`xᵢ' = xᵢ ∑ⱼ Pʷᵢⱼ xⱼ` and `wᵢ' = wᵢ ∑ⱼ wⱼ (xⱼ - xᵢ)`.
The joint total frequency is two; `Replicator.IsSolution` imposes no normalization. -/
def jointFitness (n : ℕ) (μ : ℝ) (z : State n) : (Fin n ⊕ Fin n) → ℝ
  | Sum.inl i => ∑ j, payoff n μ (fun k => z (Sum.inr k)) i j * z (Sum.inl j)
  | Sum.inr i => ∑ j, z (Sum.inr j) * (z (Sum.inl j) - z (Sum.inl i))

/-- Independent simplex coordinates: append the remaining frequency `1 - ∑ᵢ uᵢ`. -/
def simplexChart (n : ℕ) (u : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.lastCases (1 - ∑ i, u i) u

/-- The affine chart for both simplexes, with `2n` independent real coordinates. -/
def jointChart (n : ℕ) (u : (Fin n → ℝ) × (Fin n → ℝ)) : State (n + 1) :=
  Sum.elim (simplexChart n u.1) (simplexChart n u.2)

/-- Relative-dimensional Lebesgue measure on the product of simplex interiors: push
forward `2n`-dimensional coordinate volume restricted to strictly positive frequencies.
This differs from induced Euclidean volume only by a positive constant, hence has the
same null sets; ambient volume in `2(n + 1)` coordinates would make the claim vacuous. -/
noncomputable def relativeVolume (n : ℕ) : Measure (State (n + 1)) :=
  Measure.map (jointChart n)
    (volume.restrict {u : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, 0 < jointChart n u i})

/-- For `n + 1 ≥ 3` strategies and perturbation strength `μ > 0`, almost every strictly
positive normalized initial population and payoff-weight pair has a global forward
trajectory, and every trajectory from that pair returns arbitrarily close to it at
arbitrarily large times. Every frequency stays bounded below by a positive constant,
so no strategy becomes extinct, and the trajectory does not converge to a fixed point
(indeed, it has no limit). Almost everywhere is relative to the simplex product.
The uniform population and uniform weights form an equilibrium, included in the null
exceptional set for the nonconvergence claim. The strategy restriction is explicit in
the source; the nonextinction formulation follows its bounded-orbit lemma.

Sources: T. Mai et al., "Cycles in Zero-Sum Differential Games and Biological Diversity",
ACM EC (2018), 339–350, https://doi.org/10.1145/3219166.3219227; T. Mai et al.,
"Rock-Paper-Scissors, Differential Games and Biological Diversity", arXiv:1710.11249
(2017), Definition 3.1, Theorem 3.1 and Lemma 3.2,
https://doi.org/10.48550/arXiv.1710.11249. -/
public theorem_wanted ae_recurrent_coevolvingRockPaperScissors (n : ℕ) (hn : 2 ≤ n)
    (μ : ℝ) (hμ : 0 < μ) :
    ∀ᵐ z ∂relativeVolume n, InInterior (n + 1) z ∧
      (∃ y : ℝ → State (n + 1),
        Replicator.IsSolution (jointFitness (n + 1) μ) y ∧ y 0 = z) ∧
      ∀ y : ℝ → State (n + 1),
        Replicator.IsSolution (jointFitness (n + 1) μ) y → y 0 = z →
        (∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, 0 ≤ t ∧ T < t ∧ dist (y t) z < ε) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t →
          InInterior (n + 1) (y t) ∧ ∀ i, δ ≤ y t i) ∧
        (∀ q : State (n + 1), ¬Tendsto y atTop (𝓝 q))

end WantedExt.Biology.CoevolvingRockPaperScissorsWanted
