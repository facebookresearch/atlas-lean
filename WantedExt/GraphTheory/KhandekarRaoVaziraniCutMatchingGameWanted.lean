/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.GraphTheory.CutMatchingGame

/-!
# Random-projection strategies for the cut-matching game

This module states the random-projection cut strategy and the potential-reduction and mixing
claims printed in Khandekar, Rao and Vazirani's analysis of the cut-matching game.
-/

@[expose] public section

namespace WantedExt.GraphTheory.KhandekarRaoVaziraniCutMatchingGame

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Independent Gaussian vectors, one for each round. Centering and normalizing each vector gives
the source's random unit direction orthogonal to the all-ones vector.

The Gaussian realization is this module's: the source chooses a uniformly random unit vector
orthogonal to the all-ones vector, and centering and normalizing a standard Gaussian vector gives
that law, a standard fact the source does not state.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, FINDBISECTION, printed p. 387. -/
abbrev ProjectionSeed (n : ℕ) := ℕ → Fin n → ℝ

/-- The product law of independent standard Gaussian coordinates in every round. After centering
and normalizing, this realizes the uniform law on the unit sphere orthogonal to the all-ones
vector used by FINDBISECTION.

The Gaussian realization is this module's: the source chooses a uniformly random unit vector
orthogonal to the all-ones vector, and centering and normalizing a standard Gaussian vector gives
that law, a standard fact the source does not state.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, FINDBISECTION, printed p. 387. -/
noncomputable def randomProjectionSeedLaw (n : ℕ) : Measure (ProjectionSeed n) :=
  Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin n => gaussianReal 0 1

instance instIsProbabilityMeasureRandomProjectionSeedLaw (n : ℕ) :
    IsProbabilityMeasure (randomProjectionSeedLaw n) := by
  unfold randomProjectionSeedLaw
  infer_instance

/-- Center and normalize a Gaussian vector. Outside the null event on which the centered vector
vanishes, this is a unit vector orthogonal to the all-ones vector.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, FINDBISECTION, printed p. 387. -/
noncomputable def randomProjectionDirection {n : ℕ} (z : Fin n → ℝ) : Fin n → ℝ :=
  let mean := (n : ℝ)⁻¹ * ∑ i, z i
  let centered := fun i => z i - mean
  let length := Real.sqrt (∑ i, centered i ^ 2)
  fun i => centered i / length

open Classical in
/-- The partner of `v` in the matching of round `round`: some vertex `w` joined to `v` by an edge
of that round, or `v` itself when there is none.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, Section 3 and the natural random-walk matrices, printed pp. 386–387. -/
noncomputable def roundMate {n : ℕ} (H : State (Fin n)) (round : ℕ) (v : Fin n) :
    Fin n :=
  if h : ∃ w x, H.IsLink (round, x) v w then h.choose else v

/-- The first `t` rounds of lazy matching steps applied to a function on the vertices: each step
replaces the value at `v` by the average of the values at `v` and at its partner in that round
(`roundMate`).

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, Section 3 and the natural random-walk matrices, printed pp. 386–387. -/
noncomputable def applyMatchingRounds {n : ℕ} (H : State (Fin n)) :
    ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, f => f
  | t + 1, f =>
      let previous := applyMatchingRounds H t f
      fun v => (previous v + previous (roundMate H (t + 1) v)) / 2

/-- The probability of the natural lazy walk being at `v` after the first `t` round matchings,
when it starts at `u`. Each matching step stays put with probability `1 / 2` and crosses the
matching edge with probability `1 / 2`.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, Section 3 and the natural random-walk matrices, printed pp. 386–387. -/
noncomputable def randomWalkProbability {n : ℕ} (H : State (Fin n)) (t : ℕ)
    (u v : Fin n) : ℝ :=
  applyMatchingRounds H t (fun w => if w = u then 1 else 0) v

/-- The total squared distance of the walk distributions from the uniform distribution.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, the potential `ψ(t)` in Section 3, printed pp. 386–387. -/
noncomputable def randomWalkPotential (n : ℕ) (t : ℕ) (H : State (Fin n)) : ℝ :=
  ∑ u, ∑ v, (randomWalkProbability H t u v - (n : ℝ)⁻¹) ^ 2

/-- The round matchings form a mixing sequence when every entry of the natural-walk transition
matrix is at least `1 / (2n)`.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, definition of a mixing sequence and its expansion consequence, printed p. 386. -/
def IsMixing (n : ℕ) (t : ℕ) (H : State (Fin n)) : Prop :=
  ∀ u v, (2 * (n : ℝ))⁻¹ ≤ randomWalkProbability H t u v

/-- The lower half of the vertices for a score: order the vertices by score, breaking ties by
vertex label, and take the first `n / 2`.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, FINDBISECTION, printed p. 387. -/
noncomputable def lowerHalf (n : ℕ) (score : Fin n → ℝ) : Bisection (Fin n) n := by
  classical
  let ordered := (Finset.univ.toList).insertionSort
    (fun u v => toLex (score u, u) ≤ toLex (score v, v))
  have hperm : List.Perm ordered (Finset.univ : Finset (Fin n)).toList := by
    dsimp only [ordered]
    exact List.perm_insertionSort _ _
  have hnodup : ordered.Nodup :=
    hperm.nodup_iff.mpr (Finset.nodup_toList _)
  refine ⟨(ordered.take (n / 2)).toFinset, ?_⟩
  rw [List.toFinset_card_of_nodup (hnodup.sublist (List.take_sublist _ _)), List.length_take,
    hperm.length_eq]
  simp only [Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  omega

/-- FINDBISECTION as a cut-player strategy. In round `t`, apply the previous matching matrices to
a fresh centered, normalized Gaussian direction, order vertices by the resulting projections
(with vertex labels only breaking ties), and take the lower half.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, FINDBISECTION, printed p. 387. -/
noncomputable def randomProjectionCutPlayer (n : ℕ) (seed : ProjectionSeed n) :
    CutPlayer (Fin n) n := fun t H =>
  lowerHalf n (applyMatchingRounds H (t - 1) (randomProjectionDirection (seed t)))

/-- **Expected potential reduction.** There is a positive constant `c` such that, for every
even `n ≥ 2`, every matching-player strategy, every round `t` and every choice of the earlier
rounds' directions, the expected random-walk potential after round `t + 1`, averaged over that
round's fresh Gaussian direction alone, is at most `1 - c / log n` times the potential after
round `t`.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, Lemmas 3.1–3.3 and their expected-reduction conclusion, printed pp. 386–387. -/
public theorem_wanted randomProjection_expectedPotentialDrop :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n T : ℕ) (heven : Even n) (hn : 2 ≤ n)
        (response : MatchingPlayer (Fin n) n) (t : Fin T),
        let game := cutMatchingGame (Fin n) n T (Fintype.card_fin n) heven hn
        ∀ seed : ProjectionSeed n,
          (∫ z, randomWalkPotential n (t.val + 1)
              (game.run (randomProjectionCutPlayer n (Function.update seed (t.val + 1) z))
                response t.succ)
              ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ≤
            (1 - c / Real.log n) *
              randomWalkPotential n t.val
                (game.run (randomProjectionCutPlayer n seed) response t.castSucc)

/-- **High-probability mixing in logarithmic-squared rounds.** For every positive failure
exponent `c`, there is a positive constant `C` such that, against every matching-player strategy,
after `C * (⌊log₂ n⌋ + 1)²` rounds the random-projection strategy produces a mixing sequence and a
terminal multigraph of edge expansion at least `1 / 2` with probability at least `1 - n⁻ᶜ`.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, the mixing criterion, printed p. 386, FINDBISECTION and Lemmas 3.1–3.3, printed p. 387,
and the high-probability `O(log² n)` conclusion, printed p. 388. -/
public theorem_wanted randomProjection_mixesInLogSquaredRounds :
    ∀ c : ℕ, 0 < c → ∃ C : ℕ, 0 < C ∧
      ∀ (n : ℕ) (heven : Even n) (hn : 2 ≤ n),
        let T := C * (Nat.log 2 n + 1) ^ 2
        let game := cutMatchingGame (Fin n) n T (Fintype.card_fin n) heven hn
        ∀ response : MatchingPlayer (Fin n) n,
          1 - ((n : ℝ) ^ c)⁻¹ ≤
            (randomProjectionSeedLaw n).real {seed |
              let H := game.run (randomProjectionCutPlayer n seed) response (Fin.last T)
              IsMixing n T H ∧ (1 : ℝ) / 2 ≤ edgeExpansion n H}

end WantedExt.GraphTheory.KhandekarRaoVaziraniCutMatchingGame
