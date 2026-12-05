/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FollowTheLeader
public import MathlibExt.GameTheory.FictitiousPlay.Robinson

/-!
# Fictitious play from zero scores follows Robinson's play rules

`Cslib.MachineLearning.FollowTheLeader.IsFictitiousPlay A row col` says that in every round each
player of the matrix game `A` best-responds to the cumulative payoffs of the previous rounds,
starting from no history, with ties broken arbitrarily.
`MathlibExt.GameTheory.FictitiousPlay.IsRobinsonPlay A U V row col` says that the play `row`,
`col` follows *Robinson's play rules* with explicit score vectors `U`, `V`: in every round each
player chooses a best response to its current score vector (ties broken arbitrarily), and both
score vectors are then updated simultaneously, as in Robinson's Definition 1. The initial score
vectors are arbitrary. Robinson's Definition 1 also asks that the initial extrema be equal,
`min U 0 = max V 0`; `IsRobinsonPlay` does not.

With the cumulative payoffs from zero as score vectors the two notions coincide: the column scores
are `cumLoss (fun s j => A (row s) j) t j = ∑_{s < t} A (row s) j`, the cumulative payoff to the row
player against a fixed column `j`, which the column player minimizes, and the row scores are
`cumLoss (fun s i => A i (col s)) t i = ∑_{s < t} A i (col s)`, which the row player maximizes. Both
are `0` at time `0`, so a fictitious play from zero scores, together with these score vectors, also
has equal initial extrema and is a vector system in the sense of Robinson's Definition 1. Robinson's
theorem therefore applies: along fictitious play from zero scores, the normalized minimal column
score and maximal row score both converge to the value of the game. Equivalently, both players
following the leader in a finite zero-sum matrix game learn its value. Nothing is claimed about the
actions themselves.

## Main results

* `isRobinsonPlay_iff_isFictitiousPlay`: a play is fictitious play exactly when it follows
  Robinson's play rules with its cumulative payoffs from zero as score vectors;
  `isFictitiousPlay_of_isRobinsonPlay`: every play that follows Robinson's play rules with zero
  initial scores is fictitious play.
* `IsFictitiousPlay.tendsto_value`: Robinson's theorem for fictitious play from zero scores.

## References

* J. Robinson, *An iterative method of solving a game*, Ann. of Math. (2) 54 (1951), 296–301,
  Definition 1 and the Theorem on p. 297.
-/

@[expose] public section

namespace Cslib.MachineLearning.FollowTheLeader

open Finset Filter Topology
open MathlibExt.GameTheory.FictitiousPlay
open MathlibExt.GameTheory.ZeroSumLP (matrixGameValue)

variable {m n : ℕ}

/-- **Fictitious play from zero scores follows Robinson's play rules.** A play is fictitious play
exactly when, with its cumulative payoff sequences from zero as score vectors, each player's
choice is a best response to its current scores in every round (the scores then satisfy the
simultaneous update of Robinson's Definition 1 automatically). -/
theorem isRobinsonPlay_iff_isFictitiousPlay (A : Matrix (Fin m) (Fin n) ℝ) (row : ℕ → Fin m)
    (col : ℕ → Fin n) :
    IsRobinsonPlay A (cumLoss fun s j => A (row s) j) (cumLoss fun s i => A i (col s)) row col ↔
      IsFictitiousPlay A row col := by
  constructor
  · intro h t
    exact ⟨fun k => h.row_best t k, fun l => h.col_best t l⟩
  · intro h
    exact ⟨fun t i => (h t).1 i, fun t j => (h t).2 j,
      fun t j => cumLoss_succ _ t j, fun t i => cumLoss_succ _ t i⟩

/-- Conversely, every play that follows Robinson's play rules (best responses to the current
scores, simultaneous update) from zero initial score vectors is fictitious play. -/
theorem isFictitiousPlay_of_isRobinsonPlay {A : Matrix (Fin m) (Fin n) ℝ} {U : ℕ → Fin n → ℝ}
    {V : ℕ → Fin m → ℝ} {row : ℕ → Fin m} {col : ℕ → Fin n} (h : IsRobinsonPlay A U V row col)
    (hU : U 0 = 0) (hV : V 0 = 0) : IsFictitiousPlay A row col := by
  have hU' : ∀ t, U t = cumLoss (fun s j => A (row s) j) t := fun t => funext fun j => by
    rw [(h.upTo t).U_eq_add_sum le_rfl j, hU]
    simp [cumLoss]
  have hV' : ∀ t, V t = cumLoss (fun s i => A i (col s)) t := fun t => funext fun i => by
    rw [(h.upTo t).V_eq_add_sum le_rfl i, hV]
    simp [cumLoss]
  refine (isRobinsonPlay_iff_isFictitiousPlay A row col).1 ?_
  have hUe : U = cumLoss fun s j => A (row s) j := funext hU'
  have hVe : V = cumLoss fun s i => A i (col s) := funext hV'
  exact hUe ▸ hVe ▸ h

/-- **Robinson's theorem for fictitious play from zero scores.** In a finite matrix game with at
least one row and one column, along simultaneous fictitious play from no history (arbitrary
tie-breaking), the normalized minimal column score and the normalized maximal row score both
converge to the value of the game. -/
theorem IsFictitiousPlay.tendsto_value {A : Matrix (Fin m) (Fin n) ℝ} {row : ℕ → Fin m}
    {col : ℕ → Fin n} (h : IsFictitiousPlay A row col) :
    Tendsto (fun t : ℕ => univ.inf' ⟨col 0, mem_univ _⟩ (cumLoss (fun s j => A (row s) j) t) / t)
        atTop (𝓝 (matrixGameValue A)) ∧
      Tendsto (fun t : ℕ => univ.sup' ⟨row 0, mem_univ _⟩ (cumLoss (fun s i => A i (col s)) t) / t)
        atTop (𝓝 (matrixGameValue A)) :=
  ((isRobinsonPlay_iff_isFictitiousPlay A row col).2 h).robinson (by
    have hU : cumLoss (fun s j => A (row s) j) 0 = fun _ => 0 := funext fun _ => by simp [cumLoss]
    have hV : cumLoss (fun s i => A i (col s)) 0 = fun _ => 0 := funext fun _ => by simp [cumLoss]
    rw [hU, hV]
    exact (inf'_const _ _).trans (sup'_const _ _).symm)

end Cslib.MachineLearning.FollowTheLeader

end
