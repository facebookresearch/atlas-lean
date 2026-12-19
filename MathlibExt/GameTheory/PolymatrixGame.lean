/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.GameTheory.NormalForm

/-!
# Polymatrix games

A player's cost is the sum of the costs from the bimatrix games it plays with the other
players. The two players in a pair need not bear the same cost. Noninteracting pairs can be
represented by zero matrices. Costs are minimized, so the associated strategic game's payoffs
are the negatives of the costs.

## References

* J. T. Howson, Jr., "Equilibria of Polymatrix Games", Management Science 18 (1972), 312–318.
* A. Deligkas, J. Fearnley, R. Savani, and P. Spirakis, "Computing Approximate Nash Equilibria
  in Polymatrix Games", Algorithmica 77 (2017), 487–514, Section 2.
-/

@[expose] public section

namespace MathlibExt.GameTheory

/-- A polymatrix game on a finite player type `ι` with finite nonempty strategy types `S i`.
For each ordered pair of distinct players `i, j`, a real matrix gives the cost to `i` as a
function of the strategies of `i` and `j`, in that order. At a pure profile, a player's cost is
its sum of these entries over all other players. In a symmetric polymatrix game the two
matrices for each pair are transposes. A bimatrix game is the two-player case. -/
structure PolymatrixGame (ι : Type*) (S : ι → Type*) [Finite ι] [∀ i, Finite (S i)] where
  /-- The cost to player `i` from its interaction with a distinct player `j`. -/
  pairCost : ∀ i j, i ≠ j → S i → S j → ℝ
  /-- Each player can choose at least one strategy. -/
  strategy_nonempty : ∀ i, Nonempty (S i)

namespace PolymatrixGame

section Symmetry

variable {ι : Type*} {S : ι → Type*} [Finite ι] [∀ i, Finite (S i)]

/-- A polymatrix game is symmetric when each pair of players bears the same cost in their
interaction: the two directed cost matrices are transposes of each other. -/
def IsSymmetric (G : PolymatrixGame ι S) : Prop :=
  ∀ i j (h : i ≠ j) (a : S i) (b : S j), G.pairCost i j h a b = G.pairCost j i h.symm b a

end Symmetry

section StrategicGame

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Finite (S i)]
variable (G : PolymatrixGame ι S)

/-- The cost of player `i` at a pure strategy profile: sum its pairwise costs over opponents,
with no contribution from `i` itself. -/
def cost (i : ι) (s : ∀ j, S j) : ℝ :=
  ∑ j, if h : i ≠ j then G.pairCost i j h (s i) (s j) else 0

/-- Regard a polymatrix game as a strategic game with payoff equal to negative cost. -/
def toStrategicGame : StrategicGame ι S := StrategicGame.ofCost G.cost G.strategy_nonempty

/-- The cost of the associated strategic game is the sum of the pairwise costs. -/
@[simp] theorem toStrategicGame_cost : G.toStrategicGame.cost = G.cost :=
  StrategicGame.cost_ofCost _ _

end StrategicGame

section Bimatrix

variable {S : Bool → Type*} [∀ i, Finite (S i)]

/-- A bimatrix game in cost form is a polymatrix game with two players. Both input matrices
use the row player's strategy first. The column player's pair cost thus uses the transpose
of `B`. Player `false` is the row player and player `true` is the column player. -/
def ofBimatrix (A B : S false → S true → ℝ) (hS : ∀ i, Nonempty (S i)) :
    PolymatrixGame Bool S where
  pairCost
    | false, true, _ => A
    | true, false, _ => Function.swap B
    | false, false, h => False.elim (h rfl)
    | true, true, h => False.elim (h rfl)
  strategy_nonempty := hS

variable (A B : S false → S true → ℝ) (hS : ∀ i, Nonempty (S i)) (s : ∀ i, S i)

/-- The row player's cost is its entry in the first matrix. -/
@[simp] theorem cost_ofBimatrix_false :
    (ofBimatrix A B hS).cost false s = A (s false) (s true) := by
  simp [cost, ofBimatrix]

/-- The column player's cost is its entry in the second matrix, with the same row/column
ordering as the first matrix. -/
@[simp] theorem cost_ofBimatrix_true :
    (ofBimatrix A B hS).cost true s = B (s false) (s true) := by
  simp [cost, ofBimatrix, Function.swap]

variable [Fintype (S false)] [Fintype (S true)]

open Convexity LemkeHowsonWanted in
/-- Pure Nash equilibria of the two-player polymatrix game are exactly the pure profiles that
are bimatrix Nash equilibria for the negated matrices (which are payoffs, not costs). -/
theorem isNash_ofBimatrix_iff : (ofBimatrix A B hS).toStrategicGame.IsNash s ↔
    IsBimatrixNash (fun a b => -A a b) (fun a b => -B a b)
      (StdSimplex.single (s false)) (StdSimplex.single (s true)) := by
  classical
  have hsingle (C : S false → S true → ℝ) (a : S false) (b : S true) :
      bilinPayoff C (StdSimplex.single a) (StdSimplex.single b) = C a b := by
    simp [bilinPayoff_eq_left, Finsupp.single_apply, ite_mul, mul_ite]
  rw [StrategicGame.isNash_iff_update_le, isBimatrixNash_iff_forall_pure_deviation_le]
  simp [Bool.forall_bool, toStrategicGame, StrategicGame.ofCost, hsingle, Function.update_of_ne]

end Bimatrix

end PolymatrixGame

end MathlibExt.GameTheory
