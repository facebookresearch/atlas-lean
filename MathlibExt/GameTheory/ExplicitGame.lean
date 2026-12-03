/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Size
public import MathlibExt.GameTheory.StrategicGame

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Explicit encodings of finite games with rational payoffs

A finite game is given explicitly by the number `n` of players, the number of pure strategies
of each player, and, for every player and every pure strategy profile, a rational payoff. Its
size is the sum of the binary lengths of these data under the convention below. Bimatrix games
are the
case `n = 2`. Succinct representations are out of scope.

Semantic notions are not redefined for explicit games. The realization
`ExplicitGame.toStrategicGame` casts the payoffs to `ℝ` and gives a `StrategicGame`; best
responses, pure Nash equilibria, expected payoffs and mixed Nash equilibria are those of
`StrategicGame` and of `MathlibExt.GameTheory.MixedNashExistence`, and for bimatrix games those
of `MathlibExt.GameTheory.LemkeHowsonWanted`.

## Size convention

* A natural number `m` has binary length `Nat.size m`, the length of Mathlib's binary encoding
  `Computability.encodeNat m` (zero bits for `m = 0`).
* A rational `q` is written in lowest terms `q.num / q.den` with `q.den > 0`, so `0` is `0 / 1`.
  Its size `ratBitLength q` is one sign bit plus `Nat.size |q.num|` plus `Nat.size q.den`.
* The header of a game is the binary length of `n` and of each strategy count; the payoff table
  is the sum of `ratBitLength` over all players and all pure profiles; the size of the game is
  header plus table. Field separators are not counted.
* The size of a game does not include a mixed profile or a tolerance: the input of a
  verification problem has its own size.

## Clause map

* E1, explicit data and size: `ExplicitGame`, `ExplicitGame.Strategy`, `ExplicitGame.Profile`,
  `ExplicitGame.ratBitLength`, `ExplicitGame.headerBitLength`, `ExplicitGame.tableBitLength`,
  `ExplicitGame.size`, `ExplicitGame.ratBitLength_zero`, `ExplicitGame.ratBitLength_neg`,
  `ExplicitGame.two_le_ratBitLength`, `ExplicitGame.card_profile`,
  `ExplicitGame.two_mul_card_le_tableBitLength`.
* E1, realization: `ExplicitGame.toStrategicGame`, `ExplicitGame.toStrategicGame_payoff`.
* E1, bimatrix games: `ExplicitBimatrix`, `ExplicitBimatrix.toExplicitGame`,
  `ExplicitBimatrix.toExplicitGame_payoff_zero`, `ExplicitBimatrix.toExplicitGame_payoff_one`,
  `ExplicitBimatrix.size`, `ExplicitBimatrix.size_eq`, `ExplicitBimatrix.realRowPayoff`,
  `ExplicitBimatrix.realColPayoff`.
The best-response (support) condition for these games is
`MathlibExt.GameTheory.MixedNashExistence.isMixedNash_iff_support` for the realization and
`MathlibExt.GameTheory.LemkeHowsonWanted.isBimatrixNash_iff` for the cast matrices; the test
module states both for explicit games.

## References

* R. Savani and B. von Stengel, *Hard-to-Solve Bimatrix Games*, Econometrica 74 (2006),
  397–429, Section 2, Lemma 1 (attributed there to Nash 1951).
* A. X. Jiang and K. Leyton-Brown, *Polynomial-time Computation of Exact Correlated Equilibrium
  in Compact Games*, Games Econ. Behav. (2015), Section 2 (representation sizes).
-/

@[expose] public section

namespace MathlibExt.GameTheory

/-! ### Clause E1: explicit rational games and their size -/

/-- **Explicit finite game with rational payoffs.** The number `numPlayers` of players, the
number `numStrategies i ≥ 1` of pure strategies of each player `i`, and for every player `i`
and every pure strategy profile `s` the rational payoff `payoff i s`. The players are
`Fin numPlayers`, the pure strategies of player `i` are `Fin (numStrategies i)`, and a pure
profile assigns to each player one of its pure strategies. -/
structure ExplicitGame where
  /-- The number of players; the players are `Fin numPlayers`. -/
  numPlayers : ℕ
  /-- The number of pure strategies of each player. -/
  numStrategies : Fin numPlayers → ℕ
  /-- Every player has at least one pure strategy. -/
  numStrategies_pos : ∀ i, 0 < numStrategies i
  /-- `payoff i s` is the payoff of player `i` at the pure profile `s`. -/
  payoff : (i : Fin numPlayers) → ((j : Fin numPlayers) → Fin (numStrategies j)) → ℚ

namespace ExplicitGame

/-- The pure strategies `Fin (numStrategies i)` of player `i` of an explicit game. -/
abbrev Strategy (G : ExplicitGame) (i : Fin G.numPlayers) : Type :=
  Fin (G.numStrategies i)

/-- The pure strategy profiles of an explicit game: one pure strategy for each player. -/
abbrev Profile (G : ExplicitGame) : Type :=
  (i : Fin G.numPlayers) → G.Strategy i

instance (G : ExplicitGame) (i : Fin G.numPlayers) : Nonempty (G.Strategy i) :=
  ⟨⟨0, G.numStrategies_pos i⟩⟩

/-- **Binary size of a rational number.** Writing `q` in lowest terms as `q.num / q.den` with
`q.den > 0` (so `0` is `0 / 1`), its size is one sign bit plus the binary lengths
`Nat.size |q.num|` and `Nat.size q.den`. -/
def ratBitLength (q : ℚ) : ℕ :=
  1 + q.num.natAbs.size + q.den.size

/-- **Header size of an explicit game.** The binary length of the number of players plus the
binary lengths of the numbers of pure strategies of all players. -/
def headerBitLength (G : ExplicitGame) : ℕ :=
  G.numPlayers.size + ∑ i, (G.numStrategies i).size

/-- **Payoff-table size of an explicit game.** The sum of `ratBitLength (payoff i s)` over all
players `i` and all pure profiles `s`. -/
def tableBitLength (G : ExplicitGame) : ℕ :=
  ∑ i, ∑ s : G.Profile, ratBitLength (G.payoff i s)

/-- **Size of an explicit game**: its header size plus its payoff-table size. Field separators
are not counted, and neither is any mixed profile or tolerance given together with the game. -/
def size (G : ExplicitGame) : ℕ :=
  G.headerBitLength + G.tableBitLength

/-- The rational `0`, written `0 / 1`, has size `2`: the sign bit and the one-bit denominator. -/
theorem ratBitLength_zero : ratBitLength 0 = 2 := by
  simp [ratBitLength]

/-- A rational and its negation have the same size. -/
theorem ratBitLength_neg (q : ℚ) : ratBitLength (-q) = ratBitLength q := by
  simp [ratBitLength, Int.natAbs_neg]

/-- Every rational number has size at least `2`. -/
theorem two_le_ratBitLength (q : ℚ) : 2 ≤ ratBitLength q := by
  have h : 0 < q.den.size := Nat.size_pos.2 q.den_pos
  simp only [ratBitLength]
  omega

/-- An explicit game has `∏ i, numStrategies i` pure profiles. -/
theorem card_profile (G : ExplicitGame) : Fintype.card G.Profile = ∏ i, G.numStrategies i := by
  simp [Profile, Fintype.card_pi]

/-- The payoff table of an explicit game has `numPlayers * ∏ i, numStrategies i` entries, each
of size at least `2`, so its size is at least twice that number. -/
theorem two_mul_card_le_tableBitLength (G : ExplicitGame) :
    2 * (G.numPlayers * ∏ i, G.numStrategies i) ≤ G.tableBitLength := by
  rw [← card_profile G]
  have hconst : (∑ _i : Fin G.numPlayers, ∑ _s : G.Profile, 2)
      = 2 * (G.numPlayers * Fintype.card G.Profile) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ac_rfl
  rw [← hconst]
  exact Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun s _ => two_le_ratBitLength _

/-- **Realization of an explicit game** as a `StrategicGame` with the same players and pure
strategies, whose payoffs are the rational payoffs cast to `ℝ`. -/
def toStrategicGame (G : ExplicitGame) : StrategicGame (Fin G.numPlayers) G.Strategy where
  payoff i s := (G.payoff i s : ℝ)
  strategy_nonempty i := ⟨⟨0, G.numStrategies_pos i⟩⟩

/-- The realization of an explicit game pays player `i` at the pure profile `s` the rational
payoff `payoff i s`, cast to `ℝ`. -/
@[simp]
theorem toStrategicGame_payoff (G : ExplicitGame) (i : Fin G.numPlayers) (s : G.Profile) :
    G.toStrategicGame.payoff i s = (G.payoff i s : ℝ) := by
  rfl

end ExplicitGame

/-- **Explicit bimatrix game with rational payoffs.** Two `rows × cols` rational matrices, with
`rows, cols ≥ 1`: `rowPayoff i j` and `colPayoff i j` are the payoffs of player 1 (who picks the
row `i`) and of player 2 (who picks the column `j`) at the pure profile `(i, j)`. -/
structure ExplicitBimatrix where
  /-- The number of pure strategies (rows) of player 1. -/
  rows : ℕ
  /-- The number of pure strategies (columns) of player 2. -/
  cols : ℕ
  /-- Player 1 has at least one pure strategy. -/
  rows_pos : 0 < rows
  /-- Player 2 has at least one pure strategy. -/
  cols_pos : 0 < cols
  /-- The payoff matrix of player 1. -/
  rowPayoff : Fin rows → Fin cols → ℚ
  /-- The payoff matrix of player 2. -/
  colPayoff : Fin rows → Fin cols → ℚ

namespace ExplicitBimatrix

/-- **View an explicit bimatrix game as a two-player explicit game:** the explicit game whose
player `0`
has the pure strategies `Fin rows` and payoffs `rowPayoff`, and whose player `1` has the pure
strategies `Fin cols` and payoffs `colPayoff`. -/
def toExplicitGame (G : ExplicitBimatrix) : ExplicitGame where
  numPlayers := 2
  numStrategies := ![G.rows, G.cols]
  numStrategies_pos := Fin.forall_fin_two.2 ⟨G.rows_pos, G.cols_pos⟩
  payoff i s := if i = 0 then G.rowPayoff (s 0) (s 1) else G.colPayoff (s 0) (s 1)

/-- In the explicit game of a bimatrix game, player `0` is paid `rowPayoff` at the row and
column chosen by the profile `s`. -/
theorem toExplicitGame_payoff_zero (G : ExplicitBimatrix) (s : G.toExplicitGame.Profile) :
    G.toExplicitGame.payoff (0 : Fin 2) s = G.rowPayoff (s (0 : Fin 2)) (s (1 : Fin 2)) := by
  simp [toExplicitGame]

/-- In the explicit game of a bimatrix game, player `1` is paid `colPayoff` at the row and
column chosen by the profile `s`. -/
theorem toExplicitGame_payoff_one (G : ExplicitBimatrix) (s : G.toExplicitGame.Profile) :
    G.toExplicitGame.payoff (1 : Fin 2) s = G.colPayoff (s (0 : Fin 2)) (s (1 : Fin 2)) := by
  simp [toExplicitGame]

/-- **Size of an explicit bimatrix game**: the size of its explicit game with `n = 2`. -/
def size (G : ExplicitBimatrix) : ℕ :=
  G.toExplicitGame.size

/-- The size of an explicit bimatrix game is the binary length of `2`, `rows` and `cols` plus
`ratBitLength` of every entry of both payoff matrices. -/
theorem size_eq (G : ExplicitBimatrix) :
    G.size = Nat.size 2 + G.rows.size + G.cols.size +
      ∑ i, ∑ j, (ExplicitGame.ratBitLength (G.rowPayoff i j) +
        ExplicitGame.ratBitLength (G.colPayoff i j)) := by
  have hnum : G.toExplicitGame.numPlayers = 2 := rfl
  have h0 : 0 < G.toExplicitGame.numPlayers := by omega
  have h1 : 1 < G.toExplicitGame.numPlayers := by omega
  have huniv : (Finset.univ : Finset (Fin G.toExplicitGame.numPlayers))
      = {⟨0, h0⟩, ⟨1, h1⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hcases : i.val = 0 ∨ i.val = 1 := by have hlt := i.isLt; omega
    rcases hcases with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  have hsplit : ∀ (T : Fin G.toExplicitGame.numPlayers → ℕ),
      (∑ i, T i) = T ⟨0, h0⟩ + T ⟨1, h1⟩ := by
    intro T
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_singleton]
  have d0 : (G.toExplicitGame.numStrategies ⟨0, h0⟩).size = G.rows.size := rfl
  have d1 : (G.toExplicitGame.numStrategies ⟨1, h1⟩).size = G.cols.size := rfl
  have hhead : (∑ i : Fin G.toExplicitGame.numPlayers, (G.toExplicitGame.numStrategies i).size)
      = G.rows.size + G.cols.size := by
    simp only [hsplit, d0, d1]
  have e0 : ∀ s : G.toExplicitGame.Profile,
      G.toExplicitGame.payoff ⟨0, h0⟩ s
        = G.rowPayoff (s (0 : Fin 2)) (s (1 : Fin 2)) := by
    intro s
    change G.toExplicitGame.payoff (0 : Fin 2) s = _
    exact toExplicitGame_payoff_zero G s
  have e1 : ∀ s : G.toExplicitGame.Profile,
      G.toExplicitGame.payoff ⟨1, h1⟩ s
        = G.colPayoff (s (0 : Fin 2)) (s (1 : Fin 2)) := by
    intro s
    change G.toExplicitGame.payoff (1 : Fin 2) s = _
    exact toExplicitGame_payoff_one G s
  have hrow : (∑ s : G.toExplicitGame.Profile,
        ExplicitGame.ratBitLength (G.rowPayoff (s (0 : Fin 2)) (s (1 : Fin 2))))
      = ∑ i, ∑ j, ExplicitGame.ratBitLength (G.rowPayoff i j) := by
    have h := Equiv.sum_comp
      (piFinTwoEquiv (fun i : Fin 2 => Fin ((![G.rows, G.cols] : Fin 2 → ℕ) i)))
      (fun p => ExplicitGame.ratBitLength (G.rowPayoff p.1 p.2))
    rw [Fintype.sum_prod_type] at h
    exact h
  have hcol : (∑ s : G.toExplicitGame.Profile,
        ExplicitGame.ratBitLength (G.colPayoff (s (0 : Fin 2)) (s (1 : Fin 2))))
      = ∑ i, ∑ j, ExplicitGame.ratBitLength (G.colPayoff i j) := by
    have h := Equiv.sum_comp
      (piFinTwoEquiv (fun i : Fin 2 => Fin ((![G.rows, G.cols] : Fin 2 → ℕ) i)))
      (fun p => ExplicitGame.ratBitLength (G.colPayoff p.1 p.2))
    rw [Fintype.sum_prod_type] at h
    exact h
  have htable : (∑ i : Fin G.toExplicitGame.numPlayers, ∑ s : G.toExplicitGame.Profile,
        ExplicitGame.ratBitLength (G.toExplicitGame.payoff i s))
      = ∑ i, ∑ j, (ExplicitGame.ratBitLength (G.rowPayoff i j) +
        ExplicitGame.ratBitLength (G.colPayoff i j)) := by
    simp only [hsplit, e0, e1, hrow, hcol, ← Finset.sum_add_distrib]
  simp only [size, ExplicitGame.size, ExplicitGame.headerBitLength, ExplicitGame.tableBitLength]
  rw [hhead, htable, hnum]
  ac_rfl

/-- The payoff matrix of player 1 with entries cast to `ℝ`. -/
def realRowPayoff (G : ExplicitBimatrix) : Fin G.rows → Fin G.cols → ℝ :=
  fun i j => (G.rowPayoff i j : ℝ)

/-- The payoff matrix of player 2 with entries cast to `ℝ`. -/
def realColPayoff (G : ExplicitBimatrix) : Fin G.rows → Fin G.cols → ℝ :=
  fun i j => (G.colPayoff i j : ℝ)

end ExplicitBimatrix

end MathlibExt.GameTheory
