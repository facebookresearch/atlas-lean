/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SupportEnumeration
public import MathlibExt.GameTheory.DiagonalTwoOneGame
public import MathlibExt.GameTheory.ZeroSumLP
import Mathlib.Tactic

/-!
# Exercises, weeks 9–11 and 14: matrix-game certificates and support enumeration

Worked instances for `ZeroSumLP`, `ZeroSumOptimal`, `LemkeHowson` and `SupportEnumeration`. The
general results they use (LP certificates and bounds, the characterization of optimal strategies,
constant payoff shifts, decidability of support systems and the levels as expected payoffs) are
in those modules.

## Week 9: a one-row zero-sum game

* `oneRow`: the `1 × 2` matrix `[[3, -1]]`; the row player maximizes, the column player
  minimizes. `oneRowTable` is the same table as a payoff function.
* `oneRow_certificate`, `matrixGameValue_oneRow`: the value is `-1`, a negative number, with
  the only row strategy maximin and "right" minimax; `oneRow_payoff` is the payoff `3q₀ - q₁`.
* `isMinimaxStrategy_oneRow_iff`: the column's optimal strategy is exactly "right".
* `oneRow_isBimatrixNash_iff`, `oneRow_generalSum_payoff`, `oneRow_zeroSumPair_not_isBimatrixNash`:
  with the same table as both players' payoffs (general sum), the column plays "left", the row
  earns `3`, and the zero-sum optimal pair is not an equilibrium.

## Week 10: primal and dual certificates

* `oneRowLower`, `oneRowUpperLeft`: row- and column-feasible points of `[[3, -1]]`.
* `oneRow_separated_bounds`, `oneRow_one_sided_bounds`: feasible bounds `-2 < 3` and `-1 < 3`
  bracket the value; neither, or only one, is optimal.
* `oneRow_optimal_negative_part`: the negative value forces the negative part of the split.

## Week 11: support enumeration

* `supportPairs_two_two` (kernel evaluation of the order), `length_supportPairs_two_three`.
* `matchingPennies_feasible_iff`: of the nine pairs only the full one is feasible.
* `degenerate`: the rational matrix `[[1, 1], [0, 0]]`, used as both payoff matrices.
  `degenerate_isBimatrixNash_iff`: the equilibria are "top" against every column mixture.
  `degenerate_infeasible_of_bottom_mem`: no system with the bottom row in the row support is
  feasible. `degenerate_system_top_univ`, `degenerate_top_uniform`: the unequal supports
  `({top}, univ)` are feasible and certify top against the uniform column mixture.
  `degenerate_not_isNondegenerate`: top has one action in its support but two best replies.
* `degenerateOracle_lawful`, `supportEnumeration_degenerate`: a fixture oracle proved lawful at
  this game (not an arbitrary feasibility oracle) and the kernel-evaluated enumeration;
  `degenerate_enumeration_sound_complete` applies soundness and completeness under those laws.
* `asymA`, `asymB`, `asym_supportSystem`, `asym_certificate`, `asym_third_column_strict`: a
  `2 × 3` general-sum certificate with an off-support column that is strictly worse.

## Week 14: the shift by `-3`

* `capstoneShifted_certificate`, `capstone_value_of_shift`, `capstone_optimal_iff_shifted`,
  `capstone_shift_isMixedNash`: the table `[[2, 0], [0, 1]]` shifted by `-3` has value `-7/3`
  with the mix `(1/3, 2/3)` for both players; the shift theorems recover the value `2/3`, the
  same optimal sets and the same equilibria.

Restricted partial result: the theorems here certify specific rational witnesses through
`SupportSystem.ratCast` and `SupportSystem.exists_isBimatrixNash`. Algorithmic statements use an
oracle only together with a proof that the oracle is lawful at the game in question.
-/

public section

namespace MathlibExtTest.GameTheory.MatrixCertificateExercises

open Convexity Matrix
open MathlibExt.GameTheory
open MathlibExt.GameTheory.ZeroSumLP MathlibExt.GameTheory.ZeroSumOptimal
open MathlibExt.GameTheory.SupportEnumeration MathlibExt.GameTheory.LemkeHowsonWanted
open MathlibExt.GameTheory.MixedNashExistence (IsMixedNash)

/-! ### Week 9: the one-row game `[[3, -1]]` -/

/-- The `1 × 2` zero-sum game `[[3, -1]]`: the row player has one action and maximizes, the
column player chooses "left" (`0`) or "right" (`1`) and minimizes. -/
def oneRow : Matrix (Fin 1) (Fin 2) ℝ := !![3, -1]

/-- The same table as a plain payoff function, for bimatrix statements. -/
def oneRowTable : Fin 1 → Fin 2 → ℝ := fun i j => oneRow i j

/-- Every mixed strategy over a single action is the point mass. -/
private theorem weights_fin_one (p : StdSimplex ℝ (Fin 1)) : p.weights 0 = 1 := by
  have h := p.total_of_fintype
  rwa [Fin.sum_univ_one] at h

/-- The only row strategy guarantees `-1`, and "right" concedes `-1`. -/
theorem oneRow_certificate :
    matrixGameValue oneRow = -1 ∧ IsMaximinStrategy oneRow (StdSimplex.single 0) ∧
      IsMinimaxStrategy oneRow (StdSimplex.single 1) := by
  apply matrixGameValue_eq_of_certificate
  · intro j
    fin_cases j <;>
      norm_num [oneRow, Matrix.vecMul, dotProduct, StdSimplex.weights_single, Fin.sum_univ_one]
  · intro i
    fin_cases i
    norm_num [oneRow, Matrix.mulVec, dotProduct, StdSimplex.weights_single, Fin.sum_univ_two]

/-- The value of `[[3, -1]]` is `-1`: the minimizing column picks the right entry. -/
theorem matrixGameValue_oneRow : matrixGameValue oneRow = -1 :=
  oneRow_certificate.1

/-- The row payoff against a column mixture `q` is `3 q₀ - q₁`, whatever the (only) row
strategy. -/
theorem oneRow_payoff (p : StdSimplex ℝ (Fin 1)) (q : StdSimplex ℝ (Fin 2)) :
    p.weights ⬝ᵥ (oneRow *ᵥ q.weights) = 3 * q.weights 0 - q.weights 1 := by
  simp only [dotProduct, Fin.sum_univ_one, weights_fin_one, one_mul, Matrix.mulVec,
    Fin.sum_univ_two, oneRow]
  simp
  ring

/-- **The minimizer is "right", and only "right".** A column strategy is minimax iff it puts
no weight on the left entry. -/
theorem isMinimaxStrategy_oneRow_iff (q : StdSimplex ℝ (Fin 2)) :
    IsMinimaxStrategy oneRow q ↔ q = StdSimplex.single 1 := by
  constructor
  · intro h
    have hval : (⨅ q' : StdSimplex ℝ (Fin 2), ⨆ p : StdSimplex ℝ (Fin 1),
        p.weights ⬝ᵥ (oneRow *ᵥ q'.weights)) = -1 := by
      rw [← matrixGame_minimax Nat.one_pos (by norm_num) oneRow]
      exact matrixGameValue_oneRow
    have hconst : (⨆ p : StdSimplex ℝ (Fin 1), p.weights ⬝ᵥ (oneRow *ᵥ q.weights)) =
        3 * q.weights 0 - q.weights 1 := by
      simp only [oneRow_payoff]
      exact ciSup_const
    rw [IsMinimaxStrategy, hval, hconst] at h
    have hsum := q.total_of_fintype
    rw [Fin.sum_univ_two] at hsum
    have h0 : q.weights 0 = 0 := by linarith
    have h1 : q.weights 1 = 1 := by linarith
    refine StdSimplex.ext (Finsupp.ext fun j => ?_)
    fin_cases j <;> simp [StdSimplex.weights_single, h0, h1]
  · rintro rfl
    exact oneRow_certificate.2.2

/-- **General-sum contrast.** If the column player also receives `[[3, -1]]` (and maximizes it),
the equilibria are exactly the profiles in which the column plays "left". -/
theorem oneRow_isBimatrixNash_iff (σ : StdSimplex ℝ (Fin 1)) (τ : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash oneRowTable oneRowTable σ τ ↔ τ.weights 1 = 0 := by
  rw [isBimatrixNash_iff]
  simp only [bestResponses₁, bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, hcol⟩
    by_contra h
    have := hcol 1 h 0
    simp [oneRowTable, oneRow] at this
    norm_num at this
  · intro h
    refine ⟨fun i _ i' => by fin_cases i; fin_cases i'; exact le_rfl, fun j hj j' => ?_⟩
    fin_cases j
    · fin_cases j' <;> norm_num [oneRowTable, oneRow]
    · exact absurd h hj

/-- In the general-sum version the row player earns `3` at every equilibrium, not the zero-sum
value `-1`. -/
theorem oneRow_generalSum_payoff (σ : StdSimplex ℝ (Fin 1)) (τ : StdSimplex ℝ (Fin 2))
    (h : IsBimatrixNash oneRowTable oneRowTable σ τ) : bilinPayoff oneRowTable σ τ = 3 := by
  have h1 := (oneRow_isBimatrixNash_iff σ τ).1 h
  have hsum := τ.total_of_fintype
  rw [Fin.sum_univ_two] at hsum
  rw [bilinPayoff_eq_left]
  simp [Fin.sum_univ_two, oneRowTable, oneRow, h1]
  linarith

/-- The zero-sum optimal pair (the row's only action, column "right") is not an equilibrium of
the general-sum game with the same table for both players. -/
theorem oneRow_zeroSumPair_not_isBimatrixNash :
    ¬ IsBimatrixNash oneRowTable oneRowTable (StdSimplex.single 0) (StdSimplex.single 1) := by
  rw [oneRow_isBimatrixNash_iff]
  simp [StdSimplex.weights_single]

/-! ### Week 10: separated bounds need not be optimal -/

/-- The row-feasible point with the only row strategy and level `t`. -/
noncomputable def oneRowLower (t : ℝ) : Fin 3 → ℝ :=
  splitLift (StdSimplex.single (0 : Fin 1) : StdSimplex ℝ (Fin 1)).weights t

/-- The column-feasible point with column "left" and level `u`. -/
noncomputable def oneRowUpperLeft (u : ℝ) : Fin 4 → ℝ :=
  splitLift (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2)).weights u

theorem oneRowLower_feasible {t : ℝ} (ht : t ≤ -1) : IsRowLPFeasible oneRow (oneRowLower t) := by
  apply isRowLPFeasible_splitLift
  intro j
  fin_cases j <;>
    norm_num [oneRow, Matrix.vecMul, dotProduct, StdSimplex.weights_single] <;> linarith

theorem oneRowUpperLeft_feasible {u : ℝ} (hu : 3 ≤ u) :
    IsColLPFeasible oneRow (oneRowUpperLeft u) := by
  apply isColLPFeasible_splitLift
  intro i
  fin_cases i
  norm_num [oneRow, Matrix.mulVec, dotProduct, StdSimplex.weights_single, Fin.sum_univ_two]
  linarith

/-- **Separated feasible bounds.** The lower bound `-2` and the upper bound `3` are feasible and
bracket the value `-1`, but neither point is optimal. -/
theorem oneRow_separated_bounds :
    IsRowLPFeasible oneRow (oneRowLower (-2)) ∧ IsColLPFeasible oneRow (oneRowUpperLeft 3) ∧
      splitObjective 1 ⬝ᵥ oneRowLower (-2) = -2 ∧ splitObjective 2 ⬝ᵥ oneRowUpperLeft 3 = 3 ∧
      -2 ≤ matrixGameValue oneRow ∧ matrixGameValue oneRow ≤ 3 ∧
      ¬ IsRowLPOptimal oneRow (oneRowLower (-2)) ∧
      ¬ IsColLPOptimal oneRow (oneRowUpperLeft 3) := by
  have hx := oneRowLower_feasible (t := -2) (by norm_num)
  have hy := oneRowUpperLeft_feasible (u := 3) le_rfl
  have ox : splitObjective 1 ⬝ᵥ oneRowLower (-2) = -2 := splitObjective_dotProduct_splitLift _ _
  have oy : splitObjective 2 ⬝ᵥ oneRowUpperLeft 3 = 3 := splitObjective_dotProduct_splitLift _ _
  refine ⟨hx, hy, ox, oy, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · exact ox ▸ rowObjective_le_value Nat.one_pos (by norm_num) hx
  · exact oy ▸ value_le_colObjective Nat.one_pos (by norm_num) hy
  · have := h.objective_eq
    rw [ox, matrixGameValue_oneRow] at this
    norm_num at this
  · have := h.objective_eq
    rw [oy, matrixGameValue_oneRow] at this
    norm_num at this

/-- **One-sided optimality.** With the optimal lower bound `-1` and the feasible upper bound `3`,
the row point is optimal and the column point is not: feasible separated bounds need not both
be optimal, even when one of them is. -/
theorem oneRow_one_sided_bounds :
    IsRowLPOptimal oneRow (oneRowLower (-1)) ∧ IsColLPFeasible oneRow (oneRowUpperLeft 3) ∧
      ¬ IsColLPOptimal oneRow (oneRowUpperLeft 3) := by
  have hy' : IsColLPFeasible oneRow
      (splitLift (StdSimplex.single (1 : Fin 2) : StdSimplex ℝ (Fin 2)).weights (-1)) := by
    apply isColLPFeasible_splitLift
    intro i
    fin_cases i
    norm_num [oneRow, Matrix.mulVec, dotProduct, StdSimplex.weights_single, Fin.sum_univ_two]
  refine ⟨(optimal_of_feasible_of_objective_eq (oneRowLower_feasible le_rfl) hy'
      (by rw [oneRowLower, splitObjective_dotProduct_splitLift,
        splitObjective_dotProduct_splitLift])).1,
    oneRowUpperLeft_feasible le_rfl, fun h => ?_⟩
  have := h.objective_eq
  rw [oneRowUpperLeft, splitObjective_dotProduct_splitLift, matrixGameValue_oneRow] at this
  norm_num at this

/-- **The signed split is used.** Every optimal row point `(p, r, s)` of `[[3, -1]]` has
`s ≥ 1`: the value `-1` is the objective `r - s` with `r ≥ 0`. -/
theorem oneRow_optimal_negative_part {x : Fin 3 → ℝ} (hx : IsRowLPOptimal oneRow x) :
    1 ≤ x (Fin.natAdd 1 (1 : Fin 2)) := by
  have h := hx.objective_eq
  rw [splitObjective_dotProduct, matrixGameValue_oneRow] at h
  have := hx.1.1 (Fin.natAdd 1 (0 : Fin 2))
  linarith

/-! ### Week 11: support enumeration -/

/-- The nine support pairs of a `2 × 2` game, in enumeration order. -/
theorem supportPairs_two_two : supportPairs 2 2 =
    [({0}, {0}), ({0}, {1}), ({0}, Finset.univ), ({1}, {0}), ({1}, {1}), ({1}, Finset.univ),
      (Finset.univ, {0}), (Finset.univ, {1}), (Finset.univ, Finset.univ)] := by
  decide +kernel

/-- A `2 × 3` game has `3 * 7 = 21` support pairs. -/
theorem length_supportPairs_two_three : (supportPairs 2 3).length = 21 := by
  rw [length_supportPairs]; norm_num

/-! #### Matching pennies -/

/-- **Only the full support pair of matching pennies is feasible.** Of the nine enumerated
pairs (and of all pairs of finsets), the support system has a real solution exactly at
`(univ, univ)`. -/
theorem matchingPennies_feasible_iff (p : Finset (Fin 2) × Finset (Fin 2)) :
    (∃ x y u v, SupportSystem (realMatrix matchingPenniesA) (realMatrix matchingPenniesB)
      p.1 p.2 x y u v) ↔ p = (Finset.univ, Finset.univ) := by
  constructor
  · rintro ⟨x, y, u, v, h⟩
    by_contra hne
    have hnone : matchingPenniesOracle matchingPenniesA matchingPenniesB p.1 p.2 = none := by
      simp only [matchingPenniesOracle]
      split_ifs with hc
      · exact absurd (Prod.ext hc.1 hc.2) hne
      · rfl
    exact matchingPenniesOracle_lawful.infeasible _ _ hnone x y u v h
  · rintro rfl
    have hw : matchingPenniesOracle matchingPenniesA matchingPenniesB Finset.univ Finset.univ =
        some ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], 0, 0⟩ := by
      simp [matchingPenniesOracle]
    exact ⟨_, _, _, _, (matchingPenniesOracle_lawful.sound _ _ _ hw).ratCast⟩

/-! #### A degenerate game: `A = B = [[1, 1], [0, 0]]` -/

/-- The rational matrix `[[1, 1], [0, 0]]`, used as the payoff matrix of both players. The top
row (`0`) earns `1` and the bottom row (`1`) earns `0` against every column. -/
def degenerate : Fin 2 → Fin 2 → ℚ := ![![1, 1], ![0, 0]]

/-- **Equilibria of the degenerate game.** A pair is a Nash equilibrium iff the row player
plays top; every column mixture is allowed. -/
theorem degenerate_isBimatrixNash_iff (σ τ : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash (realMatrix degenerate) (realMatrix degenerate) σ τ ↔ σ.weights 1 = 0 := by
  rw [isBimatrixNash_iff]
  simp only [bestResponses₁, bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
  have hτ := τ.total_of_fintype
  rw [Fin.sum_univ_two] at hτ
  constructor
  · rintro ⟨hrow, -⟩
    by_contra h
    have := hrow 1 h 0
    simp [Fin.sum_univ_two, realMatrix, degenerate] at this
    linarith
  · intro h
    refine ⟨fun i hi i' => ?_, fun j _ j' => ?_⟩
    · fin_cases i
      · fin_cases i' <;> simp [Fin.sum_univ_two, realMatrix, degenerate]
      · exact absurd h hi
    · fin_cases j <;> fin_cases j' <;> simp [Fin.sum_univ_two, realMatrix, degenerate]

/-- No support system with the bottom row in the row support has a real solution: that row
earns `0` while the top row earns `1`. -/
theorem degenerate_infeasible_of_bottom_mem {I J : Finset (Fin 2)} (hI : (1 : Fin 2) ∈ I)
    (x y : Fin 2 → ℝ) (u v : ℝ) :
    ¬ SupportSystem (realMatrix degenerate) (realMatrix degenerate) I J x y u v := by
  rintro ⟨-, -, -, -, hy1, -, hAu, hAle, -, -⟩
  have h1 := hAu 1 hI
  have h0 := hAle 0
  simp [Fin.sum_univ_two, realMatrix, degenerate] at h1 h0
  rw [Fin.sum_univ_two] at hy1
  linarith

/-- **Unequal supports.** The row support `{top}` and the full column support form a feasible
support system, checked by evaluation. -/
theorem degenerate_system_top_univ :
    SupportSystem degenerate degenerate {0} Finset.univ ![1, 0] ![1 / 2, 1 / 2] 1 1 := by
  decide +kernel

/-- The unequal-support certificate gives a real Nash pair: top against the uniform column
mixture, with both expected payoffs `1`. -/
theorem degenerate_top_uniform :
    ∃ (σ : StdSimplex ℝ (Fin 2)) (τ : StdSimplex ℝ (Fin 2)),
      σ.weights 0 = 1 ∧ σ.weights 1 = 0 ∧ τ.weights 0 = 1 / 2 ∧ τ.weights 1 = 1 / 2 ∧
        IsBimatrixNash (realMatrix degenerate) (realMatrix degenerate) σ τ ∧
        bilinPayoff (realMatrix degenerate) σ τ = 1 := by
  have hR := degenerate_system_top_univ.ratCast
  obtain ⟨σ, τ, hσ, hτ, hN⟩ := hR.exists_isBimatrixNash
  rw [← hσ, ← hτ] at hR
  refine ⟨σ, τ, ?_, ?_, ?_, ?_, hN, by rw [hR.bilinPayoff_eq_rowLevel]; norm_num⟩ <;>
    simp [hσ, hτ]

/-- The degenerate game is degenerate in the sense of `IsNondegenerate`: the top row has support
size `1` but two pure best responses. -/
theorem degenerate_not_isNondegenerate :
    ¬ IsNondegenerate (realMatrix degenerate) (realMatrix degenerate) := by
  rintro ⟨h, -⟩
  have hbr : bestResponses₂ (realMatrix degenerate) (StdSimplex.single 0) = Finset.univ := by
    ext j
    simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro j'
    fin_cases j <;> fin_cases j' <;>
      simp [Fin.sum_univ_two, realMatrix, degenerate, StdSimplex.weights_single]
  have := h (StdSimplex.single 0)
  rw [hbr] at this
  simp [StdSimplex.weights_single] at this

/-- The column part of the fixture witness for the column support `J`. -/
def degenerateColumn (J : Finset (Fin 2)) : Fin 2 → ℚ :=
  if J = {0} then ![1, 0] else if J = {1} then ![0, 1] else ![1 / 2, 1 / 2]

/-- Fixture oracle for the degenerate game: for the row support `{top}` and a nonempty column
support it answers with top, a column mixture on that support and levels `1`; otherwise
`none`. It is proved lawful at the degenerate game below; it is not an arbitrary oracle. -/
def degenerateOracle : SupportOracle 2 2 := fun _ _ I J =>
  if I = {0} ∧ J.Nonempty then some ⟨![1, 0], degenerateColumn J, 1, 1⟩ else none

/-- Every finset of `Fin 2` is `∅`, `{0}`, `{1}` or `univ`. -/
private theorem fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · exact Or.inr (Or.inr (Or.inr (by ext a; fin_cases a <;> simp_all)))
  · exact Or.inr (Or.inl (by ext a; fin_cases a <;> simp_all))
  · exact Or.inr (Or.inr (Or.inl (by ext a; fin_cases a <;> simp_all)))
  · exact Or.inl (by ext a; fin_cases a <;> simp_all)

/-- The fixture oracle satisfies both laws at the degenerate game, on every query. -/
theorem degenerateOracle_lawful : degenerateOracle.Lawful degenerate degenerate := by
  constructor
  · intro I J w h
    simp only [degenerateOracle] at h
    split_ifs at h with hc
    · cases h
      obtain ⟨rfl, hJ⟩ := hc
      rcases fin2_cases J with rfl | rfl | rfl | rfl
      · simp at hJ
      · decide +kernel
      · decide +kernel
      · decide +kernel
  · intro I J h x y u v hs
    simp only [degenerateOracle] at h
    split_ifs at h with hc
    have hx1 := hs.2.1
    have hxI := hs.2.2.1
    have hy1 := hs.2.2.2.2.1
    have hyJ := hs.2.2.2.2.2.1
    by_cases hJ : J.Nonempty
    · have hI : I ≠ {0} := fun hI => hc ⟨hI, hJ⟩
      rcases fin2_cases I with rfl | rfl | rfl | rfl
      · have : ∑ i, x i = 0 := Finset.sum_eq_zero fun i _ => hxI i (Finset.notMem_empty i)
        rw [this] at hx1
        norm_num at hx1
      · exact hI rfl
      · exact degenerate_infeasible_of_bottom_mem (by simp) x y u v hs
      · exact degenerate_infeasible_of_bottom_mem (by simp) x y u v hs
    · rw [Finset.not_nonempty_iff_eq_empty] at hJ
      subst hJ
      have : ∑ j, y j = 0 := Finset.sum_eq_zero fun j _ => hyJ j (Finset.notMem_empty j)
      rw [this] at hy1
      norm_num at hy1

/-- **Evaluated enumeration.** The first pair `({top}, {left})` is reported feasible, so the
enumeration returns the pure pair (top, left) with levels `1`. -/
theorem supportEnumeration_degenerate :
    supportEnumeration degenerateOracle degenerate degenerate =
      some ⟨![1, 0], ![1, 0], 1, 1⟩ := by
  decide +kernel

/-- The returned witness is a Nash equilibrium (soundness under the proved laws), and every Nash
equilibrium's supports are reported feasible (completeness under the proved laws). -/
theorem degenerate_enumeration_sound_complete :
    (∃ (σ : StdSimplex ℝ (Fin 2)) (τ : StdSimplex ℝ (Fin 2)),
        (⇑σ.weights = fun i => ((![1, 0] : Fin 2 → ℚ) i : ℝ)) ∧
        (⇑τ.weights = fun j => ((![1, 0] : Fin 2 → ℚ) j : ℝ)) ∧
        IsBimatrixNash (realMatrix degenerate) (realMatrix degenerate) σ τ) ∧
      ∀ σ τ : StdSimplex ℝ (Fin 2),
        IsBimatrixNash (realMatrix degenerate) (realMatrix degenerate) σ τ →
          (degenerateOracle degenerate degenerate σ.weights.support τ.weights.support).isSome :=
  ⟨supportEnumeration_sound degenerateOracle_lawful supportEnumeration_degenerate,
    fun _ _ h => (isSome_of_isBimatrixNash degenerateOracle_lawful h).2⟩

/-! #### A `2 × 3` general-sum certificate -/

/-- Row payoffs of a `2 × 3` general-sum game. -/
def asymA : Fin 2 → Fin 3 → ℚ := ![![3, 0, 0], ![0, 1, 0]]

/-- Column payoffs of the same game. -/
def asymB : Fin 2 → Fin 3 → ℚ := ![![0, 2, 0], ![1, 0, 0]]

/-- The support system at (both rows, the first two columns), solved by `x = (1/3, 2/3)`,
`y = (1/4, 3/4, 0)` and levels `3/4`, `2/3`; the third column earns `0 < 2/3`. -/
theorem asym_supportSystem :
    SupportSystem asymA asymB Finset.univ {0, 1} ![1 / 3, 2 / 3] ![1 / 4, 3 / 4, 0]
      (3 / 4) (2 / 3) := by
  decide +kernel

/-- The `2 × 3` certificate gives a real Nash pair with expected payoffs `3/4` and `2/3`. -/
theorem asym_certificate :
    ∃ (σ : StdSimplex ℝ (Fin 2)) (τ : StdSimplex ℝ (Fin 3)),
      σ.weights 0 = 1 / 3 ∧ τ.weights 2 = 0 ∧
        IsBimatrixNash (realMatrix asymA) (realMatrix asymB) σ τ ∧
        bilinPayoff (realMatrix asymA) σ τ = 3 / 4 ∧
        bilinPayoff (realMatrix asymB) σ τ = 2 / 3 := by
  have hR := asym_supportSystem.ratCast
  obtain ⟨σ, τ, hσ, hτ, hN⟩ := hR.exists_isBimatrixNash
  rw [← hσ, ← hτ] at hR
  refine ⟨σ, τ, by simp [hσ], by simp [hτ], hN, ?_, ?_⟩
  · rw [hR.bilinPayoff_eq_rowLevel]; norm_num
  · rw [hR.bilinPayoff_eq_colLevel]; norm_num

/-- The third column is strictly worse than the level `2/3` against `x = (1/3, 2/3)`. -/
theorem asym_third_column_strict :
    ∑ i, (![1 / 3, 2 / 3] : Fin 2 → ℚ) i * asymB i 2 < 2 / 3 := by
  decide +kernel

/-! ### Week 14: the shift by `-3` -/

open DiagonalTwoOneGame (payoff mix)

/-- The week-14 table shifted by `-3`: `[[-1, -3], [-3, -2]]`, with only negative entries. -/
def capstoneShifted : Matrix (Fin 2) (Fin 2) ℝ := payoff + Matrix.of fun _ _ => (-3 : ℝ)

/-- **The shifted game, certified directly.** `(1/3, 2/3)` guarantees `-7/3` to the row player
and concedes at most `-7/3` to the column player, so the value is `-7/3` and the mix is optimal
for both players. -/
theorem capstoneShifted_certificate :
    matrixGameValue capstoneShifted = -7 / 3 ∧ IsMaximinStrategy capstoneShifted mix ∧
      IsMinimaxStrategy capstoneShifted mix := by
  apply matrixGameValue_eq_of_certificate
  · intro j
    fin_cases j <;> norm_num [capstoneShifted, DiagonalTwoOneGame.payoff, Matrix.vecMul,
      Matrix.of_apply, dotProduct, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [capstoneShifted, DiagonalTwoOneGame.payoff, Matrix.mulVec,
      Matrix.of_apply, dotProduct, Fin.sum_univ_two]

/-- **Client of `matrixGameValue_add_const`.** The unshifted value is `-7/3 + 3 = 2/3`. -/
theorem capstone_value_of_shift : matrixGameValue payoff = 2 / 3 := by
  have h := matrixGameValue_add_const (by norm_num) (by norm_num) payoff (-3)
  rw [← capstoneShifted, capstoneShifted_certificate.1] at h
  linarith

/-- **Client of the set invariance.** The two tables have the same maximin and the same minimax
strategies. -/
theorem capstone_optimal_iff_shifted (p q : StdSimplex ℝ (Fin 2)) :
    (IsMaximinStrategy capstoneShifted p ↔ IsMaximinStrategy payoff p) ∧
      (IsMinimaxStrategy capstoneShifted q ↔ IsMinimaxStrategy payoff q) :=
  ⟨isMaximinStrategy_add_const_iff (by norm_num) (by norm_num) payoff (-3) p,
    isMinimaxStrategy_add_const_iff (by norm_num) (by norm_num) payoff (-3) q⟩

/-- The same pair `((1/3, 2/3), (1/3, 2/3))` is a mixed Nash equilibrium of both zero-sum games,
and the bimatrix forms of the two tables have the same mixed equilibria. -/
theorem capstone_shift_isMixedNash :
    IsMixedNash (zeroSumPayoffs payoff) (zeroSumProfile mix mix) ∧
      IsMixedNash (zeroSumPayoffs capstoneShifted) (zeroSumProfile mix mix) ∧
      ∀ x y : StdSimplex ℝ (Fin 2),
        IsBimatrixNash (fun i j => payoff i j + -3) (fun i j => -(payoff i j + -3)) x y ↔
          IsBimatrixNash (fun i j => payoff i j) (fun i j => -payoff i j) x y := by
  have hp := (capstone_optimal_iff_shifted mix mix).1.1
    capstoneShifted_certificate.2.1
  have hq := (capstone_optimal_iff_shifted mix mix).2.1
    capstoneShifted_certificate.2.2
  obtain ⟨h1, h2⟩ := isMixedNash_add_const_of_optimal (by norm_num) (by norm_num) hp hq (-3)
  have hneg : (fun i j => -(payoff i j + -3)) = fun i j => -payoff i j + 3 := by
    funext i j
    ring
  refine ⟨h1, h2, fun x y => ?_⟩
  rw [hneg]
  exact isBimatrixNash_add_const_iff (fun i j => payoff i j) (fun i j => -payoff i j) (-3) 3
    x y

end MathlibExtTest.GameTheory.MatrixCertificateExercises
