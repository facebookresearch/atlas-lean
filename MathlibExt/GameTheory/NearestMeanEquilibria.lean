/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure equilibria of guessing closest to the mean

Each player submits one number. The target is the mean of all submissions, including that
player's own number; each contemplated unilateral change generates its own new mean.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.NearestMean

open Finset

private abbrev val {b : ℕ} (a : Fin (b + 1)) : ℝ := (a.val : ℝ) + 1

/-- **Mean of the submitted numbers.**
For natural $n,b$, each of $n$ players selects an integer from $1$ through $b+1$ inclusive.
The strategy label $a$ denotes the number $a+1$, starting the labels at zero. The mean is the
real sum of all submissions divided by $n$; for the empty population it is defined to be zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.14, p. 96, asks for a Nash equilibrium on
the interval from 1 to 100; the variable-interval notation is defined here. -/
def mean {n b : ℕ} (s : Fin n → Fin (b + 1)) : ℝ := (∑ j, ((s j).val + 1 : ℝ)) / n

/-- **Players eligible for the prize.**
For $n$ players with a common integer action interval $1,\ldots,b+1$, $n,b$ natural, take
all the players whose absolute distance from the real arithmetic mean is minimal among the
submitted numbers. If the population is empty this set is empty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.14, p. 96, asks for an equilibrium of the
nearest-mean game on 100 choices; this finite-set representation is defined here. -/
def winners {n b : ℕ} (s : Fin n → Fin (b + 1)) : Finset (Fin n) := by
  classical exact univ.filter fun i => ∀ j,
    |((s i).val + 1 : ℝ) - mean s| ≤ |((s j).val + 1 : ℝ) - mean s|

/-- **Uniform-tie nearest-mean game.**
For natural $n,b$, each player submits one of the $b+1$ consecutive integers starting at
one. A single unit prize is drawn uniformly among the players closest to the mean, counting
players rather than distinct submissions. A tied player thus earns expected payoff $1/k$
when $k$ players tie, and any other player earns zero. With zero players there are no payoffs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.14, p. 96, asks for one equilibrium with
100 choices. The unit-prize game with arbitrary interval size is defined here. -/
def game (n b : ℕ) : StrategicGame (Fin n) (fun _ => Fin (b + 1)) where
  payoff i s := if i ∈ winners s then 1 / ((winners s).card : ℝ) else 0
  strategy_nonempty _ := ⟨0⟩

private lemma mem_iff {n b : ℕ} (s : Fin n → Fin (b + 1)) (i : Fin n) :
    i ∈ winners s ↔ ∀ j, |val (s i) - mean s| ≤ |val (s j) - mean s| := by classical simp [winners]

private lemma sum_move {n b : ℕ} (s : Fin n → Fin (b + 1)) (i : Fin n) (a : Fin (b + 1)) :
    (n : ℝ) * mean (Function.update s i a) = val a + ∑ j ∈ univ.erase i, val (s j) := by
  let t := Function.update s i a
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt i.isLt)
  change (n : ℝ) * ((∑ j, val (t j)) / n) = _
  rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hn,
    ← add_sum_erase univ (fun j => val (t j)) (mem_univ i)]
  dsimp [t]; rw [Function.update_self]; congr 1
  apply sum_congr rfl; intro j hj; rw [Function.update_of_ne (mem_erase.mp hj).1]

-- Minimize the squared-distance objective for the rivals alone. After the chosen submission
-- enters the mean, every other number is strictly farther away, even if the old minimum tied.
/-- **A submission that secures a share against fixed opponents.**
For a finite population of $n$ players, fix any profile on the integer interval from one to
$b+1$, with $b$ natural, and any player $i$. That player can submit a legal number that is
closest to the new mean. Every player tying for the prize after this unilateral change must
have submitted that same number. Thus two different numbers cannot tie after this choice,
even if several players share the prize.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.14, p. 96, asks for an equilibrium on 100
choices. The tie-breaking property of a unilateral choice is proved here. -/
theorem secure {n b : ℕ} (s : Fin n → Fin (b + 1)) (i : Fin n) :
    ∃ a : Fin (b + 1), let t := Function.update s i a
      i ∈ winners t ∧ ∀ j ∈ winners t, t j = a := by
  let S := ∑ j ∈ univ.erase i, val (s j)
  let F (c : Fin (b + 1)) : ℝ := ((n : ℝ) - 1) * (val c) ^ 2 - 2 * S * val c
  obtain ⟨a, _, hmin⟩ := univ.exists_min_image F univ_nonempty
  let t := Function.update s i a
  have he : (n : ℝ) * mean t = val a + S := sum_move s i a
  have sep (c : Fin (b + 1)) (hc : c ≠ a) : |val a - mean t| < |val c - mean t| := by
    have hneq : val c ≠ val a := by
      intro h; apply hc; apply Fin.ext; exact_mod_cast (add_right_cancel h : (c.val : ℝ) = a.val)
    have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)
    have hh := hmin c (mem_univ c)
    have hid : (n : ℝ) * ((val c - mean t)^2 - (val a - mean t)^2) =
        (F c - F a) + (val c - val a)^2 := by
      dsimp [F]; linear_combination 2 * (val a - val c) * he
    apply sq_lt_sq.mp
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (sub_nonpos.mpr h)
    linarith
  have hi : t i = a := Function.update_self ..
  refine ⟨a, (mem_iff t i).mpr (fun j => ?_), fun j hj => ?_⟩
  · rw [hi]; by_cases h : t j = a
    · rw [h]
    · exact (sep _ h).le
  · by_contra h; have hle := (mem_iff t j).mp hj i; rw [hi] at hle; exact (sep _ h).not_ge hle

private lemma all_win {n b : ℕ} {s : Fin n → Fin (b + 1)} (h : (game n b).IsNash s) :
    winners s = univ := by
  apply eq_univ_of_forall; intro i
  obtain ⟨a, ha, _⟩ := secure s i
  have hd := ((game n b).isNash_iff_update_le s).mp h i a
  by_contra hn
  change (if i ∈ winners (Function.update s i a) then _ else _) ≤
    (if i ∈ winners s then _ else _) at hd
  rw [ite_eq_left ha, ite_eq_right hn] at hd
  have hc := Finset.card_pos.mpr (show (winners (Function.update s i a)).Nonempty from ⟨i, ha⟩)
  exact (not_le_of_gt (one_div_pos.mpr (by exact_mod_cast hc))) hd

private lemma others_agree {n b : ℕ} {s : Fin n → Fin (b + 1)} (h : (game n b).IsNash s)
    (i : Fin n) : ∀ j ≠ i, ∀ k ≠ i, s j = s k := by
  obtain ⟨a, ha, only_a⟩ := secure s i
  let t := Function.update s i a
  have hd := ((game n b).isNash_iff_update_le s).mp h i a
  change (if i ∈ winners t then _ else _) ≤ (if i ∈ winners s then _ else _) at hd
  rw [ite_eq_left ha, all_win h] at hd
  simp only [mem_univ, ite_true, card_univ, Fintype.card_fin] at hd
  have he : winners t = univ := by
    by_contra hne
    have hlt := card_lt_card (ssubset_univ_iff.mpr hne)
    simp only [card_univ, Fintype.card_fin] at hlt
    have hp := card_pos.mpr (show (winners t).Nonempty from ⟨_, ha⟩)
    exact (one_div_lt_one_div_of_lt (by exact_mod_cast hp) (by exact_mod_cast hlt)).not_ge hd
  intro j hj k hk
  have Hj := only_a j (by change j ∈ winners t; rw [he]; exact mem_univ _)
  have Hk := only_a k (by change k ∈ winners t; rw [he]; exact mem_univ _)
  simpa only [Function.update_of_ne hj, Function.update_of_ne hk] using Hj.trans Hk.symm

private lemma constant_wins {n b : ℕ} (a : Fin (b + 1)) : winners (n := n) (fun _ => a) = univ := by
  apply eq_univ_of_forall; intro i; exact (mem_iff _ _).mpr (fun _ => le_rfl)

private lemma constant_nash {n b : ℕ} (hn : 3 ≤ n) (a : Fin (b + 1)) :
    (game n b).IsNash (fun _ => a) := by
  rw [StrategicGame.isNash_iff_update_le]; intro i c
  by_cases h : c = a
  · simp [h]
  let t := Function.update (fun _ : Fin n => a) i c
  have hmass := sum_move (fun _ => a) i c
  simp only [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hmass
  have hmass' : (n : ℝ) * mean t = val c + (n - 1 : ℝ) * val a := hmass
  have ha : val a ≠ val c := fun he => h (Fin.ext (by
    exact_mod_cast (add_right_cancel he.symm : (c.val : ℝ) = a.val)))
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hd : |val a - mean t| < |val c - mean t| := by
    apply sq_lt_sq.mp
    have he : (n : ℝ) * ((val c - mean t)^2 - (val a - mean t)^2) =
        ((n : ℝ) - 2) * (val a - val c)^2 := by linear_combination 2 * (val a - val c) * hmass'
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (sub_nonpos.mpr hle)
    linarith [mul_pos (sub_pos.mpr hn') (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))]
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  have hnwin : i ∉ winners t := by
    intro hi; have hh := (mem_iff t i).mp hi j
    simp only [t, Function.update_self, Function.update_of_ne hj] at hh
    exact hd.not_ge hh
  change (if i ∈ winners t then _ else _) ≤ (if i ∈ winners _ then _ else _)
  rw [ite_eq_right hnwin, constant_wins]; simp

/-- **Consensus characterizes equilibrium with at least three players.**
Suppose $n\ge3$ players each select an integer from $1$ through $b+1$ inclusive, for a natural
$b$. A unit prize is divided in expectation uniformly among all players whose submissions are
nearest the arithmetic mean of all $n$ choices. A profile is a pure Nash equilibrium (no one
gains by submitting a different legal number) exactly when every pair of players agrees.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.14, p. 96, asks for one equilibrium with choices
1 through 100. The full characterization for arbitrary interval length is proved here. -/
theorem isNash_iff_consensus {n b : ℕ} (hn : 3 ≤ n) (s : Fin n → Fin (b + 1)) :
    (game n b).IsNash s ↔ ∀ j k, s j = s k := by
  constructor
  · intro h j k
    have hc : ({j, k} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
      rw [card_univ, Fintype.card_fin]; exact lt_of_le_of_lt (card_insert_le ..) (by simp; omega)
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hc
    simp only [mem_insert, mem_singleton, not_or] at hi
    exact others_agree h i j (fun e => hi.1 e.symm) k (fun e => hi.2 e.symm)
  · intro h; let i : Fin n := ⟨0, by omega⟩
    have he : s = fun _ => s i := funext fun j => h j i
    rw [he]; exact constant_nash hn _

/-- **Two players always share the prize.**
For any common integer action interval $1,\ldots,b+1$ with natural $b$, take any pure pair
of submissions. Each player has expected payoff $1/2$ at this profile, and every profile is
a pure Nash equilibrium, since the mean is the midpoint even after a single player changes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.14, p. 96, asks for an equilibrium for 100
choices; this complete two-player boundary case is proved here. -/
theorem two_player {b : ℕ} (s : Fin 2 → Fin (b + 1)) :
    (∀ i, (game 2 b).payoff i s = 1 / 2) ∧ (game 2 b).IsNash s := by
  have payoff_two (t : Fin 2 → Fin (b + 1)) (i : Fin 2) : (game 2 b).payoff i t = 1 / 2 := by
    have he : |val (t 0) - mean t| = |val (t 1) - mean t| := by
      apply abs_eq_abs.mpr; right; simp [mean, Fin.sum_univ_two, val]; ring
    have hall : winners t = univ := by
      apply eq_univ_of_forall; intro i; apply (mem_iff ..).mpr; intro j
      fin_cases i <;> fin_cases j <;> simp_all
    change (if i ∈ winners t then _ else _) = _; rw [hall]; simp
  refine ⟨payoff_two s, ((game 2 b).isNash_iff_update_le s).mpr fun i a => ?_⟩
  rw [payoff_two, payoff_two]

/-- **A consensus solution on the textbook's one hundred choices.**
For any positive number $n$ of players and any one of the integers from one through 100,
all players submitting that number is a pure Nash equilibrium. With a single unit of reward
and a uniform draw among those nearest the mean, each receives expected payoff $1/n$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.14, p. 96, asks for one Nash equilibrium;
the consensus answer and its payoffs are proved here. -/
theorem consensus_solution {n : ℕ} (hn : 0 < n) (a : Fin 100) :
    (game n 99).IsNash (fun _ => a) ∧ ∀ i, (game n 99).payoff i (fun _ => a) = 1 / n := by
  refine ⟨?_, fun i => ?_⟩
  · by_cases h : 3 ≤ n
    · exact constant_nash h a
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · rw [StrategicGame.isNash_iff_update_le]
      intro i c
      have he : Function.update (fun _ : Fin 1 => a) i c = fun _ => c := by
        funext j; rw [Subsingleton.elim j i, Function.update_self]
      simp [he, game, constant_wins]
    · exact (two_player _).2
  · simp [game, constant_wins]

end MathlibExt.GameTheory.NearestMean
