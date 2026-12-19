/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.TwoByTwo
public import MathlibExt.GameTheory.EvolutionaryGame
import Mathlib.Tactic

/-!
# Invasion payoffs in a dominance game and a coordination game

A unilateral deviation by one player and a change in the composition of a population are
separate comparisons. Both can be evaluated with the same independent-pairing payoffs.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 7.1, p. 146, asks for all Nash profiles and for
stability among the symmetric ones in two specified games. The classifications and quantitative
mixed-mutant comparisons are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.InvasionBarriers

open Convexity LemkeHowsonWanted TwoByTwo Set
open EvolutionaryGame (IsEvolutionarilyStable)

/-- **Two symmetric contests with distinct invasion incentives.**
Actions $A,B$ have indices zero and one. With the flag false, a player's baseline return is
three; playing $A$ costs one and facing $A$ adds two. With the flag true, matching on $A$ pays
four and matching on $B$ pays five; on a mismatch the $A$ player gets three and the $B$ player
two. The entries are real row payoffs; the other player's payoff matrix is the transpose.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.1, p. 146, gives the two tables and asks for Nash and stability
analysis. Indexing them by a flag, with false for the left table, is the encoding used here. -/
def game (coord : Bool) (own opp : Fin 2) : ℝ :=
  if coord then
    if own = opp then (if own = 0 then 4 else 5) else (if own = 0 then 3 else 2)
  else 3 - (if own = 0 then 1 else 0) + (if opp = 0 then 2 else 0)

private abbrev Mix := StdSimplex ℝ (Fin 2)
private abbrev q (x : Mix) := x.weights 0
private noncomputable abbrev E (b : Bool) := bilinPayoff (game b)

private theorem weights (x : Mix) : x.weights 1 = 1 - q x := by linarith [x.total_fin_two]

private theorem equal_of_weight {x y : Mix} (h : q x = q y) : x = y := by
  apply StdSimplex.ext; apply Finsupp.ext; intro i
  fin_cases i
  · exact h
  · change x.weights 1 = y.weights 1; rw [weights, weights, h]

private theorem expected (b : Bool) (x y : Mix) : E b x y = if b then
    5 - 2 * q x - 3 * q y + 4 * q x * q y else 3 - q x + 2 * q y := by
  cases b <;> simp [E, bilinPayoff, Fin.sum_univ_two, game, weights, q] <;> ring

private theorem transposed (b : Bool) (x y : Mix) :
    bilinPayoff (Function.swap (game b)) y x = E b x y := by
  simp only [E, bilinPayoff, Fin.sum_univ_two, Function.swap]; ring

/-- **All independent Nash equilibria of the two games.**
In either two-player game let $p$ and $q$ be the probabilities that row and column respectively
choose $A$. They randomize independently and a deviation can be any lottery on $A,B$. For the
left table (false), the only Nash profile is $(p,q)=(0,0)$. For the right table (true) the
complete list is $(1,1),(0,0),(1/2,1/2)$, so there is no asymmetric equilibrium in either game.
Rows and columns use $A,B$ in that order. The row payoffs by row are $(4,2),(5,3)$ on the left
and $(4,3),(2,5)$ on the right; column receives the transposed payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.1, p. 146, asks for all Nash equilibria in these two payoff tables.
The exhaustive lists, including the interior probability for the second table, are proved here. -/
theorem nash_iff (b : Bool) (x y : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash (game b) (Function.swap (game b)) x y ↔
    if b then (x.weights 0 = 1 ∧ y.weights 0 = 1) ∨ (x.weights 0 = 0 ∧ y.weights 0 = 0) ∨
      (x.weights 0 = 1 / 2 ∧ y.weights 0 = 1 / 2) else x.weights 0 = 0 ∧ y.weights 0 = 0 := by
  cases b with
  | false =>
    have h := isBimatrixNash_iff_of_row_dominance (game false) (Function.swap (game false)) x y
    norm_num [rowGap, colGap, game, Function.swap] at h ⊢; exact h
  | true =>
    have h := isBimatrixNash_iff_of_crossing (game true) (Function.swap (game true)) x y
    norm_num [rowGap, colGap, game, Function.swap] at h ⊢; tauto

/-- **Resident advantage in a population with two types.**
Fix one of the two exercise games, a resident mixed strategy $x$, a mutant mixed strategy $z$,
and a mutant fraction $e\in[0,1]$. Each competitor meets a mutant with probability $e$ and a
resident otherwise. Within a meeting the two actions are independently drawn from the types'
lotteries. The advantage is the resident's expected return minus the mutant's against this
same population. For real $e$ outside the unit interval the expression is only affine algebra.
Rows and columns use $A,B$ in that order. The row payoffs by row are $(4,2),(5,3)$ on the left
and $(4,3),(2,5)$ on the right; column receives the transposed payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §7.1.2, equations (7.2)–(7.3), p. 139, give the two population payoffs;
Exercise 7.1, p. 146, asks about the stable symmetric equilibria of its two tables. Their
payoff difference over the full frequency interval is the quantity defined here. -/
noncomputable def advantage (b : Bool) (x z : StdSimplex ℝ (Fin 2)) (e : ℝ) : ℝ :=
  ((1 - e) * bilinPayoff (game b) x x + e * bilinPayoff (game b) x z) -
    ((1 - e) * bilinPayoff (game b) z x + e * bilinPayoff (game b) z z)

/-- **Exact invasion comparison for every pair of mixed strategies.**
Let the resident use $A$ with probability $p$, the mutant with probability $q$, and let mutants
have population fraction $e$. For the first exercise game the resident advantage is $q-p$.
For the second it is $(p-q)(4((1-e)p+eq)-2)$. These identities apply to any two lotteries,
including equal ones, and are algebraic for all real $e$; population fractions lie in $[0,1]$.
Rows and columns use $A,B$ in that order. The row payoffs by row are $(4,2),(5,3)$ on the left
and $(4,3),(2,5)$ on the right; column receives the transposed payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.1, p. 146, asks which symmetric Nash equilibria are stable.
Equations (7.2)–(7.3), p. 139, give the general resident and mutant payoffs. The two explicit
identities for arbitrary mixed populations are proved here. -/
theorem advantage_formula (b : Bool) (x z : StdSimplex ℝ (Fin 2)) (e : ℝ) :
    advantage b x z e = if b then (x.weights 0 - z.weights 0) *
      (4 * ((1 - e) * x.weights 0 + e * z.weights 0) - 2) else z.weights 0 - x.weights 0 := by
  unfold advantage
  simp only [expected]
  cases b <;> simp <;> ring

private theorem homogeneous (b : Bool) (x z : Mix) :
    advantage b x z 0 = E b x x - E b z x ∧ advantage b x z 1 = E b x z - E b z z := by
  simp [advantage, E]

private theorem stable_nash (b : Bool) (x : Mix) (h : IsEvolutionarilyStable (E b) x) :
    IsBimatrixNash (game b) (Function.swap (game b)) x x := by
  have best (z : Mix) : E b z x ≤ E b x x := by
    by_cases he : z = x
    · simp [he]
    · rcases h z he with hl | ⟨heq, _⟩; exacts [hl.le, heq.le]
  refine ⟨best, fun z => ?_⟩; rw [transposed, transposed]; exact best z

private theorem pure_resists (x : Mix) (hx : q x = 0 ∨ q x = 1) (z : Mix) (hz : z ≠ x) :
    E true z x < E true x x := by
  have hne : q z ≠ q x := fun h => hz (equal_of_weight h)
  have diff := (homogeneous true x z).1; rw [advantage_formula, ite_eq_left rfl] at diff
  change z.weights 0 ≠ x.weights 0 at hne
  rcases hx with h | h <;> change x.weights 0 = _ at h <;> rw [h] at hne diff
  · nlinarith only [diff, lt_of_le_of_ne (z.weights_nonneg 0) (Ne.symm hne)]
  · nlinarith only [diff, lt_of_le_of_ne (z.weights_apply_le_one 0) hne]

/-- **Against a distinct mutant, the interior coordination resident ties only at zero mutant
frequency.**
In the right exercise game let the resident choose each action with probability one half. For
any mutant with probability $q$ of $A$, the resident advantage at fraction $e$ is
$-4e(q-1/2)^2$. At $e=0$ the two types tie, but for every $e>0$ and every distinct mixed
strategy the mutant earns strictly more. A mutant identical to the resident (here
$q=1/2$) ties at every frequency. The formula holds for real $e$, with $0\le e\le1$
for a population share; no evolutionary process or convergence is assumed.
In this game matches on $A,B$ pay four and five respectively; on a mismatch $A$ earns three
and $B$ earns two.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.1, p. 146, asks about evolutionary stability, not finite mutant
frequencies. The neutrality, exact loss formula and strict sign for mixed invaders are
proved here. -/
theorem interior_loss (x z : StdSimplex ℝ (Fin 2)) (hx : x.weights 0 = 1 / 2) (e : ℝ) :
    advantage true x z e = -4 * e * (z.weights 0 - 1 / 2) ^ 2 ∧
      (0 < e → z ≠ x → advantage true x z e < 0) := by
  have h : advantage true x z e = -4 * e * (z.weights 0 - 1 / 2) ^ 2 := by
    rw [advantage_formula, hx]; simp only [ite_true]; ring
  refine ⟨h, fun he hz => ?_⟩; rw [h]
  have hn : z.weights 0 ≠ 1 / 2 := fun h' => hz (equal_of_weight (h'.trans hx.symm))
  exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))

/-- **Evolutionarily stable residents of the two exercise games.**
A resident lottery in the first table is evolutionarily stable exactly when it plays $B$
with certainty. In the second table it is stable exactly when it plays $A$ or $B$ with
certainty. Stability here compares with every distinct mixed mutant: the resident must either
beat it against residents, or tie there and then beat it against mutants. In particular the
symmetric half-half Nash equilibrium of the second game is not stable.
Rows and columns use $A,B$ in that order. The row payoffs by row are $(4,2),(5,3)$ on the left
and $(4,3),(2,5)$ on the right; column receives the transposed payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.1, p. 146, asks which symmetric equilibria of the two displayed
games are stable. Definition 7.1.1, p. 139, tests pure mutants. The classifications against all
distinct mixed mutants, including the failure at the interior coordination mix, are proved here. -/
theorem stable_iff (b : Bool) (x : StdSimplex ℝ (Fin 2)) :
    IsEvolutionarilyStable (bilinPayoff (game b)) x ↔
      if b then x.weights 0 = 0 ∨ x.weights 0 = 1 else x.weights 0 = 0 := by
  constructor
  · intro h; have hn := (nash_iff b x x).mp (stable_nash b x h)
    cases b with
    | false => simpa using hn
    | true =>
      simp only [ite_true, and_self] at hn ⊢
      rcases hn with h₁ | h₀ | hh
      · exact Or.inr h₁
      · exact Or.inl h₀
      · let z : Mix := .single 0
        have hz : z ≠ x := by
          intro he; have hw := congrArg (fun w : Mix => w.weights 0) he
          norm_num [z, StdSimplex.weights_single, hh] at hw
        have hd₀ := (homogeneous true x z).1; rw [(interior_loss x z hh 0).1] at hd₀
        have hd₁ := (homogeneous true x z).2; have hl := (interior_loss x z hh 1).2 zero_lt_one hz
        rcases h z hz with h' | ⟨_, h'⟩ <;> change E true _ _ < E true _ _ at h' <;> linarith
  · intro hx z hz; cases b with
    | true => exact Or.inl (pure_resists x hx z hz)
    | false =>
      change x.weights 0 = 0 at hx
      have hn : z.weights 0 ≠ 0 := fun h => hz (equal_of_weight (h.trans hx.symm))
      have hd := (homogeneous false x z).1; rw [advantage_formula] at hd
      simp only [Bool.false_eq_true, ite_false, hx, sub_zero] at hd
      apply Or.inl; change E false z x < E false x x
      linarith only [hd, lt_of_le_of_ne (z.weights_nonneg 0) (Ne.symm hn)]

/-- **Sharp common invasion barrier for the two pure coordination residents.**
In the second exercise game, fix either pure resident $x$ and let $0\le e\le1$ be the mutant
fraction. The resident earns strictly more than every distinct mixed mutant $z$ against the
combined population exactly when $e<1/2$. In particular there is no strict uniform guarantee
at equality. This is a comparison of two expected returns for one match, not a claim about
population trajectories.
In this game matches on $A,B$ pay four and five respectively; on a mismatch $A$ earns three
and $B$ earns two.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.1, p. 146, asks for stable symmetric equilibria of the two tables.
It does not ask for a sharp mutant fraction. This uniform half-population barrier and its
boundary for arbitrary mixed invaders are proved here using the payoffs of (7.2)–(7.3), p. 139. -/
theorem pure_barrier (x : StdSimplex ℝ (Fin 2)) (hx : x.weights 0 = 0 ∨ x.weights 0 = 1)
    (e : ℝ) (he : e ∈ Icc (0 : ℝ) 1) :
    (∀ z : StdSimplex ℝ (Fin 2), z ≠ x → 0 < advantage true x z e) ↔ e < 1 / 2 := by
  let distance (z : Mix) := if x.weights 0 = 0 then z.weights 0 else 1 - z.weights 0
  have factor (z : Mix) : advantage true x z e =
      2 * distance z * (1 - 2 * e * distance z) := by
    rcases hx with h | h <;> rw [advantage_formula, h] <;> simp [distance, h] <;> ring
  constructor
  · intro H
    obtain ⟨z, hz, hd⟩ : ∃ z : Mix, z ≠ x ∧ distance z = 1 := by
      rcases hx with h | h
      · refine ⟨.single 0, ?_, by norm_num [distance, h, StdSimplex.weights_single]⟩
        intro hh; have hw := congrArg (fun u : Mix => u.weights 0) hh
        norm_num [StdSimplex.weights_single, h] at hw
      · refine ⟨.single 1, ?_, by norm_num [distance, h, StdSimplex.weights_single]⟩
        intro hh; have hw := congrArg (fun u : Mix => u.weights 0) hh
        norm_num [StdSimplex.weights_single, h] at hw
    have hp := H z hz; rw [factor, hd] at hp; linarith
  · intro bound z hz; have hne : z.weights 0 ≠ x.weights 0 := fun h => hz (equal_of_weight h)
    have hm : 0 < distance z ∧ distance z ≤ 1 := by
      rcases hx with h | h <;> simp only [h] at hne
      · simpa [distance, h] using
          And.intro (lt_of_le_of_ne (z.weights_nonneg 0) (Ne.symm hne)) (z.weights_apply_le_one 0)
      · simpa [distance, h] using (lt_of_le_of_ne (z.weights_apply_le_one 0) hne)
    have hle := mul_le_mul_of_nonneg_left hm.2 he.1
    rw [factor]; exact mul_pos (by linarith [hm.1]) (by nlinarith only [hle, bound])

/-- **Which mutants tie a pure resident at the coordination barrier.**
In the second exercise game let the resident use one pure action, and let the mutant play $A$
with probability $q$. When each type has population share $1/2$, the resident advantage is
$2q(1-q)$. Thus a strictly mixed mutant still loses at this frequency, while either pure
strategy ties (one of the pure choices is the resident itself).
In this game matches on $A,B$ pay four and five respectively; on a mismatch $A$ earns three
and $B$ earns two.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 7.1, p. 146, asks about Nash equilibria and their evolutionary
stability. The boundary-frequency formula and characterization of ties are proved here. -/
theorem barrier_ties (x z : StdSimplex ℝ (Fin 2)) (hx : x.weights 0 = 0 ∨ x.weights 0 = 1) :
    advantage true x z (1 / 2) = 2 * z.weights 0 * (1 - z.weights 0) ∧
    (advantage true x z (1 / 2) = 0 ↔ z.weights 0 = 0 ∨ z.weights 0 = 1) ∧
    (0 < z.weights 0 → z.weights 0 < 1 → 0 < advantage true x z (1 / 2)) := by
  have eq : advantage true x z (1 / 2) = 2 * z.weights 0 * (1 - z.weights 0) := by
    rcases hx with h | h <;> rw [advantage_formula, h, ite_eq_left rfl] <;> ring
  rw [eq]; refine ⟨rfl, ?_, fun h₀ h₁ => mul_pos (by linarith) (sub_pos.mpr h₁)⟩
  simp only [mul_eq_zero, (by norm_num : (2 : ℝ) ≠ 0), false_or, sub_eq_zero]; tauto

end MathlibExt.GameTheory.InvasionBarriers
