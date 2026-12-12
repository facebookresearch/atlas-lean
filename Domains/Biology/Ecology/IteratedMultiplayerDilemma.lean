/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated multiplayer dilemmas and memory-one strategies

A group of `n` players repeatedly chooses between cooperation (`C`, written `true`) and defection
(`D`, written `false`). In a round with action profile `x : Fin n → Bool`, player `i` receives
`a j` if she cooperates and `b j` if she defects, where `j = numCoopOthers x i` is the number of
her co-players who cooperate (`stagePayoff`).

A behaviour strategy (`Strategy`) gives, after every history of earlier profiles, a probability
of cooperating. In each round the players act independently, so a profile of strategies
determines the distribution of the round-`t` profile (`outcomeDist`) and each player's mean
payoff over the first `N` rounds (`meanPayoff`); a long-run payoff is the limit of the mean payoffs
as `N → ∞`. A memory-one strategy `p = (p_{C,j}; p_{D,j})` (`IsMemoryOne`) cooperates after a round
in which the player used `S` and `j` co-players cooperated with probability `p S j`.

Akin's lemma, in the multiplayer form of Hilbe, Wu, Traulsen and Nowak: if player `i` uses the
memory-one strategy `p`, then whatever the co-players do, the round distributions `v(t)` satisfy
`∑_{t < N} (p - p^Rep) · v(t) = q(N) - q(0)`, where `p^Rep = (1, …, 1; 0, …, 0)` repeats the own
previous move and `q(t)` is the probability that player `i` cooperates in round `t`
(`sum_range_akin`); so the partial sums lie in `[-1, 1]` (`abs_sum_range_akin_le_one`).

The payoffs form a social dilemma (`IsSocialDilemma`) under conditions (a)–(c) of Hilbe, Wu,
Traulsen and Nowak; the linear public goods game, `a j = r c (j + 1) / n - c` and
`b j = r c j / n` (`publicGoodsA`, `publicGoodsB`), is one when `c > 0` and `r > 1`
(`isSocialDilemma_publicGoods`).

## Main definitions

* `Strategy`: behaviour strategies of the iterated `n`-player game.
* `outcomeDist`: the distribution of the round-`t` action profile.
* `meanPayoff`: a player's mean payoff over the first `N` rounds.
* `IsMemoryOne`: a behaviour strategy that is the memory-one strategy `p`.
* `IsSocialDilemma`: the social-dilemma conditions on the stage payoffs.

## Main results

* `sum_range_akin`, `abs_sum_range_akin_le_one`: Akin's lemma, against any co-players.

## References

* C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, "Cooperation and control in multiplayer social
  dilemmas", Proc. Natl. Acad. Sci. USA 111 (2014), 16425–16430, "Memory-One Strategies and
  Akin's Lemma", Eq. 1. https://doi.org/10.1073/pnas.1407887111
* C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, "Evolutionary performance of zero-determinant
  strategies in multiplayer games", J. Theor. Biol. 374 (2015), 115–124, Section 2.1 and
  Appendix A.1. https://doi.org/10.1016/j.jtbi.2015.03.032
-/

@[expose] public section

namespace Domains.Biology.Ecology.IteratedMultiplayerDilemma

open Finset

variable {n : ℕ}

/- The number of co-players of `i` who cooperate in the profile `x`. -/
def numCoopOthers (x : Fin n → Bool) (i : Fin n) : ℕ :=
  #{k | k ≠ i ∧ x k = true}

/- Player `i`'s payoff in a round with profile `x`: `a j` if she cooperates and `b j` if she
defects, where `j` is the number of her co-players who cooperate. -/
def stagePayoff (a b : ℕ → ℝ) (x : Fin n → Bool) (i : Fin n) : ℝ :=
  if x i then a (numCoopOthers x i) else b (numCoopOthers x i)

/-- **Behaviour strategy in an iterated multiplayer dilemma.** A strategy of a player in the
iterated game of `n` players gives, for every round `t` and every history
`h = (x₀, …, x_{t-1})` of the action profiles of the earlier rounds (`h u k = true` when player
`k` cooperated in round `u`), the probability `coop t h ∈ [0, 1]` of cooperating in round `t`.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl. Acad. Sci. USA 111 (2014),
16425–16430, the description of the model that precedes "Results". -/
structure Strategy (n : ℕ) where
  /-- The probability of cooperating in round `t` after the history `h`. -/
  coop : (t : ℕ) → (Fin t → Fin n → Bool) → ℝ
  /-- Every cooperation probability lies in `[0, 1]`. -/
  coop_mem : ∀ t h, coop t h ∈ Set.Icc (0 : ℝ) 1

/- The weight of the profile `x` in round `t` after the history `h`: the players act
independently, player `k` cooperating with probability `(σ k).coop t h`. -/
def profileProb (σ : Fin n → Strategy n) (t : ℕ) (h : Fin t → Fin n → Bool)
    (x : Fin n → Bool) : ℝ :=
  ∏ k, if x k then (σ k).coop t h else 1 - (σ k).coop t h

/- The weight of the history `h` of the first `t` rounds: the product of the weights of its
profiles. -/
def histProb (σ : Fin n → Strategy n) : (t : ℕ) → (Fin t → Fin n → Bool) → ℝ
  | 0, _ => 1
  | t + 1, h => histProb σ t (Fin.init h) * profileProb σ t (Fin.init h) (h (Fin.last t))

/-- **Round outcome distribution of an iterated multiplayer dilemma.** When each player `k` of
the `n` players uses the behaviour strategy `σ k`, `outcomeDist σ t x` is the sum, over the
histories `h` of the first `t` rounds, of the weight of `h` times the weight of the profile `x`
in round `t` after `h`. After a history `h` of `u` rounds the players act independently, player
`k` cooperating with probability `(σ k).coop u h`, so the weight of a profile after `h` is the
product over the players of `(σ k).coop u h` for those who cooperate and `1 - (σ k).coop u h`
for those who defect; the weight of a history is the product of the weights of its profiles,
each after the history before it.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl. Acad. Sci. USA 111 (2014),
16425–16430, "Memory-One Strategies and Akin's Lemma". -/
def outcomeDist (σ : Fin n → Strategy n) (t : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ h : Fin t → Fin n → Bool, histProb σ t h * profileProb σ t h x

/-- **Mean payoff in an iterated multiplayer dilemma.** With stage payoffs `a j` for a
cooperator and `b j` for a defector when `j` of the `n - 1` co-players cooperate, and behaviour
strategies `σ`, `meanPayoff a b σ N i` is player `i`'s payoff averaged over the rounds
`0, …, N - 1`: `N⁻¹ ∑_{t < N} ∑_x outcomeDist σ t x · g_i(x)`, where `g_i(x)` is `i`'s stage
payoff in the profile `x`; it is `0` for `N = 0`. A long-run payoff of player `i` is a limit of
`meanPayoff a b σ N i` as `N → ∞`.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl. Acad. Sci. USA 111 (2014),
16425–16430, the description of the model that precedes "Results". -/
noncomputable def meanPayoff (a b : ℕ → ℝ) (σ : Fin n → Strategy n) (N : ℕ) (i : Fin n) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t ∈ range N, ∑ x, outcomeDist σ t x * stagePayoff a b x i

/-- **Memory-one strategy in an iterated multiplayer dilemma.** The behaviour strategy `τ` of
player `i` is the memory-one strategy `p = (p_{C,j}; p_{D,j})`, read as `p S j` with
`S = true` for `C` and `S = false` for `D`, when in every round `t + 1` it cooperates with
probability `p S j`, where `S` is `i`'s own action and `j` the number of her co-players who
cooperated in round `t`. The first round is unrestricted, and only the entries with `j < n`
are used.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl. Acad. Sci. USA 111 (2014),
16425–16430, "Memory-One Strategies and Akin's Lemma". -/
def IsMemoryOne (i : Fin n) (p : Bool → ℕ → ℝ) (τ : Strategy n) : Prop :=
  ∀ t (h : Fin (t + 1) → Fin n → Bool),
    τ.coop (t + 1) h = p (h (Fin.last t) i) (numCoopOthers (h (Fin.last t)) i)

/- A player has at most `n - 1` cooperating co-players. -/
theorem numCoopOthers_lt (x : Fin n → Bool) (i : Fin n) : numCoopOthers x i < n := by
  have hsub : ({k | k ≠ i ∧ x k = true} : Finset (Fin n)) ⊂ univ := by
    refine ssubset_univ_iff.2 fun h => ?_
    have hi : i ∈ ({k | k ≠ i ∧ x k = true} : Finset (Fin n)) := by
      rw [h]
      exact mem_univ i
    simp at hi
  simpa [numCoopOthers] using card_lt_card hsub

/- The memory-one strategy `p` of player `i` that cooperates in the first round with probability
`p₀`. -/
def memoryOne (i : Fin n) (p : Bool → ℕ → ℝ) (p₀ : ℝ)
    (hp : ∀ S j, j < n → p S j ∈ Set.Icc (0 : ℝ) 1) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) :
    Strategy n where
  coop t h := match t, h with
    | 0, _ => p₀
    | t + 1, h => p (h (Fin.last t) i) (numCoopOthers (h (Fin.last t)) i)
  coop_mem t h := match t, h with
    | 0, _ => hp₀
    | t + 1, h => hp _ _ (numCoopOthers_lt (h (Fin.last t)) i)

theorem isMemoryOne_memoryOne (i : Fin n) (p : Bool → ℕ → ℝ) (p₀ : ℝ)
    (hp : ∀ S j, j < n → p S j ∈ Set.Icc (0 : ℝ) 1) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) :
    IsMemoryOne i p (memoryOne i p p₀ hp hp₀) :=
  fun _ _ => rfl

/-- **Multiplayer social dilemma.** The stage payoffs `a j` of a cooperator and `b j` of a
defector, for `j` cooperating co-players, form a social dilemma of `n` players when
(a) `a j ≤ a (j + 1)` and `b j ≤ b (j + 1)` for every `j` with `j + 1 < n`,
(b) `a j < b (j + 1)` for every `j` with `j + 1 < n`, and
(c) `b 0 < a (n - 1)`.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, J. Theor. Biol. 374 (2015), 115–124,
Section 2.1, conditions (a)–(c). -/
def IsSocialDilemma (n : ℕ) (a b : ℕ → ℝ) : Prop :=
  (∀ j, j + 1 < n → a j ≤ a (j + 1) ∧ b j ≤ b (j + 1)) ∧
    (∀ j, j + 1 < n → a j < b (j + 1)) ∧ b 0 < a (n - 1)

/- The payoff `r c (j + 1) / n - c` of a cooperator with `j` cooperating co-players in the
linear public goods game of `n` players with contribution `c` and multiplication factor `r`. -/
noncomputable def publicGoodsA (n : ℕ) (r c : ℝ) (j : ℕ) : ℝ :=
  r * c * (j + 1) / n - c

/- The payoff `r c j / n` of a defector with `j` cooperating co-players in the linear public
goods game. -/
noncomputable def publicGoodsB (n : ℕ) (r c : ℝ) (j : ℕ) : ℝ :=
  r * c * j / n

/- The linear public goods game with `c > 0` and `r > 1` is a social dilemma. -/
theorem isSocialDilemma_publicGoods {r c : ℝ} (hn : n ≠ 0) (hc : 0 < c) (hr : 1 < r) :
    IsSocialDilemma n (publicGoodsA n r c) (publicGoodsB n r c) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrc : 0 ≤ r * c / n := div_nonneg (mul_nonneg (by linarith) hc.le) hn'.le
  refine ⟨fun j _ => ⟨?_, ?_⟩, fun j _ => ?_, ?_⟩
  · have : r * c * ((j + 1 : ℕ) + 1 : ℝ) / n - c = (r * c * (j + 1) / n - c) + r * c / n := by
      push_cast
      ring
    simp only [publicGoodsA]
    linarith
  · have : r * c * ((j + 1 : ℕ) : ℝ) / n = r * c * j / n + r * c / n := by
      push_cast
      ring
    simp only [publicGoodsB]
    linarith
  · have : r * c * ((j + 1 : ℕ) : ℝ) / n = (r * c * (j + 1) / n - c) + c := by
      push_cast
      ring
    simp only [publicGoodsA, publicGoodsB]
    linarith
  · have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn)]
      ring
    simp only [publicGoodsA, publicGoodsB, this, Nat.cast_zero, mul_zero, zero_div]
    rw [mul_div_assoc, div_self hn'.ne', mul_one]
    nlinarith

/- A player's number of cooperating co-players, plus one if she cooperates, is the number of
cooperators. -/
theorem numCoopOthers_add_ite (x : Fin n → Bool) (k : Fin n) :
    numCoopOthers x k + (if x k = true then 1 else 0) = #{m | x m = true} := by
  rw [numCoopOthers, ← card_filter_add_card_filter_not (s := ({m | x m = true} : Finset (Fin n)))
    (fun m => m ≠ k)]
  congr 1
  · congr 1
    ext m
    simp [and_comm]
  · symm
    split_ifs with hk
    · rw [card_eq_one]
      refine ⟨k, ?_⟩
      ext m
      simp only [mem_filter, mem_univ, true_and, not_not, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨hk, rfl⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro m hm
      simp only [mem_filter, mem_univ, true_and] at hm
      simp only [not_not]
      rintro rfl
      exact hk hm

/- The co-players' total payoff in a round depends only on player `i`'s own action and on the
number `j` of her cooperating co-players: it is `j a_j + (n - 1 - j) b_{j+1}` if she cooperates
and `j a_{j-1} + (n - 1 - j) b_j` if she defects (with truncated subtraction `j - 1`, which
matters only for `j = 0`, where the coefficient `j` is `0`). -/
theorem sum_erase_stagePayoff (a b : ℕ → ℝ) (x : Fin n → Bool) (i : Fin n) :
    ∑ k ∈ univ.erase i, stagePayoff a b x k =
      if x i = true then
        (numCoopOthers x i : ℝ) * a (numCoopOthers x i) +
          ((n : ℝ) - 1 - numCoopOthers x i) * b (numCoopOthers x i + 1)
      else
        (numCoopOthers x i : ℝ) * a (numCoopOthers x i - 1) +
          ((n : ℝ) - 1 - numCoopOthers x i) * b (numCoopOthers x i) := by
  have hterm (k : Fin n) : stagePayoff a b x k =
      if x k = true then a (#{m | x m = true} - 1) else b #{m | x m = true} := by
    have hk := numCoopOthers_add_ite x k
    unfold stagePayoff
    split_ifs with h
    · simp only [h, ↓reduceIte] at hk
      rw [← hk, Nat.add_sub_cancel]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, add_zero] at hk
      rw [hk]
  rw [sum_congr rfl fun k _ => hterm k, sum_ite, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  have h1 : #{k ∈ univ.erase i | x k = true} = numCoopOthers x i := by
    unfold numCoopOthers
    congr 1
    ext k
    simp [and_comm]
  have h2 : (#{k ∈ univ.erase i | ¬x k = true} : ℝ) = (n : ℝ) - 1 - numCoopOthers x i := by
    have h := card_filter_add_card_filter_not (s := univ.erase i) (fun k => x k = true)
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, h1] at h
    have hn : 1 ≤ n := Fin.pos i
    have h' : ((numCoopOthers x i + #{k ∈ univ.erase i | ¬x k = true} : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) := by
      rw [h]
    push_cast [Nat.cast_sub hn] at h'
    linarith
  rw [h1, h2]
  have hi := numCoopOthers_add_ite x i
  split_ifs with h
  · simp only [h, ↓reduceIte] at hi
    rw [← hi, Nat.add_sub_cancel]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, add_zero] at hi
    rw [← hi]

/- In the linear public goods game, the players' total payoff in a round with `T` cooperators
is `(r - 1) c T`. -/
theorem sum_stagePayoff_publicGoods (r c : ℝ) (x : Fin n → Bool) :
    ∑ k, stagePayoff (publicGoodsA n r c) (publicGoodsB n r c) x k =
      (r - 1) * c * #{m | x m = true} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hterm (k : Fin n) : stagePayoff (publicGoodsA n r c) (publicGoodsB n r c) x k =
      r * c * (#{m | x m = true} : ℕ) / n - c * (if x k = true then 1 else 0) := by
    have hk := numCoopOthers_add_ite x k
    unfold stagePayoff publicGoodsA publicGoodsB
    split_ifs with h
    · simp only [h, ↓reduceIte] at hk
      rw [← hk]
      push_cast
      ring
    · simp only [h, Bool.false_eq_true, ↓reduceIte, add_zero] at hk
      rw [← hk]
      ring
  rw [sum_congr rfl fun k _ => hterm k, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    ← mul_sum, sum_boole, nsmul_eq_mul]
  field_simp

/-! ### The play of a strategy profile -/

section Play

variable (σ : Fin n → Strategy n)

private theorem sum_snoc {M : Type*} [AddCommMonoid M] (t : ℕ)
    (f : (Fin (t + 1) → Fin n → Bool) → M) :
    ∑ h, f h = ∑ h : Fin t → Fin n → Bool, ∑ x, f (Fin.snoc h x) := by
  rw [← (Fin.snocEquiv fun _ => Fin n → Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem profileProb_nonneg (t : ℕ) (h : Fin t → Fin n → Bool) (x : Fin n → Bool) :
    0 ≤ profileProb σ t h x :=
  prod_nonneg fun k _ => by
    have hk := (σ k).coop_mem t h
    split_ifs <;> linarith [hk.1, hk.2]

theorem sum_profileProb (t : ℕ) (h : Fin t → Fin n → Bool) : ∑ x, profileProb σ t h x = 1 := by
  unfold profileProb
  rw [← Fintype.prod_sum fun k (S : Bool) => if S then (σ k).coop t h else 1 - (σ k).coop t h]
  simp

/- Summing over the co-players' actions gives player `i`'s cooperation probability. -/
theorem sum_ite_mul_profileProb (t : ℕ) (h : Fin t → Fin n → Bool) (i : Fin n) :
    ∑ x, (if x i then (1 : ℝ) else 0) * profileProb σ t h x = (σ i).coop t h := by
  have key (x : Fin n → Bool) : (if x i then (1 : ℝ) else 0) * profileProb σ t h x =
      ∏ k, (if k = i then (if x k then (1 : ℝ) else 0) else 1) *
        (if x k then (σ k).coop t h else 1 - (σ k).coop t h) := by
    rw [prod_mul_distrib, prod_ite_eq' univ i fun k => if x k then (1 : ℝ) else 0]
    simp [profileProb]
  simp_rw [key]
  rw [← Fintype.prod_sum fun k (S : Bool) => (if k = i then (if S then (1 : ℝ) else 0) else 1) *
    (if S then (σ k).coop t h else 1 - (σ k).coop t h)]
  have hfac (k : Fin n) : ∑ S : Bool, (if k = i then (if S then (1 : ℝ) else 0) else 1) *
      (if S then (σ k).coop t h else 1 - (σ k).coop t h) =
      if k = i then (σ i).coop t h else 1 := by
    split_ifs with hk
    · subst hk
      simp
    · simp
  simp_rw [hfac]
  simp

theorem histProb_zero (h : Fin 0 → Fin n → Bool) : histProb σ 0 h = 1 := rfl

theorem histProb_snoc (t : ℕ) (h : Fin t → Fin n → Bool) (x : Fin n → Bool) :
    histProb σ (t + 1) (Fin.snoc h x) = histProb σ t h * profileProb σ t h x := by
  simp [histProb]

theorem histProb_nonneg : ∀ (t : ℕ) (h : Fin t → Fin n → Bool), 0 ≤ histProb σ t h
  | 0, _ => zero_le_one
  | t + 1, _ => mul_nonneg (histProb_nonneg t _) (profileProb_nonneg σ t _ _)

theorem sum_histProb : ∀ t : ℕ, ∑ h : Fin t → Fin n → Bool, histProb σ t h = 1
  | 0 => by simp [histProb_zero]
  | t + 1 => by
    rw [sum_snoc]
    simp only [histProb_snoc, ← Finset.mul_sum, sum_profileProb, mul_one]
    exact sum_histProb t

theorem outcomeDist_nonneg (t : ℕ) (x : Fin n → Bool) : 0 ≤ outcomeDist σ t x :=
  sum_nonneg fun h _ => mul_nonneg (histProb_nonneg σ t h) (profileProb_nonneg σ t h x)

theorem sum_outcomeDist (t : ℕ) : ∑ x, outcomeDist σ t x = 1 := by
  unfold outcomeDist
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_profileProb, mul_one]
  exact sum_histProb σ t

/- The probability that player `i` cooperates in round `t`. -/
def coopProb (t : ℕ) (i : Fin n) : ℝ :=
  ∑ x, outcomeDist σ t x * (if x i then 1 else 0)

/- Player `i` cooperates in round `t` with the mean of her cooperation probabilities. -/
theorem coopProb_eq_sum_histProb (t : ℕ) (i : Fin n) :
    coopProb σ t i = ∑ h : Fin t → Fin n → Bool, histProb σ t h * (σ i).coop t h := by
  unfold coopProb outcomeDist
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← sum_ite_mul_profileProb σ t h i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem coopProb_mem (t : ℕ) (i : Fin n) : coopProb σ t i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [coopProb_eq_sum_histProb]
  constructor
  · exact sum_nonneg fun h _ => mul_nonneg (histProb_nonneg σ t h) ((σ i).coop_mem t h).1
  · calc ∑ h : Fin t → Fin n → Bool, histProb σ t h * (σ i).coop t h
        ≤ ∑ h : Fin t → Fin n → Bool, histProb σ t h :=
          sum_le_sum fun h _ => mul_le_of_le_one_right (histProb_nonneg σ t h)
            ((σ i).coop_mem t h).2
      _ = 1 := sum_histProb σ t

/- If player `i` uses the memory-one strategy `p`, she cooperates in round `t + 1` with
probability `p · v(t)`. -/
theorem coopProb_succ_of_isMemoryOne {i : Fin n} {p : Bool → ℕ → ℝ} (hσ : IsMemoryOne i p (σ i))
    (t : ℕ) :
    coopProb σ (t + 1) i = ∑ x, outcomeDist σ t x * p (x i) (numCoopOthers x i) := by
  have hstep (h : Fin t → Fin n → Bool) (x : Fin n → Bool) :
      (σ i).coop (t + 1) (Fin.snoc h x) = p (x i) (numCoopOthers x i) := by
    rw [hσ t (Fin.snoc h x), Fin.snoc_last]
  rw [coopProb_eq_sum_histProb, sum_snoc]
  simp only [histProb_snoc, hstep, outcomeDist, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **Akin's lemma for iterated multiplayer dilemmas, summed over rounds.** If player `i` uses the
memory-one strategy `p` (`IsMemoryOne i p (σ i)`) and the other players use any behaviour
strategies, then for every `N`,
`∑_{t < N} ∑_x v_t(x) (p_{S,j} - p^Rep_{S,j}) = q(N) - q(0)`. Here `v_t = outcomeDist σ t` is the
distribution of the round-`t` profile `x`, `S = x i` (`true` for `C`) and `j` are player `i`'s
action and her number of cooperating co-players in `x`, `p_{S,j}` is `p S j`, `p^Rep_{S,j}` is
`1` for `S = C` and `0` for `S = D`, and `q(t) = ∑_x v_t(x) [x i = C]` is the probability that
player `i` cooperates in round `t`.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl. Acad. Sci. USA 111 (2014),
16425–16430, "Memory-One Strategies and Akin's Lemma": the summed identity in the derivation of
Eq. 1, which the authors call Akin's lemma after E. Akin, who first highlighted it for the
pairwise prisoner's dilemma. -/
theorem sum_range_akin {i : Fin n} {p : Bool → ℕ → ℝ} (hσ : IsMemoryOne i p (σ i)) (N : ℕ) :
    ∑ t ∈ range N, ∑ x, outcomeDist σ t x *
        (p (x i) (numCoopOthers x i) - if x i then 1 else 0) =
      coopProb σ N i - coopProb σ 0 i := by
  have hstep (t : ℕ) : ∑ x, outcomeDist σ t x *
      (p (x i) (numCoopOthers x i) - if x i then 1 else 0) =
      coopProb σ (t + 1) i - coopProb σ t i := by
    rw [coopProb_succ_of_isMemoryOne σ hσ, coopProb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [hstep]
  exact Finset.sum_range_sub (fun t => coopProb σ t i) N

/-- **Akin's lemma for iterated multiplayer dilemmas.** If player `i` uses the memory-one strategy
`p` (`IsMemoryOne i p (σ i)`) and the other players use any behaviour strategies, then for every
`N`, `|∑_{t < N} ∑_x v_t(x) (p_{S,j} - p^Rep_{S,j})| ≤ 1`. Here `v_t = outcomeDist σ t` is the
distribution of the round-`t` profile `x`, `S = x i` (`true` for `C`) and `j` are player `i`'s
action and her number of cooperating co-players in `x`, `p_{S,j}` is `p S j`, and `p^Rep_{S,j}`
is `1` for `S = C` and `0` for `S = D`.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl. Acad. Sci. USA 111 (2014),
16425–16430, "Memory-One Strategies and Akin's Lemma": the bound in the derivation of Eq. 1 (the
summed identity divided by the number of rounds has absolute value at most one over that number);
the authors call Eq. 1 Akin's lemma after E. Akin, who first highlighted it for the pairwise
prisoner's dilemma. -/
theorem abs_sum_range_akin_le_one {i : Fin n} {p : Bool → ℕ → ℝ} (hσ : IsMemoryOne i p (σ i))
    (N : ℕ) :
    |∑ t ∈ range N, ∑ x, outcomeDist σ t x *
        (p (x i) (numCoopOthers x i) - if x i then 1 else 0)| ≤ 1 := by
  rw [sum_range_akin σ hσ N]
  have hN := coopProb_mem σ N i
  have h0 := coopProb_mem σ 0 i
  rw [abs_le]
  constructor <;> linarith [hN.1, hN.2, h0.1, h0.2]

/- The players' total mean payoff in the linear public goods game lies in `[0, n (r - 1) c]` when
`c ≥ 0` and `r ≥ 1`. -/
theorem sum_meanPayoff_publicGoods_mem {r c : ℝ} (hc : 0 ≤ c) (hr : 1 ≤ r) (N : ℕ) :
    ∑ k, meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k ∈
      Set.Icc 0 (n * ((r - 1) * c)) := by
  have hrc : 0 ≤ (r - 1) * c := mul_nonneg (by linarith) hc
  have hround (t : ℕ) : ∑ x, outcomeDist σ t x *
      ∑ k, stagePayoff (publicGoodsA n r c) (publicGoodsB n r c) x k ∈
        Set.Icc 0 (n * ((r - 1) * c)) := by
    simp only [sum_stagePayoff_publicGoods]
    have hT (x : Fin n → Bool) : (#{m | x m = true} : ℝ) ≤ n := by
      exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
    constructor
    · exact sum_nonneg fun x _ => mul_nonneg (outcomeDist_nonneg σ t x) (by positivity)
    · calc ∑ x, outcomeDist σ t x * ((r - 1) * c * #{m | x m = true})
          ≤ ∑ x, outcomeDist σ t x * (n * ((r - 1) * c)) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (by nlinarith [hT x]) (outcomeDist_nonneg σ t x)
        _ = n * ((r - 1) * c) := by rw [← sum_mul, sum_outcomeDist, one_mul]
  have hswap : ∑ k, meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k =
      (N : ℝ)⁻¹ * ∑ t ∈ range N, ∑ x, outcomeDist σ t x *
        ∑ k, stagePayoff (publicGoodsA n r c) (publicGoodsB n r c) x k := by
    simp only [meanPayoff, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    simp only [mul_sum]
  rw [hswap]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [mul_nonneg (Nat.cast_nonneg n) hrc]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · exact mul_nonneg (inv_nonneg.2 hN'.le) (sum_nonneg fun t _ => (hround t).1)
  · calc (N : ℝ)⁻¹ * ∑ t ∈ range N, ∑ x, outcomeDist σ t x *
          ∑ k, stagePayoff (publicGoodsA n r c) (publicGoodsB n r c) x k
        ≤ (N : ℝ)⁻¹ * ∑ t ∈ range N, (n * ((r - 1) * c)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => (hround t).2)
            (inv_nonneg.2 hN'.le)
      _ = n * ((r - 1) * c) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN'.ne', one_mul]

end Play

/-! ### Players who all use one memory-one strategy -/

section Symmetric

/- Relabelling the players by a permutation `e` relabels the co-player counts. -/
theorem numCoopOthers_comp_perm (e : Equiv.Perm (Fin n)) (x : Fin n → Bool) (k : Fin n) :
    numCoopOthers (x ∘ e) k = numCoopOthers x (e k) := by
  unfold numCoopOthers
  refine card_bij (fun m _ => e m) (fun m hm => ?_) (fun m₁ _ m₂ _ h => e.injective h)
    (fun m hm => ⟨e.symm m, ?_, by simp⟩)
  · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hm ⊢
    exact ⟨fun h => hm.1 (e.injective h), hm.2⟩
  · simp only [mem_filter, mem_univ, true_and, Function.comp_apply, Equiv.apply_symm_apply] at hm ⊢
    exact ⟨fun h => hm.1 (by rw [← h, Equiv.apply_symm_apply]), hm.2⟩

/- Relabelling the players by `e` relabels the stage payoffs. -/
theorem stagePayoff_comp_perm (a b : ℕ → ℝ) (e : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    (k : Fin n) : stagePayoff a b (x ∘ e) k = stagePayoff a b x (e k) := by
  simp only [stagePayoff, numCoopOthers_comp_perm, Function.comp_apply]

variable (p : Bool → ℕ → ℝ) (p₀ : ℝ) (hp : ∀ S j, j < n → p S j ∈ Set.Icc (0 : ℝ) 1)
  (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)

private theorem memoryOne_coop_relabel (e : Equiv.Perm (Fin n)) (k : Fin n) :
    ∀ (t : ℕ) (h : Fin t → Fin n → Bool),
      (memoryOne k p p₀ hp hp₀).coop t (fun u => h u ∘ e) =
        (memoryOne (e k) p p₀ hp hp₀).coop t h
  | 0, _ => rfl
  | t + 1, h => by
    change p ((h (Fin.last t) ∘ e) k) (numCoopOthers (h (Fin.last t) ∘ e) k) =
      p (h (Fin.last t) (e k)) (numCoopOthers (h (Fin.last t)) (e k))
    rw [numCoopOthers_comp_perm]
    rfl

private theorem profileProb_relabel (e : Equiv.Perm (Fin n)) (t : ℕ) (h : Fin t → Fin n → Bool)
    (x : Fin n → Bool) :
    profileProb (fun m => memoryOne m p p₀ hp hp₀) t (fun u => h u ∘ e) (x ∘ e) =
      profileProb (fun m => memoryOne m p p₀ hp hp₀) t h x := by
  unfold profileProb
  simp only [Function.comp_apply, memoryOne_coop_relabel]
  exact Equiv.prod_comp e fun k => if x k = true then (memoryOne k p p₀ hp hp₀).coop t h
    else 1 - (memoryOne k p p₀ hp hp₀).coop t h

private theorem histProb_relabel (e : Equiv.Perm (Fin n)) :
    ∀ (t : ℕ) (h : Fin t → Fin n → Bool),
      histProb (fun m => memoryOne m p p₀ hp hp₀) t (fun u => h u ∘ e) =
        histProb (fun m => memoryOne m p p₀ hp hp₀) t h
  | 0, _ => rfl
  | t + 1, h => by
    change histProb _ t (fun u => Fin.init h u ∘ e) *
        profileProb _ t (fun u => Fin.init h u ∘ e) (h (Fin.last t) ∘ e) =
      histProb _ t (Fin.init h) * profileProb _ t (Fin.init h) (h (Fin.last t))
    rw [histProb_relabel e t, profileProb_relabel]

/- If every player uses the memory-one strategy `p` with first-round cooperation probability `p₀`,
relabelling the players leaves every round distribution unchanged. -/
theorem outcomeDist_memoryOne_comp_perm (e : Equiv.Perm (Fin n)) (t : ℕ) (x : Fin n → Bool) :
    outcomeDist (fun m => memoryOne m p p₀ hp hp₀) t (x ∘ e) =
      outcomeDist (fun m => memoryOne m p p₀ hp hp₀) t x := by
  unfold outcomeDist
  have hbij : Function.Bijective fun (h : Fin t → Fin n → Bool) => fun u => h u ∘ e := by
    refine ⟨fun h₁ h₂ heq => funext fun u => funext fun k => ?_,
      fun h => ⟨fun u => h u ∘ e.symm, ?_⟩⟩
    · have := congrFun (congrFun heq u) (e.symm k)
      simpa using this
    · funext u k
      simp
  refine (Fintype.sum_bijective _ hbij _ _ fun h => ?_).symm
  rw [histProb_relabel, profileProb_relabel]

/- So, when every player uses the memory-one strategy `p` with first-round cooperation probability
`p₀`, all players have the same mean payoff. -/
theorem meanPayoff_memoryOne_eq (a b : ℕ → ℝ) (N : ℕ) (i k : Fin n) :
    meanPayoff a b (fun m => memoryOne m p p₀ hp hp₀) N i =
      meanPayoff a b (fun m => memoryOne m p p₀ hp hp₀) N k := by
  unfold meanPayoff
  congr 1
  refine sum_congr rfl fun t _ => ?_
  have hbij : Function.Bijective fun (x : Fin n → Bool) => x ∘ Equiv.swap i k :=
    (Equiv.arrowCongr (Equiv.swap i k).symm (Equiv.refl Bool)).bijective
  refine Fintype.sum_bijective _ hbij _ _ fun x => ?_
  rw [outcomeDist_memoryOne_comp_perm, stagePayoff_comp_perm, Equiv.swap_apply_right]

end Symmetric

end Domains.Biology.Ecology.IteratedMultiplayerDilemma
