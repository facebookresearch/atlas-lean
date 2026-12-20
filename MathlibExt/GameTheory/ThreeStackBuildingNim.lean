/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BoutonNim
public import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Bitwise
import Batteries.Data.Nat.Bitwise.Lemmas

/-!
# Building Nim on three stacks

Players first add tokens one at a time. After the last addition the next player starts normal
Nim on the stacks just built. The two stages share the same alternating turn order.
-/

@[expose] public section

namespace MathlibExt.GameTheory.BuildingNim

open MetaMathlibExt.BoutonNim

private lemma sum_set_lt (p : List ℕ) (i : Fin p.length) (y : ℕ) (h : y < p.get i) :
    (p.set i.val y).sum < p.sum := by
  have he := List.sum_set p i.val p[i.val]
  rw [List.set_getElem_self i.isLt, ite_eq_left i.isLt] at he
  rw [List.sum_set, ite_eq_left i.isLt, he]
  change y < p[i.val] at h
  omega

/-- **Optimal normal-play Nim.** In a list of finite heaps, the player to act loses if every
move wins for the opponent. A legal move replaces the size of a single heap by a smaller
natural number; if no such replacement exists the player loses.

Source: Duchêne, Dufour, Heubach and Larsson, [*Building Nim*](https://arxiv.org/pdf/1502.04068v2),
arXiv:1502.04068v2, 27 August 2015, §1, removal stage and Theorem 1.1. -/
def NimLoses (p : List ℕ) : Prop :=
  ∀ (i : Fin p.length) (y : ℕ), (h : y < p.get i) → ¬ NimLoses (p.set i.val y)
termination_by p.sum
decreasing_by exact sum_set_lt p i y h

private lemma nim_iff (p : List ℕ) : NimLoses p ↔ p.foldl Nat.xor 0 = 0 := by
  rw [NimLoses]
  constructor
  · intro h
    by_contra hn
    obtain ⟨i, y, hy, he⟩ := (bouton_nim_p_positions p).2 hn
    exact h i y hy ((nim_iff _).mpr he)
  · intro h i y hy hL
    exact (bouton_nim_p_positions p).1 h i y hy ((nim_iff _).mp hL)
termination_by p.sum
decreasing_by all_goals exact sum_set_lt p i y hy

/-- **Three-stack two-stage play.** With $r$ tokens still to place and current heights
$(a,b,c)$, `Wins` means the player on turn can force a win. When $r>0$, that player increments
one height and gives the turn to the opponent. At $r=0$ the player on turn plays ordinary
Nim on exactly these heaps. There is no extra pass between stages.

Source: Duchêne, Dufour, Heubach and Larsson, [*Building Nim*](https://arxiv.org/pdf/1502.04068v2),
arXiv:1502.04068v2, 27 August 2015, §1, rules, and §3, Theorem 3.1. -/
def Wins : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, a, b, c => ¬ NimLoses [a, b, c]
  | r + 1, a, b, c => ¬ Wins r (a + 1) b c ∨ ¬ Wins r a (b + 1) c ∨ ¬ Wins r a b (c + 1)

/-- **Winner at the change of stage.** With no tokens left to place, the player on turn wins
from heights $(a,b,c)$ precisely when their bitwise exclusive or is nonzero.

Source: Duchêne, Dufour, Heubach and Larsson, [*Building Nim*](https://arxiv.org/pdf/1502.04068v2),
arXiv:1502.04068v2, 27 August 2015, §1, Theorem 1.1 (Bouton's theorem for three heaps,
credited there to Bouton) and the two-stage rule. -/
theorem wins_zero_iff (a b c : ℕ) : Wins 0 a b c ↔ (a ^^^ b ^^^ c) ≠ 0 := by
  simp only [Wins, nim_iff, List.foldl_cons, List.foldl_nil]
  change (0 ^^^ a ^^^ b ^^^ c ≠ 0) ↔ _
  rw [Nat.zero_xor]

private lemma other_turn (r a b c : ℕ) : ¬ Wins (r + 1) a b c ↔
    Wins r (a + 1) b c ∧ Wins r a (b + 1) c ∧ Wins r a b (c + 1) := by classical simp [Wins]

private lemma swap_first (r a b c : ℕ) : Wins r a b c ↔ Wins r b a c := by
  induction r generalizing a b c with
  | zero => rw [wins_zero_iff, wins_zero_iff, Nat.xor_comm a b]
  | succ r ih =>
    simp only [Wins, ih (a + 1) b c, ih a (b + 1) c, ih a b (c + 1)]
    tauto

private lemma swap_last (r a b c : ℕ) : Wins r a b c ↔ Wins r a c b := by
  induction r generalizing a b c with
  | zero => rw [wins_zero_iff, wins_zero_iff, Nat.xor_right_comm a b c]
  | succ r ih =>
    simp only [Wins, ih (a + 1) b c, ih a (b + 1) c, ih a b (c + 1)]
    tauto

-- Binary facts used in the terminal positions of the two strategies.
private lemma xor_eo (a b : ℕ) : (2 * a) ^^^ (2 * b + 1) = 2 * (a ^^^ b) + 1 :=
  Nat.xor_bit false a true b
private lemma xor_oe (a b : ℕ) : (2 * a + 1) ^^^ (2 * b) = 2 * (a ^^^ b) + 1 :=
  Nat.xor_bit true a false b

private lemma carry_mask (x : ℕ) (h : x ≤ x ^^^ (x + 1)) :
    ∃ e : ℕ, x + 1 = 2 ^ e ∧ x ^^^ (x + 1) = 2 * x + 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    let t := x / 2
    by_cases he : x % 2 = 0
    · have hx : x = 2 * t := by dsimp [t]; omega
      have hz : x ^^^ (x + 1) = 1 := by rw [hx, xor_eo]; simp
      have hx0 : x = 0 := by omega
      exact ⟨0, by simp [hx0], by simp [hx0]⟩
    · have hx : x = 2 * t + 1 := by dsimp [t]; omega
      have hx' : x + 1 = 2 * (t + 1) := by omega
      have hz : x ^^^ (x + 1) = 2 * (t ^^^ (t + 1)) + 1 := by
        conv_lhs => rw [hx', hx, xor_oe]
      obtain ⟨e, hpow, hmask⟩ := ih t (by omega) (by omega)
      exact ⟨e + 1, by rw [hx', pow_succ, ← hpow]; omega, by omega⟩

private lemma xor_complement (e x y : ℕ) (h : x + y + 1 = 2 ^ e) : x ^^^ y = x + y := by
  induction e generalizing x y with
  | zero =>
    simp only [pow_zero] at h
    have hx : x = 0 := by omega
    simp [hx]
  | succ e ih =>
    rw [pow_succ] at h
    let a := x / 2
    let b := y / 2
    have hab : a + b + 1 = 2 ^ e := by dsimp [a, b]; omega
    have he := ih a b hab
    by_cases hx : x % 2 = 0
    · have h1 : x = 2 * a := by dsimp [a]; omega
      have h2 : y = 2 * b + 1 := by dsimp [b]; omega
      rw [h1, h2, xor_eo, he]; omega
    · have h1 : x = 2 * a + 1 := by dsimp [a]; omega
      have h2 : y = 2 * b := by dsimp [b]; omega
      rw [h1, h2, xor_oe, he]; omega

-- After P2's turn the first stack equals the sum of the other two. Each possible placement
-- by P1 has a legal answer maintaining this equality. At exhaustion the sum is a binary mask.
private lemma second_strategy (k x y e : ℕ) (he : x + y + k + 1 = 2 ^ e) :
    ¬ Wins (2 * k) (x + y) x y := by
  induction k generalizing x y with
  | zero =>
    rw [Nat.mul_zero, wins_zero_iff, not_not]
    rw [Nat.xor_assoc, xor_complement e x y (by omega), Nat.xor_self]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, other_turn]
    refine ⟨Or.inr (Or.inl ?_), Or.inl ?_, Or.inl ?_⟩
    · simpa only [show x + 1 + y = x + y + 1 by omega] using ih (x + 1) y (by omega)
    · simpa only [show x + 1 + y = x + y + 1 by omega] using ih (x + 1) y (by omega)
    · simpa only [Nat.add_assoc] using ih x (y + 1) (by omega)

-- After P1 plays, there are two equal smaller stacks. If the last reply breaks that pair,
-- an xor of zero would force the excluded token total by the carry-mask calculation.
private lemma first_strategy (k y x : ℕ) (hle : x ≤ y)
    (hne : ∀ e : ℕ, y + 2 * x + (2 * k + 1) + 2 ≠ 2 ^ e) : ¬ Wins (2 * k + 1) y x x := by
  induction k generalizing y x with
  | zero =>
    rw [other_turn]
    have htop : Wins 0 (y + 1) x x := by simp [wins_zero_iff, Nat.xor_xor_cancel_right]
    have hside : Wins 0 y (x + 1) x := by
      rw [wins_zero_iff, Nat.xor_assoc, ne_eq, Nat.xor_eq_zero_iff]
      intro hz
      rw [Nat.xor_comm (x + 1) x] at hz
      obtain ⟨e, he, hm⟩ := carry_mask x (hz ▸ hle)
      apply hne (e + 2)
      rw [pow_succ, pow_succ, ← he]; omega
    exact ⟨htop, hside, (swap_last 0 ..).mp hside⟩
  | succ k ih =>
    rw [other_turn]
    have htop : Wins (2 * (k + 1)) (y + 1) x x := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      exact Or.inl (ih (y + 2) x (by omega) (fun e he => hne e (by omega)))
    have hside : Wins (2 * (k + 1)) y (x + 1) x := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      by_cases hs : x < y
      · exact Or.inr (Or.inr (ih y (x + 1) (by omega) (fun e he => hne e (by omega))))
      · have hyx : y = x := by omega
        subst y
        exact Or.inr (Or.inl (mt (swap_first (2 * k + 1) x (x + 2) x).mp
          (ih (x + 2) x (by omega) (fun e he => hne e (by omega)))))
    exact ⟨htop, hside, (swap_last _ ..).mp hside⟩

/-- **Three-stack Building Nim classification.** From three empty stacks, players alternately
place $n$ counters, one per move, before continuing with normal Nim. For positive even $n$,
the first player can force a win exactly when $n+2$ is not a power of two. The additive
condition avoids any convention about truncated natural subtraction.

Source: Duchêne, Dufour, Heubach and Larsson, [*Building Nim*](https://arxiv.org/pdf/1502.04068v2),
arXiv:1502.04068v2, 27 August 2015, §3, Theorem 3.1, with the placement invariants of
Lemma 2.1 and the binary endpoint conditions of Lemma 2.2. -/
theorem wins_three_iff (n : ℕ) (hn : 0 < n) (heven : Even n) :
    Wins n 0 0 0 ↔ ∀ e : ℕ, n + 2 ≠ 2 ^ e := by
  obtain ⟨m, hm⟩ := heven
  constructor
  · intro h e he
    cases e with
    | zero => simp at he
    | succ e =>
      have hs : 0 + 0 + m + 1 = 2 ^ e := by rw [pow_succ] at he; omega
      apply second_strategy m 0 0 e hs
      simpa only [Nat.zero_add, show 2 * m = n by omega] using h
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show n = (2 * k + 1) + 1 by omega]
    exact Or.inl (first_strategy k 1 0 (by decide) (fun e he => h e (by omega)))

end MathlibExt.GameTheory.BuildingNim
