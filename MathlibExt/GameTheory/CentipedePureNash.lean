/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

/-!
# Complete pure Nash plans for the growing-pot centipede

Each player owns 48 successive binary decisions. The only nonterminal action is to continue,
so one Boolean at each of a player's decision indices describes a complete pure strategy.
Nash comparisons here are from the initial node, not at every subgame.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CentipedePureNash

/-- **Payoffs along the growing-pot centipede.**
For $n$ pairs of decisions remaining, starting at pair index $k$, each player supplies $n$
Boolean actions, with true meaning take. At pair $k$ the first player can stop at $(k+4,k)$;
after a pass the second can stop at $(k+1,k+4)$. Two passes advance the pair index by one.
With no decisions left each receives $k+2$. All dollar payoffs and indices are nonnegative
integers. The textbook game starts at $k=0$ with $n=48$; for $k+n=48$ the recursion
describes the tail starting at pair $k$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 6.1.6, p. 116, and Figure 6.4, p. 118, supply
the game for Exercise 6.1, p. 135. The indexed payoff recursion is defined here. -/
def play : (n k : ℕ) → (Fin n → Bool) → (Fin n → Bool) → ℕ × ℕ
  | 0, k, _, _ => (k + 2, k + 2)
  | n + 1, k, s, t => if s 0 then (k + 4, k) else if t 0 then (k + 1, k + 4)
      else play n (k + 1) (Fin.tail s) (Fin.tail t)

/-- **Pure Nash profiles of the dollar centipede.**
In the finite two-player game beginning with four dollars, the players alternate taking
or passing until the pot reaches 100 dollars, when it is shared equally. A take splits the
current $p$ dollars with $\lfloor(p+4)/2\rfloor$ to the mover and the balance to the other
player. Each of the two 48-entry Boolean plans specifies take or pass at every owned decision,
including unreached ones. From the initial node no full unilateral replacement plan may give
its player a higher dollar payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 6.1, p. 135, asks for the pure equilibria of
Example 6.1.6 and Figure 6.4; the deviation criterion for the stated game is defined here. -/
def IsPureNash (s t : Fin 48 → Bool) : Prop :=
  (∀ s', (play 48 0 s' t).1 ≤ (play 48 0 s t).1) ∧
  (∀ t', (play 48 0 s t').2 ≤ (play 48 0 s t).2)

private abbrev Stable (n k : ℕ) (s t : Fin n → Bool) : Prop :=
  (∀ s', (play n k s' t).1 ≤ (play n k s t).1) ∧
  (∀ t', (play n k s t').2 ≤ (play n k s t).2)

-- Nash optimality descends only along an actually reached continuation. Either player can
-- implement an arbitrary tail deviation by passing once and then following that tail.
private lemma reached_tail {n k : ℕ} {s t : Fin (n + 1) → Bool} (h : Stable _ k s t)
    (hs : s 0 = false) (ht : t 0 = false) : Stable n (k + 1) (Fin.tail s) (Fin.tail t) := by
  constructor
  · intro v
    simpa [play, hs, ht] using h.1 (Fin.cons false v)
  · intro v
    simpa [play, hs, ht] using h.2 (Fin.cons false v)

private lemma first_takes (n k : ℕ) (s t : Fin (n + 1) → Bool) (h : Stable _ k s t) :
    s 0 = true := by
  by_contra! hs
  have hs' : s 0 = false := Bool.eq_false_iff.mpr hs
  have hI := h.1 (fun _ => true)
  have hII := h.2 (fun _ => true)
  cases ht : t 0 with
  | true => simp [play, hs', ht] at hI
  | false =>
    have hu := reached_tail h hs' ht
    cases n with
    | zero => simp [play, hs', ht] at hII
    | succ n =>
      have hl := first_takes n (k + 1) (Fin.tail s) (Fin.tail t) hu
      simp [play, hs', ht, hl] at hII
termination_by n

private lemma other_takes (n k : ℕ) (s t : Fin (n + 2) → Bool) (h : Stable _ k s t) :
    t 0 = true := by
  have hs := first_takes (n + 1) k s t h
  by_contra! ht
  have ht' : t 0 = false := Bool.eq_false_iff.mpr ht
  have hd := h.1 (Fin.cons false (fun _ => true))
  simp [play, hs, ht'] at hd

private lemma takes_stable {n k : ℕ} {s t : Fin (n + 1) → Bool}
    (hs : s 0 = true) (ht : t 0 = true) : Stable _ k s t := by
  constructor
  · intro v; cases hv : v 0 <;> simp [play, hs, ht, hv]
  · intro v; simp [play, hs]

/-- **All pure Nash equilibria of the dollar centipede.**
For the alternating two-player centipede with initial pot four, one-dollar growth per pass,
and terminal equal split at 100, consider any two complete pure plans. A take at pot $p$ pays
$\lfloor(p+4)/2\rfloor$ to the mover and the rest to the opponent. Each player has 48
binary entries, true for taking. The profile is a Nash equilibrium from the initial position
if and only if both first entries are true. Thus the second player must prescribe a take
at pot five even though that node is not reached. Neither player's other 47 entries are
restricted. This is a normal-form classification, not a subgame-perfection requirement.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 6.1, p. 135, asks for the pure equilibria of
Example 6.1.6 (Figure 6.4, p. 118); the full-plan characterization is proved here. -/
theorem isPureNash_iff (s t : Fin 48 → Bool) : IsPureNash s t ↔ s 0 = true ∧ t 0 = true := by
  exact ⟨fun h => ⟨first_takes 47 0 s t h, other_takes 46 0 s t h⟩,
    fun h => takes_stable h.1 h.2⟩

private abbrev Plans := (Fin 48 → Bool) × (Fin 48 → Bool)

private def freeTails : {p : Plans // IsPureNash p.1 p.2} ≃ (Fin 47 → Bool) × (Fin 47 → Bool) where
  toFun p := (Fin.tail p.val.1, Fin.tail p.val.2)
  invFun p := ⟨(Fin.cons true p.1, Fin.cons true p.2),
    (isPureNash_iff ..).mpr ⟨rfl, rfl⟩⟩
  left_inv p := by
    obtain ⟨hs, ht⟩ := (isPureNash_iff ..).mp p.property
    apply Subtype.ext; apply Prod.ext
    · change Fin.cons true (Fin.tail p.val.1) = p.val.1
      rw [← hs, Fin.cons_self_tail]
    · change Fin.cons true (Fin.tail p.val.2) = p.val.2
      rw [← ht, Fin.cons_self_tail]
  right_inv p := by simp

/-- **Counting the complete equilibrium plans.**
For the finite two-player centipede starting at four dollars and ending with a $50$–$50$
split after 96 passes, distinct complete pure strategies are counted separately even when
they differ only after a terminal choice on the equilibrium path. The number of ordered
pairs of such strategies in pure Nash equilibrium is $2^{94}$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 6.1, p. 135, asks for the equilibrium plans;
the exact count is a consequence derived here, not a number supplied by the exercise. -/
theorem card_pureNash : Nat.card {p : (Fin 48 → Bool) × (Fin 48 → Bool) // IsPureNash p.1 p.2} =
    2 ^ 94 := by
  rw [Nat.card_congr freeTails, Nat.card_prod, Nat.card_fun]
  norm_num

end MathlibExt.GameTheory.CentipedePureNash
