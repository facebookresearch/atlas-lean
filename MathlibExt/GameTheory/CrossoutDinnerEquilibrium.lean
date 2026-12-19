/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Crossout equilibrium in Ethiopian Dinner

The player named by `false` is Alice and `true` is Bob. Bob eats last. The computational order
of crossing out is the reverse of the order of eating. Both taste functions are public.
-/

public noncomputable section

namespace MathlibExt.GameTheory.CrossoutDinner

open Finset

variable {M : Type*}

private def axis (k : ℕ) : Bool := decide (k % 2 = 1)

private lemma axis_succ (k : ℕ) : axis (k + 1) = !(axis k) := by
  simp only [axis]; by_cases h : k % 2 = 1 <;> simp [h, show (k + 1) % 2 = 1 ↔ k % 2 ≠ 1 by omega]

variable [Nonempty M] [DecidableEq M] (u : Bool → M → ℝ)

private def least (p : Bool) (S : Finset M) : M :=
  if h : S.Nonempty then (S.exists_min_image (u p) h).choose else Classical.choice ‹Nonempty M›

omit [DecidableEq M] in
private lemma least_spec (p : Bool) {S : Finset M} (h : S.Nonempty) :
    least u p S ∈ S ∧ ∀ x ∈ S, u p (least u p S) ≤ u p x := by
  rw [least, dite_eq_left h]; exact (S.exists_min_image (u p) h).choose_spec

private def rest (D : Finset M) : ℕ → Finset M :=
  Nat.rec D (fun j S => S.erase (least u (axis j) S))

/-- **Crossout labels on a dinner.**
For a finite dinner $D$ on a nonempty label type with decidable equality, let $u$ give the
two players' public real utilities. Alice and Bob alternate deleting their least-valued
remaining item, with Alice deleting first. The label is the morsel at zero-based index $k<|D|$;
out-of-range labels have no game meaning.

Source: Lionel Levine and Katherine E. Stange, [*How to make the most of a shared meal*](https://arxiv.org/pdf/1104.0961v3),
arXiv:1104.0961v3, 26 September 2011, crossout sequence preceding Lemma 2. -/
def label (D : Finset M) (k : ℕ) : M := least u (axis k) (rest u D k)

private lemma rest_succ (D : Finset M) (j : ℕ) : rest u D (j + 1) =
    (rest u D j).erase (label u D j) := rfl

private lemma label_eq (D : Finset M) (j : ℕ) :
    label u D j = least u (axis j) (rest u D j) := rfl

private lemma rest_sub (D : Finset M) (j : ℕ) : rest u D j ⊆ D := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => exact (erase_subset ..).trans ih

private lemma rest_card (D : Finset M) (j : ℕ) : (rest u D j).card = D.card - j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [rest_succ, label_eq]
    by_cases h : (rest u D j).Nonempty
    · rw [card_erase_of_mem (least_spec u _ h).1, ih]; omega
    · have he := not_nonempty_iff_eq_empty.mp h; rw [he] at ih ⊢; simp at ih ⊢; omega

private lemma alive {D : Finset M} {j : ℕ} (hj : j < D.card) : (rest u D j).Nonempty :=
  card_pos.mp (by rw [rest_card]; omega)

private abbrev Strict (D : Finset M) := ∀ p, Set.InjOn (u p) (↑D : Set M)

omit [DecidableEq M] in
private lemma least_same (p : Bool) {S D : Finset M} (hs : S ⊆ D) (hi : Set.InjOn (u p) D)
    (h : least u p D ∈ S) : least u p S = least u p D := by
  have s := least_spec u p (show S.Nonempty from ⟨_, h⟩)
  have d := least_spec u p (show D.Nonempty from ⟨_, hs h⟩)
  exact hi (hs s.1) d.1 (le_antisymm (s.2 _ h) (d.2 _ (hs s.1)))

private lemma rest_mono {S D : Finset M} (h : S ⊆ D) (hi : Strict u D) (j : ℕ) :
    rest u S j ⊆ rest u D j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [rest_succ, rest_succ, label_eq, label_eq]
    intro x hx; obtain ⟨hxne, hxmem⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨?_, ih hxmem⟩
    rintro rfl
    exact hxne (least_same u _ ih ((hi _).mono (rest_sub u D j)) hxmem).symm

/-- **Crossout board monotonicity.**
Let $S\subseteq D$ be finite dinners on a nonempty label type with decidable equality. Each
player's public real utilities distinguish all morsels in $D$. At every zero-based index
$k<|S|$, the utility of the label in $S$ is at least the utility of the label in $D$, measured
by the player doing that deletion: Alice at even indices and Bob at odd indices. Negative
utilities are allowed; the comparison is in the player's preference order.

Source: Levine and Stange, [*How to make the most of a shared meal*](https://arxiv.org/pdf/1104.0961v3),
arXiv:1104.0961v3, 26 September 2011, Lemma 2 (Crossout Board Lemma). -/
theorem board_mono {S D : Finset M} (h : S ⊆ D) (hi : ∀ p, Set.InjOn (u p) (↑D : Set M))
    (k : ℕ) (hk : k < S.card) :
    u (decide (k % 2 = 1)) (label u D k) ≤ u (decide (k % 2 = 1)) (label u S k) := by
  have small := (least_spec u (axis k) (alive u hk)).1
  exact (least_spec u (axis k) (alive u (hk.trans_le (card_le_card h)))).2 _
    (rest_mono u h hi k small)

/-- **Legal strategies for a finite shared meal.**
For a type of morsel labels, a strategy receives a list recording the past choices (most
recent first) and a nonempty finite set of available morsels. It must return a member of
that set. Strategies may use the whole public history, not just the remaining dinner.

Source: Levine and Stange, [*How to make the most of a shared meal*](https://arxiv.org/pdf/1104.0961v3),
arXiv:1104.0961v3, 26 September 2011, strategy definition before Theorem 1; history allowed here. -/
abbrev Strategy (M : Type*) := List M → (D : Finset M) → D.Nonempty → {x // x ∈ D}

/-- **Crossout chooses the last labeled morsel.**
Given two public real-valued taste functions on a nonempty label type with decidable equality,
ignore the history and label the nonempty finite dinner by alternating least favorites,
starting with Alice. Eat the last labeled item. For $n>0$ morsels its zero-based index is
$\max(n-1,0)$. Bob is the last eater, so Bob moves first at odd sizes and Alice at even sizes.

Source: Levine and Stange, [*How to make the most of a shared meal*](https://arxiv.org/pdf/1104.0961v3),
arXiv:1104.0961v3, 26 September 2011, crossout strategy preceding Lemma 2. -/
def crossout : Strategy M := fun _ D h =>
  ⟨label u D (D.card - 1), rest_sub u D _
    ((least_spec u _ (alive u (by have := card_pos.mpr h; omega))).1)⟩

/-- **Real payoff from legal alternating play.**
For public real utilities on a label type with decidable equality, a finite remaining dinner
$D$, a public history $h$ (a list of past choices, most recent first), a pair of legal
strategies $\sigma$ (Alice's is $\sigma$ at `false`, Bob's at `true`) and a player $p$, sum
$p$'s utilities of just the morsels $p$ takes from now on. On a nonempty dinner, the player to
move (Alice at even positive sizes, Bob at odd sizes) applies their own strategy from $\sigma$
to the current history and dinner. The chosen morsel is added to the front of the history and
removed from the dinner, and play continues on the remaining dinner with that history. The
empty dinner pays zero to both players.

Source: Levine and Stange, [*How to make the most of a shared meal*](https://arxiv.org/pdf/1104.0961v3),
arXiv:1104.0961v3, 26 September 2011, score recursion (1). -/
def payoff (σ : Bool → Strategy M) (p : Bool) (h : List M) (D : Finset M) : ℝ :=
  if hn : D.Nonempty then
    let m := σ (axis D.card) h D hn
    (if axis D.card = p then u p m.val else 0) + payoff σ p (m.val :: h) (D.erase m.val)
  else 0
termination_by D.card
decreasing_by exact card_erase_lt_of_mem m.property

-- Synchronized boards agree up to the time of crossing out an item removed in advance.
private lemma same_prefix {D : Finset M} (hi : Strict u D) (k : ℕ) {x : M}
    (hx : x ∈ rest u D k) : rest u (D.erase x) k = (rest u D k).erase x ∧
      ∀ j < k, label u (D.erase x) j = label u D j := by
  induction k with
  | zero => exact ⟨rfl, by omega⟩
  | succ k ih =>
    rw [rest_succ] at hx
    obtain ⟨hne, hm⟩ := mem_erase.mp hx
    obtain ⟨he, hbefore⟩ := ih hm
    have hk : (rest u D k).Nonempty := ⟨_, hm⟩
    have hlabel : label u (D.erase x) k = label u D k := by
      rw [label_eq, label_eq, he]
      apply least_same u _ (erase_subset ..) ((hi _).mono (rest_sub u D k))
      exact mem_erase.mpr ⟨hne.symm, (least_spec u _ hk).1⟩
    refine ⟨?_, fun j hj => ?_⟩
    · rw [rest_succ, rest_succ, he, hlabel]; ext; simp [and_left_comm]
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact hbefore _ hj
      · exact hlabel

private lemma rest_eq (D : Finset M) (k : ℕ) :
    rest u D k = D \ (range k).image (label u D) := by
  classical
  induction k with
  | zero => simp [rest]
  | succ k ih =>
    rw [rest_succ, ih, range_add_one, image_insert]
    ext x; simp; tauto

/-- **Checking a crossout label against its board.**
Given a finite dinner $D$ on a nonempty label type with decidable equality and two real
utility functions, remove the items at indices strictly before the natural index $k$.
If $x$ remains and has strictly lower utility than each other remaining morsel for the player
labeling at $k$ (Alice for even $k$, Bob for odd $k$), then $x$ is the label at $k$.

Source: Levine and Stange, [*How to make the most of a shared meal*](https://arxiv.org/pdf/1104.0961v3),
arXiv:1104.0961v3, 26 September 2011, definition of the crossout sequence preceding Lemma 2 and
the list following it ($m_1$ is Alice's least favourite morsel in $D$, $m_2$ is Bob's least
favourite in $D-m_1$, …). The source assumes strict preferences throughout; here only the strict
minimality of $x$ is assumed. -/
theorem label_of_minimum (D : Finset M) (k : ℕ) (x : M) :
    let S := D \ (range k).image (label u D)
    let p := decide (k % 2 = 1)
    x ∈ S → (∀ y ∈ S, y ≠ x → u p x < u p y) → label u D k = x := by
  dsimp only; rw [← rest_eq]; intro hx hmin
  have hs := least_spec u (axis k) (show (rest u D k).Nonempty from ⟨_, hx⟩)
  by_contra hn
  exact (hmin _ hs.1 hn).not_ge (hs.2 x hx)

private def loss (D : Finset M) (p : Bool) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, if axis j = p then u p (label u D j) else 0

private def value (D : Finset M) (p : Bool) : ℝ := (∑ x ∈ D, u p x) - loss u D p D.card

private lemma erase_value {D : Finset M} {x : M} (hx : x ∈ D) (p : Bool) :
    u p x + value u (D.erase x) p = (∑ y ∈ D, u p y) - loss u (D.erase x) p (D.card - 1) := by
  have h := sum_erase_add D (u p) hx
  unfold value; rw [card_erase_of_mem hx]; linarith

private lemma last_loss {D : Finset M} (hn : D.Nonempty) (p : Bool) :
    loss u D p D.card = loss u D p (D.card - 1) +
      (if axis D.card = p then 0 else u p (label u D (D.card - 1))) := by
  obtain ⟨k, he⟩ : ∃ k, D.card = k + 1 := ⟨D.card - 1, by have := card_pos.mpr hn; omega⟩
  rw [he, Nat.add_sub_cancel, axis_succ]; unfold loss; rw [sum_range_succ]
  cases axis k <;> cases p <;> simp

private lemma main_inequality {D : Finset M} (hi : Strict u D) {x : M} (hx : x ∈ D) :
    let p := axis D.card
    u p x + value u (D.erase x) p ≤ value u D p := by
  dsimp only; rw [erase_value u hx, value, last_loss u ⟨x, hx⟩, ite_eq_left rfl, add_zero]
  apply sub_le_sub_left
  apply sum_le_sum; intro j hj
  have hj' : j < (D.erase x).card := by rw [card_erase_of_mem hx]; exact mem_range.mp hj
  split <;> rename_i h
  · rw [← h]; exact board_mono u (erase_subset x D) hi j hj'
  · exact le_rfl

private lemma cross_eq {D : Finset M} (hi : Strict u D) (hn : D.Nonempty) (p : Bool) (h : List M) :
    let x := (crossout u h D hn).val
    (if axis D.card = p then u p x else 0) + value u (D.erase x) p = value u D p := by
  let k := D.card - 1
  let x := (crossout u h D hn).val
  have hk : k < D.card := by dsimp [k]; have := card_pos.mpr hn; omega
  have hx : x ∈ rest u D k := (least_spec u _ (alive u hk)).1
  have pref := (same_prefix u hi k hx).2
  have eqLoss : loss u (D.erase x) p k = loss u D p k := by
    apply sum_congr rfl; intro j hj; rw [pref j (mem_range.mp hj)]
  have hsum := erase_value u (crossout u h D hn).property p
  change u p x + value u (D.erase x) p = _ - loss u (D.erase x) p k at hsum
  rw [eqLoss] at hsum
  change (if axis D.card = p then u p x else 0) + value u (D.erase x) p = _
  conv_rhs => rw [value]
  rw [last_loss u hn p]; change _ = _ - (loss u D p k + (if _ then 0 else u p x))
  split <;> simp_all; linarith

private lemma actual (p : Bool) (h : List M) (D : Finset M) (hi : Strict u D) :
    payoff u (fun _ => crossout u) p h D = value u D p := by
  rw [payoff]; split <;> rename_i hn
  · dsimp only
    rw [actual p _ _ (fun q => (hi q).mono (erase_subset ..))]
    exact cross_eq u hi hn p h
  · have he := not_nonempty_iff_eq_empty.mp hn; simp [he, value, loss]
termination_by D.card
decreasing_by apply card_erase_lt_of_mem; exact Subtype.property _

/-- **Reading the equilibrium payoff from the labels.**
In a finite dinner $D$ on a nonempty label type with decidable equality, suppose both public
real-valued tastes are injective on $D$. Fix any prior history and either player $p$. With
Bob eating last and both players choosing the last crossout label at each turn, $p$ earns
the total of their values on $D$ minus the values at indices they label: even zero-based
indices for Alice, odd for Bob. Scores add only over the remaining meal.

Source: Levine and Stange, [*How to make the most of a shared meal*](https://arxiv.org/pdf/1104.0961v3),
arXiv:1104.0961v3, 26 September 2011, crossout scores between Lemmas 2 and 3. -/
theorem payoff_crossout (p : Bool) (h : List M) (D : Finset M)
    (hi : ∀ q, Set.InjOn (u q) (↑D : Set M)) :
    payoff u (fun _ => crossout u) p h D = (∑ x ∈ D, u p x) -
      ∑ j ∈ range D.card, if decide (j % 2 = 1) = p then u p (label u D j) else 0 :=
  actual u p h D hi

/-- **An alternative opening cannot improve the mover's crossout payoff.**
For a finite dinner $D$ on a nonempty label type with decidable equality, let the two public
real utility functions each be injective on $D$. After any public history, the mover (Alice
at even sizes, Bob at odd sizes) may eat any $x\in D$. Its utility plus the mover's remaining
payoff if both then play crossout does not exceed that player's payoff under uninterrupted
crossout. Utilities add across the morsels a player eats.

Source: Levine and Stange, [*How to make the most of a shared meal*](https://arxiv.org/pdf/1104.0961v3),
arXiv:1104.0961v3, 26 September 2011, Lemma 3. -/
theorem opening_le (h : List M) (D : Finset M) (hi : ∀ q, Set.InjOn (u q) (↑D : Set M))
    (x : M) (hx : x ∈ D) : let p := decide (D.card % 2 = 1)
    u p x + payoff u (fun _ => crossout u) p (x :: h) (D.erase x) ≤
      payoff u (fun _ => crossout u) p h D := by
  dsimp only
  rw [actual u _ _ _ (fun q => (hi q).mono (erase_subset ..)), actual u _ h D hi]
  exact main_inequality u hi hx

private lemma deviation (p : Bool) (σ : Bool → Strategy M) (opp : ∀ q ≠ p, σ q = crossout u)
    (h : List M) (D : Finset M) (hi : Strict u D) : payoff u σ p h D ≤ value u D p := by
  rw [payoff]; split <;> rename_i hn
  · let x := σ (axis D.card) h D hn
    have ih := deviation p σ opp (x.val :: h) (D.erase x.val)
      (fun q => (hi q).mono (erase_subset ..))
    change (if axis D.card = p then u p x.val else 0) + _ ≤ _
    refine (add_le_add_right (a := (if axis D.card = p then u p x.val else 0)) ih).trans ?_
    by_cases ht : axis D.card = p
    · simpa [ht] using main_inequality u hi x.property
    · have ex : x.val = (crossout u h D hn).val := by dsimp [x]; rw [opp _ ht]
      rw [ex]; exact (cross_eq u hi hn p h).le
  · have he := not_nonempty_iff_eq_empty.mp hn; simp [he, value, loss]
termination_by D.card
decreasing_by exact card_erase_lt_of_mem x.property

/-- **Crossout is subgame-perfect for the shared meal.**
Let $D$ be any finite dinner on a nonempty type of distinguishable morsels with decidable
equality. Each player's public real utilities are pairwise distinct on $D$ and add across
items eaten; they may be negative. After any public history, each turn removes exactly one
remaining morsel. Bob eats last (Bob starts for odd $|D|$, Alice for even $|D|$). For either
player, every legal strategy, even one using the entire history, earns at most the payoff of
crossout against an opponent playing crossout. This holds separately at every remaining
dinner, including the empty one, not only on the equilibrium path.

Source: Levine and Stange, [*How to make the most of a shared meal*](https://arxiv.org/pdf/1104.0961v3),
arXiv:1104.0961v3, 26 September 2011, Theorem 1 (Kohler–Chandrasekaran), Lemmas 2 and 3. -/
theorem subgame_perfect (p : Bool) (σ : Bool → Strategy M) (opp : ∀ q ≠ p, σ q = crossout u)
    (h : List M) (D : Finset M) (strict : ∀ q, Set.InjOn (u q) (↑D : Set M)) :
    payoff u σ p h D ≤ payoff u (fun _ => crossout u) p h D := by
  rw [actual u p h D strict]; exact deviation u p σ opp h D strict

end MathlibExt.GameTheory.CrossoutDinner
