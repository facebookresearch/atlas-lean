/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Multiset.Lattice
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic

/-!
# Maximum multiplicity in unbounded Greedy Nim

**Parity of the largest heaps.**
A position is a finite multiset of natural heap sizes. Each turn strictly reduces one heap
of maximum size. In normal play the losing positions have an even number of positive maxima.
In misère play this remains true above size one, but at sizes zero and one the losing count
is odd. These are outcome statements, not formulas for Grundy values.

Source: N. Omiya, R. Yoshinaka and A. Shinohara,
[*Misère Greedy Nim and Misère Bounded Greedy Nim*](https://arxiv.org/html/2506.04657v1),
arXiv:2506.04657v1 (5 June 2025), §4, Definition 6 and Theorems 4–5; Theorem 4 is credited
there to M. H. Albert and R. J. Nowakowski.
-/

@[expose] public section

namespace MathlibExt.GameTheory.GreedyNim

open Multiset

/-- **Legal unbounded greedy move.**
For finite multisets $S,T$ of natural heap sizes, a move from $S$ to $T$ replaces one copy
of a maximum $m$ by any natural $y<m$. Every other heap is unchanged. Equal-sized heaps are
interchangeable, so a tie does not restrict which maximal heap can be used. Zero heaps may
remain on the board but cannot be played.

Source: N. Omiya, R. Yoshinaka and A. Shinohara,
[*Misère Greedy Nim and Misère Bounded Greedy Nim*](https://arxiv.org/html/2506.04657v1),
arXiv:2506.04657v1 (5 June 2025), §4.1; multisets implement the unordered heaps here. -/
inductive Move : Multiset ℕ → Multiset ℕ → Prop
  | reduce (r : Multiset ℕ) {m y : ℕ} (largest : r.sup ≤ m) (smaller : y < m) :
      Move (m ::ₘ r) (y ::ₘ r)

private theorem decrease {s t : Multiset ℕ} (h : Move s t) : t.sum < s.sum := by
  cases h; simp only [sum_cons]; omega

/-- **Loss under the chosen last-move convention.**
For a finite multiset $S$ of natural sizes, `Losing mis S` means the next player loses, with
`mis` true for misère and false for normal play. A nonterminal position loses when all legal
replies win for the next player. With no available move the player to move loses in normal
play and wins in misère play. Each move lowers the total number of stones.

Source: N. Omiya, R. Yoshinaka and A. Shinohara,
[*Misère Greedy Nim and Misère Bounded Greedy Nim*](https://arxiv.org/html/2506.04657v1),
arXiv:2506.04657v1 (5 June 2025), §§2 and 4, for the two conventions and greedy moves. -/
def Losing (mis : Bool) (s : Multiset ℕ) : Prop :=
  (mis = false ∨ ∃ t, Move s t) ∧ ∀ t, ∀ _ : Move s t, ¬ Losing mis t
termination_by s.sum
decreasing_by apply decrease; assumption

/-- **Multiplicity of the positive maximum.**
For a finite multiset $S$ of natural heap sizes, count the copies of its largest size if at
least one heap is nonempty. Return zero if every heap is empty, including when $S$ has no
heaps at all. In the latter cases the maximum is represented by zero.

Source: N. Omiya, R. Yoshinaka and A. Shinohara,
[*Misère Greedy Nim and Misère Bounded Greedy Nim*](https://arxiv.org/html/2506.04657v1),
arXiv:2506.04657v1 (5 June 2025), §4.2, Definition 6; the empty multiset is included here. -/
def multiplicity (s : Multiset ℕ) : ℕ := if s.sup = 0 then 0 else s.count s.sup

private def C (mis : Bool) (s : Multiset ℕ) :=
  multiplicity s % 2 = if mis = true ∧ s.sup ≤ 1 then 1 else 0

private theorem top_mem (s : Multiset ℕ) (pos : 0 < s.sup) : s.sup ∈ s := by
  induction s using Multiset.induction_on with
  | empty => simp at pos
  | cons a r ih =>
    simp only [sup_cons] at pos ⊢
    by_cases h : r.sup ≤ a
    · simp [max_eq_left h]
    · rw [max_eq_right (by omega)]; exact mem_cons_of_mem (ih (by omega))

private theorem same_options {m : ℕ} {r t : Multiset ℕ} (largest : r.sup ≤ m) :
    Move (m ::ₘ r) t ↔ ∃ y < m, t = y ::ₘ r := by
  constructor
  · intro h
    generalize hs : m ::ₘ r = s at h
    cases h with
    | @reduce r' m' y hr hy =>
      have eq := congrArg Multiset.sup hs
      simp only [sup_cons, max_eq_left largest, max_eq_left hr] at eq
      subst m'
      have := (cons_inj_right m).mp hs
      subst r'; exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩; exact .reduce _ largest hy

private theorem at_zero (mis : Bool) {s : Multiset ℕ} (h : s.sup = 0) : C mis s ↔ mis = false := by
  cases mis <;> simp [C, multiplicity, h]

private theorem at_top (mis : Bool) {m : ℕ} {r : Multiset ℕ} (hr : r.sup ≤ m) (hm : 0 < m) :
    C mis (m ::ₘ r) ↔ (r.count m + 1) % 2 = if mis = true ∧ m ≤ 1 then 1 else 0 := by
  simp [C, multiplicity, sup_cons, max_eq_left hr, hm.ne']

-- With another copy at the top, every move has the same effect on the relevant count.
private theorem tied (mis : Bool) {r : Multiset ℕ} {m y : ℕ} (hr : r.sup = m) (hy : y < m) :
    C mis (y ::ₘ r) ↔ ¬ C mis (m ::ₘ r) := by
  rw [at_top mis hr.le (by omega)]
  unfold C multiplicity
  simp only [sup_cons, hr, max_eq_right hy.le, ite_eq_right (by omega : m ≠ 0),
    count_cons_of_ne hy.ne']
  split <;> omega

-- Against a unique maximum of size at least two, deleting it or matching the next maximum
-- offers opposite parities. When no positive heap remains, the second possible target is one.
private theorem unique_large (mis : Bool) {r : Multiset ℕ} {m : ℕ} (hr : r.sup < m) (hm : 1 < m) :
    ¬ C mis (m ::ₘ r) ∧ ∃ y < m, (y = 0 ∨ y = max 1 r.sup) ∧ C mis (y ::ₘ r) := by
  have absent : r.count m = 0 := count_eq_zero.mpr (fun h => hr.not_ge (le_sup h))
  constructor
  · rw [at_top mis hr.le (by omega), absent]; simp [hm.not_ge]
  · by_cases h0 : r.sup = 0
    · have none : r.count 1 = 0 := count_eq_zero.mpr (fun h => by have := le_sup h; omega)
      cases mis
      · exact ⟨0, by omega, Or.inl rfl, (at_zero false (by simp [sup_cons, h0])).mpr rfl⟩
      · exact ⟨1, hm, Or.inr (by simp [h0]),
          (at_top true (by omega) (by omega)).mpr (by simp [none])⟩
    · have flip := tied mis (m := r.sup) (y := 0) rfl (by omega)
      by_cases hc : C mis (r.sup ::ₘ r)
      · exact ⟨r.sup, hr, Or.inr (by omega), hc⟩
      · exact ⟨0, by omega, Or.inl rfl, flip.mpr hc⟩

private theorem local_rule (mis : Bool) (s : Multiset ℕ) : C mis s ↔
    (mis = false ∨ ∃ t, Move s t) ∧ ∀ t, Move s t → ¬ C mis t := by
  by_cases h0 : s.sup = 0
  · have stuck (t : Multiset ℕ) : ¬ Move s t := by
      rintro ⟨r,hr,hy⟩; simp only [sup_cons, max_eq_left hr] at h0; omega
    simp [at_zero mis h0, stuck]
  · obtain ⟨r,he⟩ := exists_cons_of_mem (top_mem s (by omega))
    generalize hm : s.sup = m at *
    have pos : 0 < m := by omega
    have largest : r.sup ≤ m := by rw [he, sup_cons] at hm; omega
    rw [he]
    have movable : ∃ t, Move (m ::ₘ r) t := ⟨0 ::ₘ r, .reduce _ largest pos⟩
    simp only [movable, or_true, true_and]
    simp only [same_options largest, forall_exists_index, and_imp]
    by_cases tie : r.sup = m
    · constructor
      · intro hc t y hy eq; subst t; exact fun h => (tied mis tie hy).mp h hc
      · intro all; by_contra hn; exact all _ 0 pos rfl ((tied mis tie pos).mpr hn)
    · by_cases big : 1 < m
      · obtain ⟨bad, y, hy, _, win⟩ := unique_large mis (by omega : r.sup < m) big
        exact iff_of_false bad (fun all => all _ y hy rfl win)
      · obtain rfl : m = 1 := by omega
        have empty : r.sup = 0 := by omega
        have cnt : r.count 1 = 0 := count_eq_zero.mpr (fun h => by have := le_sup h; omega)
        have opp : C mis (0 ::ₘ r) ↔ mis = false := at_zero mis (by simp [sup_cons, empty])
        rw [at_top mis largest pos, cnt]
        cases mis <;> simp_all

private theorem classify (mis : Bool) (s : Multiset ℕ) : Losing mis s ↔ C mis s := by
  induction s using (measure (fun s : Multiset ℕ => s.sum)).wf.induction with
  | h s ih =>
    rw [Losing.eq_1, local_rule mis s]
    apply and_congr_right; intro _
    exact forall_congr' fun t => forall_congr' fun h => not_congr (ih t (decrease h))

/-- **Normal play: even multiplicity loses.**
For any finite multiset $S$ of natural heap sizes, with the normal last-move rule, the next
player loses exactly when the number of heaps tied at a positive maximum is even. In a
terminal position that count is zero and the player without a move loses.

Source: N. Omiya, R. Yoshinaka and A. Shinohara,
[*Misère Greedy Nim and Misère Bounded Greedy Nim*](https://arxiv.org/html/2506.04657v1),
arXiv:2506.04657v1 (5 June 2025), §4.2, Theorem 4, attributed there to M. H. Albert and
R. J. Nowakowski. -/
theorem normal_losing_iff (s : Multiset ℕ) : Losing false s ↔ multiplicity s % 2 = 0 := by
  simpa [C] using classify false s

/-- **Misère play: the parity reverses on units.**
For any finite multiset $S$ of natural heap sizes, when taking the last stone loses, the next
player loses exactly in two cases: the largest heap has size at most one and positive maximum
multiplicity is odd, or the largest size is at least two and that multiplicity is even. The
empty multiset and every all-zero position are wins for the player to move.

Source: N. Omiya, R. Yoshinaka and A. Shinohara,
[*Misère Greedy Nim and Misère Bounded Greedy Nim*](https://arxiv.org/html/2506.04657v1),
arXiv:2506.04657v1 (5 June 2025), §4.2, Theorem 5. -/
theorem misere_losing_iff (s : Multiset ℕ) : Losing true s ↔
    (s.sup ≤ 1 ∧ multiplicity s % 2 = 1) ∨ (2 ≤ s.sup ∧ multiplicity s % 2 = 0) := by
  rw [classify]; unfold C; by_cases h : s.sup ≤ 1 <;> simp [h]; omega

/-- **Two candidate replies at a unique large maximum.**
Let $R$ be any finite multiset of natural heap sizes and let $m\ge 2$ strictly exceed its
maximum $b$ (zero for an empty $R$). For either convention, indicated by a Boolean that is
true for misère and false for normal play, at least one of the reductions of $m$ to zero or
to $\max(1,b)$ is legal and leaves the opponent a losing position. The other heaps remain $R$.

Source: N. Omiya, R. Yoshinaka and A. Shinohara,
[*Misère Greedy Nim and Misère Bounded Greedy Nim*](https://arxiv.org/html/2506.04657v1),
arXiv:2506.04657v1 (5 June 2025), §4.2, proof of Theorem 5 for a remainder of zeros and units;
the two-target statement for arbitrary remainders and both conventions is proved here. -/
theorem unique_max_winning_reduction (mis : Bool) (r : Multiset ℕ) (m : ℕ)
    (hr : r.sup < m) (hm : 2 ≤ m) : ∃ y, (y = 0 ∨ y = max 1 r.sup) ∧
      Move (m ::ₘ r) (y ::ₘ r) ∧ Losing mis (y ::ₘ r) := by
  obtain ⟨y, hy, target, hc⟩ := (unique_large mis hr hm).2
  exact ⟨y, target, .reduce _ hr.le hy, (classify mis _).mpr hc⟩

end MathlibExt.GameTheory.GreedyNim
