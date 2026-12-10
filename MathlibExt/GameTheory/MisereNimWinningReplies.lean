/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BoutonNim
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# Bouton's strategy for misère Nim

A move shortens exactly one heap, possibly to zero. Taking the final counter loses, so the
player facing no legal move wins. Heaps of size zero may remain in the list.
-/

@[expose] public section

namespace MetaMathlibExt.BoutonNim.Misere

/-- **Legal heap reduction.** For lists $p,q$ of natural heap sizes, $p\to q$ means that one
entry is replaced by a strictly smaller natural number, with all other entries unchanged.

Source: Charles L. Bouton, [*Nim, A Game with a Complete Mathematical Theory*](https://doi.org/10.2307/1967631),
*Annals of Mathematics* 3 (1901–1902), §§1, 5–6, pp. 35, 38–39; list representation. -/
def Move (p q : List ℕ) : Prop :=
  ∃ l r : List ℕ, ∃ a b : ℕ, b < a ∧ p = l ++ a :: r ∧ q = l ++ b :: r

private lemma sum_lt_of_move {p q : List ℕ} (h : Move p q) : q.sum < p.sum := by
  obtain ⟨l, r, a, b, hab, rfl, rfl⟩ := h
  simp only [List.sum_append, List.sum_cons]; omega

/-- **Misère losing position.** The player about to move loses under optimal play exactly
when a move is available and every allowed successor is winning for the opponent. With no
legal move the player to act wins, including at the empty list.

Source: Charles L. Bouton, [*Nim, A Game with a Complete Mathematical Theory*](https://doi.org/10.2307/1967631),
*Annals of Mathematics* 3 (1901–1902), §6, p. 39; recursive normal form for the last-taker-loses
rule, not the normal-play terminal convention. -/
def Losing (p : List ℕ) : Prop :=
  (∃ q, Move p q) ∧ ∀ q, (h : Move p q) → ¬ Losing q
termination_by p.sum
decreasing_by exact sum_lt_of_move h

private abbrev X (p : List ℕ) := p.foldl Nat.xor 0
private abbrev big (p : List ℕ) := p.countP (fun a => decide (1 < a))
private def Safe (p : List ℕ) : Prop :=
  (big p = 0 ∧ p.count 1 % 2 = 1) ∨ (0 < big p ∧ X p = 0)

private lemma counts (l r : List ℕ) (a : ℕ) :
    big (l ++ a :: r) = big (l ++ r) + (if 1 < a then 1 else 0) ∧
    (l ++ a :: r).count 1 = (l ++ r).count 1 + (if a = 1 then 1 else 0) := by
  simp [big, List.countP_cons, List.count_cons, Nat.add_assoc]

private lemma big_zero {p : List ℕ} : big p = 0 ↔ ∀ a ∈ p, a ≤ 1 := by
  simp [big, List.countP_eq_zero]

private local instance : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩

private lemma xor_start (r : List ℕ) (a : ℕ) : r.foldl Nat.xor a = a ^^^ X r := by
  calc
    _ = r.foldl Nat.xor (a ^^^ 0) := by rw [Nat.xor_zero]
    _ = _ := List.foldl_assoc (op := Nat.xor) (a₁ := a) (a₂ := 0)

private lemma xor_heap (l r : List ℕ) (a : ℕ) : X (l ++ a :: r) = a ^^^ X (l ++ r) := by
  simp only [X, List.foldl_append, List.foldl_cons]
  rw [xor_start r, xor_start r (l.foldl Nat.xor 0)]
  change (X l ^^^ a) ^^^ X r = a ^^^ (X l ^^^ X r)
  rw [Nat.xor_comm (X l) a, Nat.xor_assoc]

private lemma xor_small {p : List ℕ} (h : big p = 0) : X p < 2 := by
  induction p with
  | nil => decide
  | cons a r ih =>
    have ha := big_zero.mp h a (by simp)
    have hr := ih (big_zero.mpr fun i hi => big_zero.mp h i (List.mem_cons_of_mem a hi))
    rw [show X (a :: r) = a ^^^ X r from xor_heap [] r a]
    exact Nat.xor_lt_two_pow (n := 1) (by omega) hr

private lemma safe_move {p q : List ℕ} (hs : Safe p) (h : Move p q) : ¬ Safe q := by
  obtain ⟨l, r, a, b, hab, rfl, rfl⟩ := h
  obtain ⟨ba, ca⟩ := counts l r a
  obtain ⟨bb, cb⟩ := counts l r b
  rcases hs with ⟨hb, ho⟩ | ⟨hb, hx⟩
  · have ha : a = 1 := by split at ba <;> omega
    have h0 : b = 0 := by omega
    subst a; subst b
    simp only [lt_self_iff_false, ite_false, ite_true, add_zero, Nat.not_lt_zero,
      Nat.zero_ne_one] at ba ca bb cb
    rintro (⟨_, hh⟩ | ⟨hh, _⟩) <;> omega
  · rw [xor_heap, xor_eq_zero_iff] at hx
    rintro (⟨h0, _⟩ | ⟨_, h0⟩)
    · have hr : big (l ++ r) = 0 := by omega
      have hh := xor_small hr
      split at ba <;> omega
    · rw [xor_heap, xor_eq_zero_iff] at h0
      omega

-- Extract the changed heap from the normal-play theorem and determine its new size from the xor.
private lemma usual_reply {p : List ℕ} (hx : X p ≠ 0) :
    ∃ l r a, p = l ++ a :: r ∧ (X p ^^^ a) < a ∧ X (l ++ (X p ^^^ a) :: r) = 0 := by
  obtain ⟨i, y, hy, hq⟩ := (bouton_nim_p_positions p).2 hx
  let l := p.take i.val
  let r := p.drop (i.val + 1)
  have hp : l ++ p[i.val] :: r = p := by
    rw [List.append_cons, ← List.take_succ_eq_append_getElem i.isLt, List.take_append_drop]
  have hq' : X (l ++ y :: r) = 0 := by
    simpa only [List.set_eq_take_append_cons_drop, ite_eq_left i.isLt, l, r, X] using hq
  have hn := xor_eq_zero_iff.mp ((xor_heap l r y).symm.trans hq')
  have hxa : X p = p[i.val] ^^^ X (l ++ r) := (congrArg X hp.symm).trans (xor_heap l r _)
  have htarget : X p ^^^ p[i.val] = y := by
    rw [hxa, Nat.xor_comm (p[i.val] ^^^ _) _, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hn]
  exact ⟨l, r, p[i.val], hp.symm, htarget ▸ hy, htarget ▸ hq'⟩

private lemma safe_last (l r : List ℕ) (hsmall : big (l ++ r) = 0) :
    Safe (l ++ (if (l ++ r).count 1 % 2 = 0 then 1 else 0) :: r) := by
  split
  · refine Or.inl ⟨by rw [(counts l r 1).1, hsmall]; decide, ?_⟩
    rw [(counts l r 1).2, ite_eq_left rfl]; omega
  · refine Or.inl ⟨by rw [(counts l r 0).1, hsmall]; decide, ?_⟩
    rw [(counts l r 0).2, ite_eq_right Nat.zero_ne_one, Nat.add_zero]; omega

private lemma move_to_safe {p : List ℕ} (hm : ∃ q, Move p q) (hs : ¬ Safe p) :
    ∃ q, Move p q ∧ Safe q := by
  by_cases ht : big p = 0
  · obtain ⟨_, l, r, a, b, hab, rfl, rfl⟩ := hm
    have ha := big_zero.mp ht a (by simp)
    have h1 : a = 1 := by omega
    subst a
    have he : (l ++ 1 :: r).count 1 % 2 ≠ 1 := fun e => hs (.inl ⟨ht, e⟩)
    refine ⟨l ++ 0 :: r, ⟨l, r, 1, 0, by decide, rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
    · simpa [(counts l r 0).1, (counts l r 1).1] using ht
    · rw [(counts l r 1).2] at he; rw [(counts l r 0).2]; simp at he ⊢; omega
  · by_cases hone : big p = 1
    · obtain ⟨a, ha, hbig⟩ := List.countP_pos_iff.mp (show 0 < big p by omega)
      obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ha
      have hb : 1 < a := of_decide_eq_true hbig
      have hr : big (l ++ r) = 0 := by simpa [(counts l r a).1, hb] using hone
      refine ⟨_, ⟨l, r, a, _, ?_, rfl, rfl⟩, safe_last l r hr⟩
      split <;> omega
    · have hxor : X p ≠ 0 := fun hx => hs (.inr ⟨by omega, hx⟩)
      obtain ⟨l, r, a, hp, hlt, hx⟩ := usual_reply hxor
      refine ⟨_, ⟨l, r, a, _, hlt, hp, rfl⟩, Or.inr ⟨?_, hx⟩⟩
      have h := (counts l r a).1
      rw [← hp] at h
      rw [(counts l r _).1]; split at h <;> omega

private lemma safe_nonterminal {p : List ℕ} (hs : Safe p) : ∃ q, Move p q := by
  obtain ⟨a, ha, hpos⟩ : ∃ a ∈ p, 0 < a := by
    rcases hs with ⟨_, ho⟩ | ⟨hb, _⟩
    · exact ⟨1, List.count_pos_iff.mp (by omega), by decide⟩
    · obtain ⟨a, ha, hb⟩ := List.countP_pos_iff.mp hb
      exact ⟨a, ha, (of_decide_eq_true hb : 1 < a).le.trans_lt' (by decide)⟩
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ha
  exact ⟨_, l, r, a, 0, hpos, rfl, rfl⟩

private lemma classify (p : List ℕ) : Losing p ↔ Safe p := by
  rw [Losing]
  constructor
  · rintro ⟨hm, h⟩
    by_contra hs
    obtain ⟨q, hq, hsafe⟩ := move_to_safe hm hs
    exact h q hq ((classify q).mpr hsafe)
  · exact fun hs => ⟨safe_nonterminal hs, fun q hq hL => safe_move hs hq ((classify q).mp hL)⟩
termination_by p.sum
decreasing_by all_goals exact sum_lt_of_move hq

/-- **Bouton's misère criterion.** A finite list $p$ of heap sizes is losing for the player
to act exactly in the following cases: with every heap at most one, the number of ones is
odd; with some heap larger than one, the bitwise XOR over all sizes is zero. Removing the
last counter loses, so an empty board is winning for the player to act.

Source: Charles L. Bouton, [*Nim, A Game with a Complete Mathematical Theory*](https://doi.org/10.2307/1967631),
*Annals of Mathematics* 3 (1901–1902), §§5–6, pp. 38–39, especially §6 on p. 39. -/
theorem losing_iff (p : List ℕ) : Losing p ↔
    (if ∀ a ∈ p, a ≤ 1 then Odd (p.count 1) else p.foldl Nat.xor 0 = 0) := by
  rw [classify]
  by_cases h : big p = 0 <;> simp [Safe, ← big_zero, h, Nat.pos_iff_ne_zero, Nat.odd_iff]

/-- **Unit-heap reply.** If all heaps have size at most one and their unit count is even,
removing a displayed single counter leaves a losing position. The displayed heap excludes
the terminal case, in which no move exists.

Source: Charles L. Bouton, [*Nim, A Game with a Complete Mathematical Theory*](https://doi.org/10.2307/1967631),
*Annals of Mathematics* 3 (1901–1902), §6, p. 39; the move on an even unit count. -/
theorem unit_reply (l r : List ℕ) (h : ∀ v ∈ l ++ r, v ≤ 1)
    (he : (l ++ 1 :: r).count 1 % 2 = 0) :
    Move (l ++ 1 :: r) (l ++ 0 :: r) ∧ Losing (l ++ 0 :: r) := by
  refine ⟨⟨l, r, 1, 0, by decide, rfl, rfl⟩, (classify _).mpr (.inl ⟨?_, ?_⟩)⟩
  · rw [(counts l r 0).1, big_zero.mpr h]; decide
  · rw [(counts l r 1).2, ite_eq_left rfl] at he
    rw [(counts l r 0).2, ite_eq_right Nat.zero_ne_one, Nat.add_zero]; omega

/-- **Last large heap reply.** Suppose the displayed heap $a>1$ is the only large heap in
$l\mathbin{++}[a]\mathbin{++}r$. Leave one counter in it when the other heaps contain an even
number of ones, and zero otherwise. This is legal and leaves the opponent a losing position.

Source: Charles L. Bouton, [*Nim, A Game with a Complete Mathematical Theory*](https://doi.org/10.2307/1967631),
*Annals of Mathematics* 3 (1901–1902), §6, p. 39, parity choice for finite heap lists. -/
theorem last_large_reply (l r : List ℕ) (a : ℕ) (ha : 1 < a) (h : ∀ v ∈ l ++ r, v ≤ 1) :
    let b := if (l ++ r).count 1 % 2 = 0 then 1 else 0
    Move (l ++ a :: r) (l ++ b :: r) ∧ Losing (l ++ b :: r) := by
  exact ⟨⟨l, r, a, _, by split <;> omega, rfl, rfl⟩,
    (classify _).mpr (safe_last l r (big_zero.mpr h))⟩

/-- **XOR reply before the endgame.** If at least two heaps in $p$ exceed one and the XOR
$z$ of the list is nonzero, there is a heap $a$ on which the replacement $a\mapsto z\oplus a$
is legal and leaves a losing misère position.

Source: Charles L. Bouton, [*Nim, A Game with a Complete Mathematical Theory*](https://doi.org/10.2307/1967631),
*Annals of Mathematics* 3 (1901–1902), §§2, 5–6, pp. 36–39, normal move with the misère endgame
excluded. -/
theorem xor_reply {p : List ℕ} (h : 2 ≤ p.countP (fun a => decide (1 < a)))
    (hz : p.foldl Nat.xor 0 ≠ 0) : ∃ l r a, p = l ++ a :: r ∧
      Move p (l ++ (p.foldl Nat.xor 0 ^^^ a) :: r) ∧
      Losing (l ++ (p.foldl Nat.xor 0 ^^^ a) :: r) := by
  obtain ⟨l, r, a, hp, hm, hzero⟩ := usual_reply hz
  refine ⟨l, r, a, hp, ⟨l, r, a, _, hm, hp, rfl⟩, (classify _).mpr (Or.inr ⟨?_, hzero⟩)⟩
  change 2 ≤ big p at h
  have hcnt := (counts l r a).1
  rw [← hp] at hcnt
  rw [(counts l r _).1]; split at hcnt <;> omega

end MetaMathlibExt.BoutonNim.Misere
