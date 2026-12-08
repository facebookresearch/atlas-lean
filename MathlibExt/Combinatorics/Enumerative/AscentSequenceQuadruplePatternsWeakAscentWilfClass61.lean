/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns
import Mathlib.Data.List.Basic


/-!
# Weak-ascent Wilf equivalence in Class 61

A bijection rearranges the distinct positive entries after the initial zeros into decreasing
blocks. The increasing entries in the first family become the block maxima in the second,
preserving the bounds that define weak ascent sequences.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80, Theorem 6.
-/

namespace MetaMathlibExt
namespace weakAscent_wilf_class61

open List

private def forbidden (s : Bool) (a b c : ℕ) : Prop :=
  (a = c ∧ a < b) ∨ (a < b ∧ b = c) ∨
    (b < c ∧ c < a) ∨ (if s then c < a ∧ a < b else b < a ∧ a < c)
private def patterns (s : Bool) : Finset (List ℕ) :=
  {[0, 1, 0], [0, 1, 1], if s then [1, 2, 0] else [1, 0, 2], [2, 0, 1]}
private def avoids (s : Bool) (w : List ℕ) : Prop :=
  ∀ a b c, [a, b, c] <+ w → ¬ forbidden s a b c
private theorem pattern_iff (s : Bool) (w : List ℕ) :
    (∀ p ∈ patterns s, ¬ ContainsPattern w p) ↔ avoids s w := by
  have match_three (p : List ℕ) (hp : p.length = 3) :
      ContainsPattern w p ↔ ∃ a b c, [a, b, c] <+ w ∧
        ∀ i < 3, ∀ j < 3,
          ([a, b, c].getD i 0 < [a, b, c].getD j 0 ↔ p.getD i 0 < p.getD j 0) := by
    constructor
    · rintro ⟨l, hl, he, ho⟩
      obtain ⟨a, b, c, rfl⟩ := length_eq_three.mp (he.trans hp)
      exact ⟨a, b, c, hl, hp ▸ ho⟩
    · rintro ⟨a, b, c, hl, ho⟩
      exact ⟨[a, b, c], hl, hp.symm, hp.symm ▸ ho⟩
  cases s <;> simp only [patterns, Bool.false_eq_true, ite_false, ite_true,
    Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    <;> rw [match_three _ rfl, match_three _ rfl, match_three _ rfl, match_three _ rfl]
    <;> simp only [Nat.forall_lt_succ_left, Nat.not_lt_zero, forall_false,
      List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    <;> simp only [avoids, forbidden, Bool.false_eq_true, ite_false, ite_true]
    <;> grind

private def bounded : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | k, p, a :: t => a ≤ k ∧ bounded (k + if p ≤ a then 1 else 0) a t
private theorem bounded_prev (k p q : ℕ) (l : List ℕ)
    (hp : ∀ a ∈ l, p ≤ a) (hq : ∀ a ∈ l, q ≤ a) :
    bounded k p l ↔ bounded k q l := by
  cases l with
  | nil => rfl
  | cons a t => simp only [bounded, ite_eq_left (hp a (by simp)), ite_eq_left (hq a (by simp))]
private theorem bounded_of_mem (k p : ℕ) (v : List ℕ)
    (hv : ∀ a ∈ v, a ≤ k) : bounded k p v := by
  induction v generalizing k p with
  | nil => trivial
  | cons a v ih =>
    refine ⟨hv a (by simp), ih _ _ (fun b hb => ?_)⟩
    have := hv b (by simp [hb])
    omega
private theorem bounded_append_low (k p : ℕ) (r v : List ℕ)
    (hr : bounded k p r) (hv : ∀ a ∈ v, a ≤ k) : bounded k p (r ++ v) := by
  induction r generalizing k p with
  | nil => exact bounded_of_mem _ _ _ hv
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := hr
    exact ⟨ha, ih _ _ hr (fun b hb => by have := hv b hb; omega)⟩
private theorem bounded_prefix (k p : ℕ) (r v : List ℕ)
    (h : bounded k p (r ++ v)) : bounded k p r := by
  induction r generalizing k p with
  | nil => trivial
  | cons a r ih => exact ⟨h.1, ih _ _ h.2⟩
private theorem bounded_low_prefix (k a p : ℕ) (v r : List ℕ)
    (hv : v.Pairwise (· > ·)) (hle : ∀ x ∈ v, x < p)
    (hp : p ≤ a) (ha : a ≤ k) (hr : ∀ x ∈ r, a < x) :
    bounded k p (v ++ r) ↔ bounded k a r := by
  induction v generalizing p with
  | nil =>
    exact bounded_prev k p a r (fun x hx => by have := hr x hx; omega)
      (fun x hx => (hr x hx).le)
  | cons x v ih =>
    obtain ⟨hx, hv⟩ := pairwise_cons.mp hv
    have hxp := hle x (by simp)
    have hxk : x ≤ k := by omega
    simp only [cons_append, bounded, ite_eq_right (by omega : ¬ p ≤ x), Nat.add_zero,
      hxk, true_and]
    exact ih x hv hx (by omega)
private def node (s : Bool) (a : ℕ) (r v : List ℕ) : List ℕ :=
  a :: (if s then v ++ r else r ++ v)
private theorem bounded_node (s : Bool) (k p a : ℕ) (r v : List ℕ)
    (hp : p < a) (hv : v.Pairwise (· > ·))
    (hl : ∀ x ∈ v, x < a) (hh : ∀ x ∈ r, a < x) :
    bounded k p (node s a r v) ↔ a ≤ k ∧ bounded (k + 1) a r := by
  cases s with
  | false =>
    simp only [node, Bool.false_eq_true, ite_false, bounded, ite_eq_left hp.le]
    constructor
    · intro h; exact ⟨h.1, bounded_prefix _ _ _ _ h.2⟩
    · intro h
      exact ⟨h.1, bounded_append_low _ _ _ _ h.2 (fun x hx => by
        have := hl x hx; omega)⟩
  | true =>
    simp only [node, ite_true, bounded, ite_eq_left hp.le]
    constructor
    · intro h
      exact ⟨h.1, (bounded_low_prefix (k + 1) a a v r hv hl le_rfl (by omega) hh).mp h.2⟩
    · intro h
      exact ⟨h.1, (bounded_low_prefix (k + 1) a a v r hv hl le_rfl (by omega) hh).mpr h.2⟩
private def badDistinct (s : Bool) (a b c : ℕ) : Prop :=
  (b < c ∧ c < a) ∨ (if s then c < a ∧ a < b else b < a ∧ a < c)
private def shape (s : Bool) (w : List ℕ) : Prop :=
  w.Nodup ∧ ∀ a b c, [a, b, c] <+ w → ¬ badDistinct s a b c
private def high (a : ℕ) (t : List ℕ) := t.filter (fun x => decide (a < x))
private def low (a : ℕ) (t : List ℕ) := t.filter (fun x => decide (x < a))
private theorem head_partition (s : Bool) (a : ℕ) (t : List ℕ) (h : shape s (a :: t)) :
    a :: t = node s a (high a t) (low a t) ∧
      (low a t).Pairwise (· > ·) ∧ shape s (high a t) := by
  have hne : ∀ x ∈ t, x ≠ a := by
    intro x hx he
    exact (nodup_cons.mp h.1).1 (he ▸ hx)
  have hp : t.Pairwise (fun b c => if s then a < b → a < c else b < a → c < a) := by
    apply pairwise_of_forall_sublist
    intro b c hs
    have hab := hne b (hs.subset (by simp))
    have hac := hne c (hs.subset (by simp))
    have he := h.2 a b c (hs.cons_cons a)
    cases s <;> simp only [badDistinct, Bool.false_eq_true, ite_false, ite_true] at he ⊢
      <;> omega
  have partition (l : List ℕ) (hn : ∀ x ∈ l, x ≠ a)
      (hh : l.Pairwise (fun b c => if s then a < b → a < c else b < a → c < a)) :
      l = if s then low a l ++ high a l else high a l ++ low a l := by
    induction l with
    | nil => cases s <;> rfl
    | cons b l ih =>
      obtain ⟨hb, ht⟩ := pairwise_cons.mp hh
      have hba := hn b (by simp)
      have hi := ih (fun x hx => hn x (by simp [hx])) ht
      cases s <;> by_cases hab : a < b
      · have hbl : ¬ b < a := by omega
        simpa [low, high, filter_cons, hab, hbl, Bool.false_eq_true]
          using congrArg (b :: ·) hi
      · have hz : high a l = [] := by
          apply filter_eq_nil_iff.mpr
          intro c hc
          have := hb c hc
          simp only [Bool.false_eq_true, ite_false] at this
          simp only [decide_eq_true_eq]
          omega
        simp only [high] at hz
        simpa [low, high, filter_cons, Bool.false_eq_true, hab, (by omega : b < a), hz]
          using congrArg (b :: ·) hi
      · have hz : low a l = [] := by
          apply filter_eq_nil_iff.mpr
          intro c hc
          have := hb c hc
          simp only [ite_true] at this
          simp only [decide_eq_true_eq]
          omega
        simp only [low] at hz
        have hbl : ¬ b < a := by omega
        simpa [low, high, filter_cons, hab, hbl, hz]
          using congrArg (b :: ·) hi
      · simpa [low, high, filter_cons, hab, (by omega : b < a)]
          using congrArg (b :: ·) hi
  refine ⟨by simpa only [node] using congrArg (a :: ·) (partition t hne hp), ?_, ?_⟩
  · apply pairwise_of_forall_sublist
    intro b c hs
    have hb : b < a := (mem_filter.mp (hs.subset (by simp))).2 |> of_decide_eq_true
    have hc : c < a := (mem_filter.mp (hs.subset (by simp))).2 |> of_decide_eq_true
    have hs' := hs.trans (filter_sublist (p := fun x => decide (x < a)) (l := t))
    have hd : b ≠ c := by simpa using (nodup_cons.mp h.1).2.sublist hs'
    have he := h.2 a b c (hs'.cons_cons a)
    dsimp [badDistinct] at he
    omega
  · exact ⟨(nodup_cons.mp h.1).2.filter _, fun b c d hs =>
      h.2 b c d ((hs.trans (filter_sublist)).cons a)⟩

private theorem shape_node (s : Bool) (a : ℕ) (r v : List ℕ)
    (hv : v.Pairwise (· > ·)) (hl : ∀ x ∈ v, x < a)
    (hh : ∀ x ∈ r, a < x) (hr : shape s r) : shape s (node s a r v) := by
  have hd : v.Nodup := hv.imp (fun h => ne_of_gt h)
  have har : a ∉ r := fun hx => (hh a hx).ne rfl
  have hav : a ∉ v := fun hx => (hl a hx).ne rfl
  have sep : ∀ x ∈ r, ∀ y ∈ v, x ≠ y := by
    intro x hx y hy
    have := hh x hx
    have := hl y hy
    omega
  have hp : (node s a r v).Nodup := by
    cases s with
    | false => exact nodup_cons.mpr ⟨by simp [har, hav], nodup_append.mpr ⟨hr.1, hd, sep⟩⟩
    | true => exact nodup_cons.mpr ⟨by simp [har, hav],
        nodup_append.mpr ⟨hd, hr.1, fun x hx y hy => (sep y hy x hx).symm⟩⟩
  refine ⟨hp, ?_⟩
  intro x y z hs
  have hvshape : ∀ x y z, [x, y, z] <+ v → ¬ badDistinct s x y z := by
    intro x y z hs
    have he := hv.sublist hs
    simp at he
    cases s <;> simp only [badDistinct, Bool.false_eq_true, ite_false, ite_true] <;> omega
  change [x, y, z] <+ a :: (if s then v ++ r else r ++ v) at hs
  rcases cons_sublist_cons'.mp hs with hskip | ⟨hxa, hpair⟩
  · have hs := hskip
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hs
    · have hsplit : [x, y, z] <+ r ∨ ([x, y] <+ r ∧ z ∈ v) ∨
        (x ∈ r ∧ [y, z] <+ v) ∨ [x, y, z] <+ v := by
        rw [sublist_append_iff] at hs
        simpa [cons_eq_append_iff, or_and_right, exists_or, and_assoc, or_comm,
          or_left_comm, or_assoc] using hs
      rcases hsplit with hs | ⟨hxy, hz⟩ | ⟨hx, hyz⟩ | hs
      · exact hr.2 x y z hs
      · have hx := hh x (hxy.subset (by simp))
        have hy := hh y (hxy.subset (by simp))
        have hz := hl z hz
        simp only [badDistinct, Bool.false_eq_true, ite_false]
        omega
      · have hx := hh x hx
        have hz := hl z (hyz.subset (by simp))
        have hy := hv.sublist hyz
        simp at hy
        simp only [badDistinct, Bool.false_eq_true, ite_false]
        omega
      · exact hvshape x y z hs
    · have hsplit : [x, y, z] <+ v ∨ ([x, y] <+ v ∧ z ∈ r) ∨
        (x ∈ v ∧ [y, z] <+ r) ∨ [x, y, z] <+ r := by
        rw [sublist_append_iff] at hs
        simpa [cons_eq_append_iff, or_and_right, exists_or, and_assoc, or_comm,
          or_left_comm, or_assoc] using hs
      rcases hsplit with hs | ⟨hxy, hz⟩ | ⟨hx, hyz⟩ | hs
      · exact hvshape x y z hs
      · have hx := hl x (hxy.subset (by simp))
        have hy := hl y (hxy.subset (by simp))
        have hz := hh z hz
        simp only [badDistinct, ite_true]
        omega
      · have hx := hl x hx
        have hy := hh y (hyz.subset (by simp))
        have hz := hh z (hyz.subset (by simp))
        simp only [badDistinct, ite_true]
        omega
      · exact hr.2 x y z hs
  · subst a
    have hs := hpair
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hs
    · have hsplit : [y, z] <+ r ∨ (y ∈ r ∧ z ∈ v) ∨ [y, z] <+ v := by
        rw [sublist_append_iff] at hs
        simpa [cons_eq_append_iff, or_and_right, exists_or, and_assoc, or_comm,
          or_left_comm, or_assoc] using hs
      rcases hsplit with hs | ⟨hy, hz⟩ | hs
      · have := hh y (hs.subset (by simp))
        have := hh z (hs.subset (by simp))
        simp only [badDistinct, Bool.false_eq_true, ite_false]; omega
      · have := hh y hy
        have := hl z hz
        simp only [badDistinct, Bool.false_eq_true, ite_false]; omega
      · have hd := hv.sublist hs
        have := hl z (hs.subset (by simp))
        have := hl y (hs.subset (by simp))
        simp at hd
        simp only [badDistinct, Bool.false_eq_true, ite_false]; omega
    · have hsplit : [y, z] <+ v ∨ (y ∈ v ∧ z ∈ r) ∨ [y, z] <+ r := by
        rw [sublist_append_iff] at hs
        simpa [cons_eq_append_iff, or_and_right, exists_or, and_assoc, or_comm,
          or_left_comm, or_assoc] using hs
      rcases hsplit with hs | ⟨hy, hz⟩ | hs
      · have hd := hv.sublist hs
        have := hl z (hs.subset (by simp))
        have := hl y (hs.subset (by simp))
        simp at hd
        simp only [badDistinct, ite_true]; omega
      · have := hl y hy
        have := hh z hz
        simp only [badDistinct, ite_true]; omega
      · have := hh y (hs.subset (by simp))
        have := hh z (hs.subset (by simp))
        simp only [badDistinct, ite_true]; omega

private def turn (s : Bool) (w : List ℕ) : List ℕ :=
  match w with
  | [] => []
  | a :: t => node (!s) a (turn s (high a t)) (low a t)
termination_by w.length
decreasing_by
  have := length_filter_le (fun x => decide (a < x)) t
  simp only [high, length_cons]
  omega
private theorem turn_node (s : Bool) (a : ℕ) (r v : List ℕ)
    (hh : ∀ x ∈ r, a < x) (hl : ∀ x ∈ v, x < a) :
    turn s (node s a r v) = node (!s) a (turn s r) v := by
  have rh : high a r = r := filter_eq_self.mpr (by simpa using hh)
  have rl : low a r = [] := filter_eq_nil_iff.mpr (by
    intro x hx
    simp only [decide_eq_true_eq]
    have := hh x hx
    omega)
  have vh : high a v = [] := filter_eq_nil_iff.mpr (by
    intro x hx
    simp only [decide_eq_true_eq]
    have := hl x hx
    omega)
  have vl : low a v = v := filter_eq_self.mpr (by simpa using hl)
  dsimp only [high, low] at rh rl vh vl
  cases s <;> simp only [node, Bool.false_eq_true, ite_false, ite_true, turn,
    Bool.not_false, Bool.not_true, high, low, filter_append, rh, rl, vh, vl,
    nil_append, append_nil]
private theorem turn_spec (s : Bool) (k p : ℕ) (w : List ℕ)
    (hw : shape s w) (hp : ∀ a ∈ w, p < a) (hb : bounded k p w) :
    (turn s w).Perm w ∧ shape (!s) (turn s w) ∧ bounded k p (turn s w) ∧
      turn (!s) (turn s w) = w := by
  cases w with
  | nil => simp [turn, shape, bounded]
  | cons a t =>
    obtain ⟨he, hv, hr⟩ := head_partition s a t hw
    have hl : ∀ x ∈ low a t, x < a := by simp [low]
    have hh : ∀ x ∈ high a t, a < x := by simp [high]
    have hpa := hp a (by simp)
    have hbound := (bounded_node s k p a (high a t) (low a t) hpa hv hl hh).mp (he ▸ hb)
    obtain ⟨hperm, hshape, hbounded, hinv⟩ := turn_spec s (k + 1) a (high a t) hr hh hbound.2
    have hh' : ∀ x ∈ turn s (high a t), a < x := fun x hx => hh x (hperm.mem_iff.mp hx)
    have ht : turn s (a :: t) = node (!s) a (turn s (high a t)) (low a t) := by rw [turn]
    refine ⟨?_, ht ▸ shape_node (!s) a _ _ hv hl hh' hshape, ?_, ?_⟩
    · rw [ht, he]
      cases s <;> simp only [node, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true]
      · exact (hperm.append_left _).trans (perm_append_comm ..) |>.cons a
      · exact (hperm.append_right _).trans (perm_append_comm ..) |>.cons a
    · rw [ht]
      exact (bounded_node (!s) k p a _ _ hpa hv hl hh').mpr ⟨hbound.1, hbounded⟩
    · rw [ht, turn_node (!s) a _ _ hh' hl, hinv, Bool.not_not]
      exact he.symm
termination_by w.length
decreasing_by
  subst_vars
  have := length_filter_le (fun x => decide (a < x)) t
  simp only [high, length_cons]
  omega

private theorem bounded_iff (k p : ℕ) (l : List ℕ) :
    bounded k p l ↔ ∀ i (hi : i < l.length),
      l[i] ≤ k + wordWeakAscents (p :: l.take i) := by
  induction l generalizing k p with
  | nil => simp [bounded]
  | cons a l ih =>
    change (a ≤ k ∧ bounded (k + if p ≤ a then 1 else 0) a l) ↔ _
    rw [ih]
    constructor
    · intro h i hi
      cases i with
      | zero => simpa [wordWeakAscents] using h.1
      | succ i =>
        simpa [take_succ_cons, wordWeakAscents, Nat.add_assoc] using
          h.2 i (by simpa using hi)
    · intro h
      have hzero := h 0 (by simp)
      rw [getElem_cons_zero] at hzero
      refine ⟨by simpa [wordWeakAscents] using hzero, ?_⟩
      intro i hi
      have hnext := h (i + 1) (by simpa using hi)
      rw [getElem_cons_succ] at hnext
      simpa [take_succ_cons, wordWeakAscents, Nat.add_assoc] using hnext
private theorem weak_cons_iff (t : List ℕ) :
    IsWeakAscentSeq (0 :: t) ↔ bounded 1 0 t := by
  rw [bounded_iff]
  constructor
  · intro h i hi
    have hnext := h.2 (i + 1) (by simpa using hi)
    rw [getElem_cons_succ] at hnext
    simpa [take_succ_cons, Nat.add_comm] using hnext
  · intro h
    refine ⟨by simp, ?_⟩
    intro i hi
    cases i with
    | zero => simp
    | succ i => simpa [take_succ_cons, Nat.add_comm] using h i (by simpa using hi)
private theorem bounded_zeros (b k : ℕ) (t : List ℕ) :
    bounded b 0 (replicate k 0 ++ t) ↔ bounded (b + k) 0 t := by
  induction k generalizing b with
  | zero => simp
  | succ k ih => simp [replicate_succ, bounded, ih, Nat.add_comm,
      Nat.add_left_comm]
private theorem weak_zeros_iff (k : ℕ) (t : List ℕ) :
    IsWeakAscentSeq (replicate (k + 1) 0 ++ t) ↔ bounded (k + 1) 0 t := by
  rw [replicate_succ, cons_append, weak_cons_iff, bounded_zeros]
  rw [Nat.add_comm]
private theorem avoids_zeros_iff (s : Bool) (k : ℕ) (t : List ℕ)
    (ht : ∀ a ∈ t, 0 < a) : avoids s (replicate (k + 1) 0 ++ t) ↔ shape s t := by
  constructor
  · intro h
    refine ⟨pairwise_of_forall_sublist ?_, ?_⟩
    · intro a b hs he
      subst b
      have ha := ht a (hs.subset (by simp))
      have hz : [0] <+ replicate (k + 1) 0 := singleton_sublist.mpr (by simp)
      exact h 0 a a (hz.append hs) (Or.inr (Or.inl ⟨ha, rfl⟩))
    · intro a b c hs hb
      have he := h a b c (sublist_append_of_sublist_right hs)
      exact he (Or.inr (Or.inr hb))
  · intro h a b c hs
    have split : [a, b, c] <+ replicate (k + 1) 0 ∨
        ([a, b] <+ replicate (k + 1) 0 ∧ c ∈ t) ∨
        (a ∈ replicate (k + 1) 0 ∧ [b, c] <+ t) ∨ [a, b, c] <+ t := by
      rw [sublist_append_iff] at hs
      simpa [cons_eq_append_iff, or_and_right, exists_or, and_assoc, or_comm, or_left_comm,
        or_assoc] using hs
    rcases split with hs | ⟨hs, hc⟩ | ⟨ha, hs⟩ | hs
    · have ha := eq_of_mem_replicate (hs.subset (by simp : a ∈ [a, b, c]))
      have hb := eq_of_mem_replicate (hs.subset (by simp : b ∈ [a, b, c]))
      have hc := eq_of_mem_replicate (hs.subset (by simp : c ∈ [a, b, c]))
      cases s <;> simp [forbidden, ha, hb, hc]
    · have ha := eq_of_mem_replicate (hs.subset (by simp : a ∈ [a, b]))
      have hb := eq_of_mem_replicate (hs.subset (by simp : b ∈ [a, b]))
      have hc := ht c hc
      cases s <;> simp [forbidden, ha, hb]
    · have ha := eq_of_mem_replicate ha
      have hb := ht b (hs.subset (by simp))
      have hc := ht c (hs.subset (by simp))
      have hd : b ≠ c := by simpa using h.1.sublist hs
      cases s <;> simp only [forbidden, ha, Bool.false_eq_true, ite_false, ite_true] <;> omega
    · have hd := h.1.sublist hs
      have hb := h.2 a b c hs
      simp at hd
      cases s <;> simp only [forbidden, badDistinct, Bool.false_eq_true, ite_false,
        ite_true] at hb ⊢ <;> omega

private theorem split_zeros (w : List ℕ) :
    ∃ k t, w = replicate k 0 ++ t ∧ (t = [] ∨ ∃ a l, t = a :: l ∧ a ≠ 0) := by
  induction w with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons a w ih =>
    by_cases ha : a = 0
    · obtain ⟨k, t, he, ht⟩ := ih
      exact ⟨k + 1, t, by simp [replicate_succ, ha, he], ht⟩
    · exact ⟨0, a :: w, rfl, Or.inr ⟨a, w, rfl, ha⟩⟩
private theorem positive_suffix (s : Bool) (k : ℕ) (a : ℕ) (t : List ℕ)
    (ha : a ≠ 0) (h : avoids s (replicate (k + 1) 0 ++ a :: t)) :
    ∀ x ∈ a :: t, 0 < x := by
  intro x hx
  rcases mem_cons.mp hx with rfl | hx
  · omega
  · by_contra he
    have hz : x = 0 := by omega
    have hs : [0, a, x] <+ replicate (k + 1) 0 ++ a :: t :=
      (singleton_sublist.mpr (by simp)).append ((singleton_sublist.mpr hx).cons_cons a)
    exact h 0 a x hs (Or.inl ⟨hz.symm, by omega⟩)
private def flip (s : Bool) (w : List ℕ) : List ℕ :=
  w.takeWhile (· == 0) ++ turn s (w.dropWhile (· == 0))
private theorem flip_zeros (s : Bool) (k : ℕ) (t : List ℕ)
    (ht : ∀ a ∈ t, 0 < a) :
    flip s (replicate k 0 ++ t) = replicate k 0 ++ turn s t := by
  have hk : ∀ a ∈ replicate k 0, (a == 0) = true := by simp +contextual
  have hdrop : t.dropWhile (· == 0) = t := by
    cases t with
    | nil => rfl
    | cons a t => have ha := ht a (by simp); simp [ha.ne']
  have htake : t.takeWhile (· == 0) = [] := by
    cases t with
    | nil => rfl
    | cons a t => have ha := ht a (by simp); simp [ha.ne']
  simp only [flip, dropWhile_append_of_pos hk, takeWhile_append_of_pos hk,
    hdrop, htake, append_nil]
private theorem flip_spec (s : Bool) (w : List ℕ) (hw : IsWeakAscentSeq w)
    (ha : avoids s w) :
    (flip s w).length = w.length ∧ IsWeakAscentSeq (flip s w) ∧
      avoids (!s) (flip s w) ∧ flip (!s) (flip s w) = w := by
  by_cases he : w = []
  · subst w
    simp [flip, turn, IsWeakAscentSeq, avoids]
  obtain ⟨k, t, hwt, ht⟩ := split_zeros w
  have hk : k ≠ 0 := by
    intro hk
    subst k
    simp only [replicate_zero, nil_append] at hwt
    subst w
    rcases ht with rfl | ⟨a, l, rfl, hne⟩
    · exact he rfl
    · have hzero := hw.1 (by simp)
      rw [getElem_cons_zero] at hzero
      exact hne hzero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hpos : ∀ a ∈ t, 0 < a := by
    rcases ht with rfl | ⟨a, l, rfl, hne⟩
    · simp
    · exact positive_suffix s k a l hne (hwt ▸ ha)
  have hshape := (avoids_zeros_iff s k t hpos).mp (hwt ▸ ha)
  have hb := (weak_zeros_iff k t).mp (hwt ▸ hw)
  obtain ⟨hperm, hshape', hb', hinv⟩ := turn_spec s (k + 1) 0 t hshape hpos hb
  have hpos' : ∀ a ∈ turn s t, 0 < a := fun a hx => hpos a (hperm.mem_iff.mp hx)
  rw [hwt, flip_zeros s (k + 1) t hpos]
  refine ⟨?_, (weak_zeros_iff k _).mpr hb', (avoids_zeros_iff (!s) k _ hpos').mpr hshape', ?_⟩
  · simp only [length_append, hperm.length_eq]
  · rw [flip_zeros (!s) (k + 1) _ hpos', hinv]

end weakAscent_wilf_class61

open weakAscent_wilf_class61

/-- **Weak-ascent Wilf equivalence in Class 61.** For every natural number $n$, the number of
weak ascent sequences of length $n$ avoiding every pattern in $\{010, 011, 102, 201\}$ equals the
number avoiding every pattern in $\{010, 011, 120, 201\}$.

That is, the two sets are WA-Wilf equivalent.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 6 (`integers-2025-A80-thm-6`). -/
public theorem weakAscent_wilf_class61 (n : ℕ) :
    (weakAscentAvoiders {[0, 1, 0], [0, 1, 1], [1, 0, 2], [2, 0, 1]} n).ncard =
      (weakAscentAvoiders {[0, 1, 0], [0, 1, 1], [1, 2, 0], [2, 0, 1]} n).ncard
    := by
  have maps (s : Bool) (w : List ℕ) (hw : w ∈ weakAscentAvoiders (patterns s) n) :
      flip s w ∈ weakAscentAvoiders (patterns (!s)) n ∧ flip (!s) (flip s w) = w := by
    obtain ⟨hlen, hweak, havoid⟩ := hw
    obtain ⟨hl, hw, ha, hi⟩ := flip_spec s w hweak ((pattern_iff s w).mp havoid)
    exact ⟨⟨hl.trans hlen, hw, (pattern_iff (!s) _).mpr ha⟩, hi⟩
  apply Set.ncard_congr'
  exact {
    toFun := fun w => ⟨flip false w, (maps false w w.property).1⟩
    invFun := fun w => ⟨flip true w, (maps true w w.property).1⟩
    left_inv := fun w => Subtype.ext (maps false w w.property).2
    right_inv := fun w => Subtype.ext (maps true w w.property).2 }

end MetaMathlibExt
