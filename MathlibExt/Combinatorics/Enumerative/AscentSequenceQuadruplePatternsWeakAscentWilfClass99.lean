/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns

/-!
# Weak ascent Wilf equivalence, class 99

A bijection takes the distinct tail after the leading zeros from an increasing prefix followed
by a decreasing suffix to successive decreasing blocks. The increasing prefix entries become
the block maxima. The inverse moves each block's smaller entries to the end. The bijection
preserves length, the weak ascent bounds, and avoidance of the respective pattern sets.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 5 (`integers-2025-A80-thm-5`).
-/

namespace MetaMathlibExt
namespace weakAscent_wilf_class99

private def arrange (side : Bool) (w : List ℕ) : List ℕ :=
  match w with
  | [] => []
  | a :: t =>
    let low := t.filter (· < a)
    let high := arrange side (t.filter (a < ·))
    a :: (if side then low ++ high else high ++ low)
termination_by w.length
decreasing_by
  simp only [List.length_unattach]
  have := List.length_filter_le (fun x : {x // x ∈ t} => decide (a < x.val)) t.attach
  simpa only [List.length_attach, List.length_cons] using Nat.lt_succ_of_le this

private inductive Shape (side : Bool) : ℕ → List ℕ → Prop where
  | nil (b : ℕ) : Shape side b []
  | cons {b a : ℕ} {u v : List ℕ} (ha : a ≤ b)
      (hu : ∀ x ∈ u, a < x) (hv : ∀ x ∈ v, x < a)
      (hs : v.Pairwise (· > ·)) (h : Shape side (b + 1) u) :
      Shape side b (a :: (if side then v ++ u else u ++ v))

private theorem arrange_mem (side : Bool) (w : List ℕ) (x : ℕ) :
    x ∈ arrange side w → x ∈ w := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    cases w with
    | nil => simp [arrange]
    | cons a t =>
      have ih' := ih (t.filter (a < ·)) (by
        have := List.length_filter_le (fun x => decide (a < x)) t
        change (t.filter (a < ·)).length < t.length + 1
        omega)
      cases side <;> simp only [arrange, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.mem_append] <;> intro hx <;> rcases hx with hx | hx | hx
      all_goals first
        | exact Or.inl hx
        | exact Or.inr (List.mem_of_mem_filter hx)
        | exact Or.inr (List.mem_of_mem_filter (ih' hx))

private theorem arrange_block (side : Bool) (a : ℕ) (u v : List ℕ)
    (hu : ∀ x ∈ u, a < x) (hv : ∀ x ∈ v, x < a) :
    arrange side (a :: (if !side then v ++ u else u ++ v)) =
      a :: (if side then v ++ arrange side u else arrange side u ++ v) := by
  have huf : u.filter (fun x => decide (a < x)) = u :=
    List.filter_eq_self.mpr (by simpa using hu)
  have hvf : v.filter (fun x => decide (x < a)) = v :=
    List.filter_eq_self.mpr (by simpa using hv)
  have hul : u.filter (fun x => decide (x < a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [Bool.not_eq_true, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr (hu x hx).le
  have hvh : v.filter (fun x => decide (a < x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [Bool.not_eq_true, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr (hv x hx).le
  cases side <;> simp [arrange, List.filter_append, huf, hvf, hul, hvh]

private theorem arrange_shape {side : Bool} {b : ℕ} {w : List ℕ}
    (h : Shape (!side) b w) : Shape side b (arrange side w) := by
  induction h with
  | nil => simpa [arrange] using Shape.nil (side := side) _
  | @cons b a u v ha hu hv hs h ih =>
    rw [arrange_block side a u v hu hv]
    exact Shape.cons ha (fun x hx => hu x (arrange_mem side u x hx)) hv hs ih

private theorem arrange_inverse {side : Bool} {b : ℕ} {w : List ℕ}
    (h : Shape (!side) b w) : arrange (!side) (arrange side w) = w := by
  induction h with
  | nil => simp [arrange]
  | @cons b a u v ha hu hv hs h ih =>
    rw [arrange_block side a u v hu hv]
    have hm : ∀ x ∈ arrange side u, a < x :=
      fun x hx => hu x (arrange_mem side u x hx)
    have hb := arrange_block (!side) a (arrange side u) v hm hv
    simp only [Bool.not_not] at hb
    rw [hb, ih]

private theorem arrange_length {side : Bool} {b : ℕ} {w : List ℕ}
    (h : Shape (!side) b w) : (arrange side w).length = w.length := by
  induction h with
  | nil => simp [arrange]
  | @cons b a u v ha hu hv hs h ih =>
    rw [arrange_block side a u v hu hv]
    cases side <;> simp [ih, Nat.add_comm]

private theorem shape_nodup {side : Bool} {b : ℕ} {w : List ℕ}
    (h : Shape side b w) : w.Nodup := by
  induction h with
  | nil => simp
  | @cons b a u v ha hu hv hs h ih =>
    have hn : v.Nodup := hs.imp (fun h => Nat.ne_of_gt h)
    have hd : List.Disjoint u v := by
      rw [List.disjoint_left]
      intro x hx hy
      have := hu x hx
      have := hv x hy
      omega
    have hu' : a ∉ u := by intro hm; have := hu a hm; omega
    have hv' : a ∉ v := by intro hm; have := hv a hm; omega
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons, List.mem_append,
        not_or, hu', hv', and_self]
      refine ⟨not_false, ?_⟩
      exact List.nodup_append.mpr ⟨ih, hn, by
        intro x hx y hy hxy
        subst y
        exact hd hx hy⟩
    · simp only [↓reduceIte, List.nodup_cons, List.mem_append,
        not_or, hu', hv', and_self]
      refine ⟨not_false, ?_⟩
      exact List.nodup_append.mpr ⟨hn, ih, by
        intro x hx y hy hxy
        subst y
        exact hd hy hx⟩

private def StepBound (b prev : ℕ) : List ℕ → Prop
  | [] => True
  | a :: t => a ≤ b ∧ StepBound (b + if prev ≤ a then 1 else 0) a t

private theorem stepBound_iff (b prev : ℕ) (w : List ℕ) :
    StepBound b prev w ↔ ∀ i (hi : i < w.length),
      w[i] ≤ b + wordWeakAscents (prev :: w.take i) := by
  induction w generalizing b prev with
  | nil => simp [StepBound]
  | cons a t ih =>
    rw [StepBound, ih]
    constructor
    · rintro ⟨ha, ht⟩ i hi
      cases i with
      | zero => simpa [wordWeakAscents] using ha
      | succ i =>
        have hh := ht i (by simpa using hi)
        simpa [wordWeakAscents, Nat.add_assoc] using hh
    · intro ht
      have ha := ht 0 (by simp)
      change a ≤ b at ha
      refine ⟨ha, ?_⟩
      intro i hi
      have hh := ht (i + 1) (by simpa using hi)
      simpa [wordWeakAscents, Nat.add_assoc] using hh

private theorem weak_zero_iff (w : List ℕ) :
    IsWeakAscentSeq (0 :: w) ↔ StepBound 1 0 w := by
  rw [stepBound_iff]
  constructor
  · intro h i hi
    have hh := h.2 (i + 1) (by simpa using hi)
    simpa [Nat.add_comm] using hh
  · intro h
    refine ⟨by simp, ?_⟩
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      have hh := h i (by simpa using hi)
      simpa [Nat.add_comm] using hh

private theorem stepBound_small (b prev : ℕ) (w : List ℕ)
    (h : ∀ x ∈ w, x ≤ b) : StepBound b prev w := by
  induction w generalizing b prev with
  | nil => trivial
  | cons a t ih =>
    refine ⟨h a (by simp), ih _ _ ?_⟩
    intro x hx
    have := h x (by simp [hx])
    split <;> omega

private theorem stepBound_append_small (b prev : ℕ) (u v : List ℕ)
    (h : ∀ x ∈ v, x ≤ b) : StepBound b prev (u ++ v) ↔ StepBound b prev u := by
  induction u generalizing b prev with
  | nil => simp [StepBound, stepBound_small b prev v h]
  | cons a u ih =>
    have hv : ∀ x ∈ v, x ≤ b + if prev ≤ a then 1 else 0 := by
      intro x hx
      have := h x hx
      split <;> omega
    simpa only [List.cons_append, StepBound] using and_congr_right (fun _ => ih _ _ hv)

private theorem stepBound_prev (b prev : ℕ) (u : List ℕ)
    (h : ∀ x ∈ u, prev ≤ x) : StepBound b prev u ↔ StepBound b 0 u := by
  cases u with
  | nil => rfl
  | cons a t => simp [StepBound, h a (by simp)]

private theorem stepBound_low (b prev : ℕ) (u v : List ℕ)
    (hb : prev ≤ b) (hu : ∀ x ∈ u, prev < x) (hv : ∀ x ∈ v, x < prev)
    (hs : v.Pairwise (· > ·)) :
    StepBound b prev (v ++ u) ↔ StepBound b 0 u := by
  induction v generalizing prev with
  | nil => exact stepBound_prev b prev u (fun x hx => (hu x hx).le)
  | cons a v ih =>
    have ha := hv a (by simp)
    have hv' := (List.pairwise_cons.mp hs).1
    have hs' := (List.pairwise_cons.mp hs).2
    have hu' : ∀ x ∈ u, a < x := fun x hx => lt_trans ha (hu x hx)
    have ih' := ih a (by omega) hu' hv' hs'
    simpa [StepBound, Nat.not_le.mpr ha, show a ≤ b by omega] using ih'

private theorem stepBound_block (side : Bool) (b a : ℕ) (u v : List ℕ)
    (hu : ∀ x ∈ u, a < x) (hv : ∀ x ∈ v, x < a) (hs : v.Pairwise (· > ·)) :
    StepBound b 0 (a :: (if side then v ++ u else u ++ v)) ↔
      a ≤ b ∧ StepBound (b + 1) 0 u := by
  by_cases ha : a ≤ b
  · cases side
    · have hh := stepBound_append_small (b + 1) a u v (fun x hx => by
        have := hv x hx
        omega)
      have hp := stepBound_prev (b + 1) a u (fun x hx => (hu x hx).le)
      simp only [Bool.false_eq_true, ↓reduceIte, StepBound, Nat.zero_le, ↓reduceIte]
      rw [hh, hp]
    · have hh := stepBound_low (b + 1) a u v (by omega) hu hv hs
      simpa [StepBound] using and_congr_right (fun _ : a ≤ b => hh)
  · simp [StepBound, ha]

private def OrderAvoid (side : Bool) (w : List ℕ) : Prop :=
  ∀ a b c, [a, b, c].Sublist w →
    ¬ ((b < c ∧ c < a) ∨ (if side then c < a ∧ a < b else b < a ∧ a < c))

private theorem orderAvoid_sub {side : Bool} {u w : List ℕ}
    (h : OrderAvoid side w) (hs : u.Sublist w) : OrderAvoid side u :=
  fun a b c ht => h a b c (ht.trans hs)

private theorem threshold_pair {side : Bool} {a x y : ℕ} {t : List ℕ}
    (h : OrderAvoid side (a :: t)) (hp : [x, y].Sublist t) :
    ¬ (if side then a < x ∧ y < a else x < a ∧ a < y) := by
  have ht := h a x y (hp.cons_cons a)
  cases side <;> simp only [OrderAvoid, Bool.false_eq_true, ↓reduceIte] at * <;> omega

private theorem low_sorted {side : Bool} {a : ℕ} {t : List ℕ}
    (h : OrderAvoid side (a :: t)) (hn : (a :: t).Nodup) :
    (t.filter (· < a)).Pairwise (· > ·) := by
  apply List.pairwise_of_forall_sublist
  intro x y hp
  have ht := hp.trans List.filter_sublist
  have hm := List.mem_filter.mp (hp.subset (by simp : x ∈ [x, y]))
  have hm' := List.mem_filter.mp (hp.subset (by simp : y ∈ [x, y]))
  have hne : x ≠ y := by
    have hh := (List.nodup_cons.mp hn).2.sublist ht
    simpa using hh
  have hb := h a x y (ht.cons_cons a)
  simp only [decide_eq_true_eq] at hm hm'
  omega

private def patterns (side : Bool) : Finset (List ℕ) :=
  if side then {[0, 1, 1], [1, 0, 0], [1, 2, 0], [2, 0, 1]}
  else {[0, 1, 1], [1, 0, 0], [1, 0, 2], [2, 0, 1]}

private theorem tail_distinct {side : Bool} {a : ℕ} {t : List ℕ}
    (ha : 0 < a)
    (h : ∀ p ∈ patterns side, ¬ ContainsPattern (0 :: a :: t) p) :
    (a :: t).Nodup := by
  apply List.pairwise_of_forall_sublist
  intro x y hp hxy
  subst y
  by_cases hx : x = 0
  · subst x
    have ht : [0, 0].Sublist t := by
      rcases List.cons_sublist_cons'.mp hp with hs | ⟨heq, hs⟩
      · exact hs
      · omega
    apply h [1, 0, 0] (by cases side <;> simp [patterns])
    refine ⟨[a, 0, 0], (ht.cons_cons a).cons 0, rfl, ?_⟩
    simp only [List.length_cons, List.length_nil, Nat.forall_lt_succ_left]
    simp [List.getD, ha]
  · apply h [0, 1, 1] (by cases side <;> simp [patterns])
    refine ⟨[0, x, x], hp.cons_cons 0, rfl, ?_⟩
    simp only [List.length_cons, List.length_nil, Nat.forall_lt_succ_left]
    simp [List.getD, Nat.pos_of_ne_zero hx]

private theorem tail_order {side : Bool} {w : List ℕ}
    (h : ∀ p ∈ patterns side, ¬ ContainsPattern (0 :: w) p) :
    OrderAvoid side w := by
  intro a b c ht hb
  rcases hb with ⟨hbc, hca⟩ | hb
  · apply h [2, 0, 1] (by cases side <;> simp [patterns])
    refine ⟨[a, b, c], ht.cons 0, rfl, ?_⟩
    simp only [List.length_cons, List.length_nil, Nat.forall_lt_succ_left]
    simp [List.getD]
    omega
  · cases side
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb
      apply h [1, 0, 2] (by simp [patterns])
      refine ⟨[a, b, c], ht.cons 0, rfl, ?_⟩
      simp only [List.length_cons, List.length_nil, Nat.forall_lt_succ_left]
      simp [List.getD]
      omega
    · simp only [↓reduceIte] at hb
      apply h [1, 2, 0] (by simp [patterns])
      refine ⟨[a, b, c], ht.cons 0, rfl, ?_⟩
      simp only [List.length_cons, List.length_nil, Nat.forall_lt_succ_left]
      simp [List.getD]
      omega

private theorem ordered_filter (p : ℕ → Bool) (w : List ℕ)
    (h : ∀ x y, [x, y].Sublist w → p x = false → p y = true → False) :
    w = w.filter p ++ w.filter (fun x => !(p x)) := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have ih' := ih (fun x y ht => h x y (ht.cons a))
    cases hp : p a
    · have hn : ∀ x ∈ t, p x = false := by
        intro x hx
        cases hx' : p x
        · rfl
        · exact False.elim (h a x ((List.singleton_sublist.mpr hx).cons_cons a) hp hx')
      have ht : t.filter p = [] := List.filter_eq_nil_iff.mpr (by simpa using hn)
      have ht' : t.filter (fun x => !(p x)) = t :=
        List.filter_eq_self.mpr (by simpa using hn)
      simp [hp, ht, ht']
    · simpa [List.filter_cons, hp] using congrArg (List.cons a) ih'

private theorem order_split {side : Bool} {a : ℕ} {t : List ℕ}
    (hn : (a :: t).Nodup) (h : OrderAvoid side (a :: t)) :
    t = if side then t.filter (· < a) ++ t.filter (a < ·)
      else t.filter (a < ·) ++ t.filter (· < a) := by
  have hm : ∀ x ∈ t, x ≠ a := by
    intro x hx hxa
    subst x
    exact (List.nodup_cons.mp hn).1 hx
  cases side
  · have hh := ordered_filter (fun x => decide (a < x)) t (by
      intro x y ht hx hy
      have hn' := hm x (ht.subset (by simp))
      have hb := threshold_pair h ht
      simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hx hy
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      omega)
    have hf : t.filter (fun x => !decide (a < x)) = t.filter (· < a) := by
      apply List.filter_congr
      intro x hx
      have := hm x hx
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    simpa only [Bool.false_eq_true, ↓reduceIte, hf] using hh
  · have hh := ordered_filter (fun x => decide (x < a)) t (by
      intro x y ht hx hy
      have hn' := hm x (ht.subset (by simp))
      have hb := threshold_pair h ht
      simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hx hy
      simp only [↓reduceIte] at hb
      omega)
    have hf : t.filter (fun x => !decide (x < a)) = t.filter (a < ·) := by
      apply List.filter_congr
      intro x hx
      have := hm x hx
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    simpa only [↓reduceIte, hf] using hh

private theorem shape_of_order {side : Bool} {b : ℕ} {w : List ℕ}
    (hn : w.Nodup) (h : OrderAvoid side w) (hb : StepBound b 0 w) :
    Shape side b w := by
  induction w using (measure List.length).wf.induction generalizing b with
  | h w ih =>
    cases w with
    | nil => exact Shape.nil _
    | cons a t =>
      have hu : ∀ x ∈ t.filter (a < ·), a < x := by simp
      have hv : ∀ x ∈ t.filter (· < a), x < a := by simp
      have hs := low_sorted h hn
      have ht := order_split hn h
      have hb' := (stepBound_block side b a _ _ hu hv hs).mp (ht ▸ hb)
      have hsub : (t.filter (a < ·)).Sublist (a :: t) := List.filter_sublist.cons a
      have hi := ih (t.filter (a < ·)) (by
        change (t.filter (a < ·)).length < t.length + 1
        have := List.length_filter_le (fun x => decide (a < x)) t
        omega) (hn.sublist hsub) (orderAvoid_sub h hsub) hb'.2
      simpa only [← ht] using Shape.cons hb'.1 hu hv hs hi

private theorem order_of_sorted {side : Bool} {w : List ℕ}
    (h : w.Pairwise (· > ·)) : OrderAvoid side w := by
  intro x y z ht hb
  have hs := h.sublist ht
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hs
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;> omega

private theorem order_block (side : Bool) (a : ℕ) (u v : List ℕ)
    (hu : ∀ x ∈ u, a < x) (hv : ∀ x ∈ v, x < a) (hs : v.Pairwise (· > ·))
    (h : OrderAvoid side u) :
    OrderAvoid side (a :: (if side then v ++ u else u ++ v)) := by
  intro x y z ht hb
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht hb h
    rcases List.cons_sublist_cons'.mp ht with htriple | ⟨heq, hpair⟩
    · have ht' : [x, y, z].Sublist u ∨ ([x, y].Sublist u ∧ z ∈ v) ∨
        (x ∈ u ∧ [y, z].Sublist v) ∨ [x, y, z].Sublist v := by
        simpa [List.cons_eq_append_iff, or_and_right, exists_or, and_assoc,
          or_comm, or_left_comm, or_assoc] using List.sublist_append_iff.mp htriple
      rcases ht' with ht | ⟨hxy, hz⟩ | ⟨hx, hyz⟩ | ht
      · exact h x y z ht hb
      · have hx' := hu x (hxy.subset (by simp))
        have hy' := hu y (hxy.subset (by simp))
        have hz' := hv z hz
        omega
      · have hx' := hu x hx
        have hy' := hv y (hyz.subset (by simp))
        have hz' := hv z (hyz.subset (by simp))
        have hyz' : y > z := by simpa using hs.sublist hyz
        omega
      · exact order_of_sorted (side := false) hs x y z ht hb
    · subst x
      have ht' : [y, z].Sublist u ∨ (y ∈ u ∧ z ∈ v) ∨ [y, z].Sublist v := by
        simpa [List.cons_eq_append_iff, or_and_right, exists_or, and_assoc,
          or_comm, or_left_comm] using List.sublist_append_iff.mp hpair
      rcases ht' with ht | ⟨hy, hz⟩ | ht
      · have hy' := hu y (ht.subset (by simp))
        have hz' := hu z (ht.subset (by simp))
        omega
      · have hy' := hu y hy
        have hz' := hv z hz
        omega
      · have hy' := hv y (ht.subset (by simp))
        have hz' := hv z (ht.subset (by simp))
        have hyz' : y > z := by simpa using hs.sublist ht
        omega
  · simp only [↓reduceIte] at ht hb h
    rcases List.cons_sublist_cons'.mp ht with htriple | ⟨heq, hpair⟩
    · have ht' : [x, y, z].Sublist v ∨ ([x, y].Sublist v ∧ z ∈ u) ∨
        (x ∈ v ∧ [y, z].Sublist u) ∨ [x, y, z].Sublist u := by
        simpa [List.cons_eq_append_iff, or_and_right, exists_or, and_assoc,
          or_comm, or_left_comm, or_assoc] using List.sublist_append_iff.mp htriple
      rcases ht' with ht | ⟨hxy, hz⟩ | ⟨hx, hyz⟩ | ht
      · exact order_of_sorted (side := true) hs x y z ht hb
      · have hx' := hv x (hxy.subset (by simp))
        have hy' := hv y (hxy.subset (by simp))
        have hz' := hu z hz
        omega
      · have hx' := hv x hx
        have hy' := hu y (hyz.subset (by simp))
        have hz' := hu z (hyz.subset (by simp))
        omega
      · exact h x y z ht hb
    · subst x
      have ht' : [y, z].Sublist v ∨ (y ∈ v ∧ z ∈ u) ∨ [y, z].Sublist u := by
        simpa [List.cons_eq_append_iff, or_and_right, exists_or, and_assoc,
          or_comm, or_left_comm] using List.sublist_append_iff.mp hpair
      rcases ht' with ht | ⟨hy, hz⟩ | ht
      · have hy' := hv y (ht.subset (by simp))
        have hz' := hv z (ht.subset (by simp))
        have hyz' : y > z := by simpa using hs.sublist ht
        omega
      · have hy' := hv y hy
        have hz' := hu z hz
        omega
      · have hy' := hu y (ht.subset (by simp))
        have hz' := hu z (ht.subset (by simp))
        omega

private theorem order_of_shape {side : Bool} {b : ℕ} {w : List ℕ}
    (h : Shape side b w) : OrderAvoid side w := by
  induction h with
  | nil => intro a b c ht; simp at ht
  | cons ha hu hv hs h ih => exact order_block side _ _ _ hu hv hs ih

private theorem bound_of_shape {side : Bool} {b : ℕ} {w : List ℕ}
    (h : Shape side b w) : StepBound b 0 w := by
  induction h with
  | nil => trivial
  | cons ha hu hv hs h ih => exact (stepBound_block side _ _ _ _ hu hv hs).mpr ⟨ha, ih⟩

private theorem tail_avoid {side : Bool} {w : List ℕ} (hn : w.Nodup)
    (h : OrderAvoid side w) :
    ∀ p ∈ patterns side, ¬ ContainsPattern (0 :: w) p := by
  intro p hp ⟨s, hs, hl, ho⟩
  cases side <;> simp only [patterns, Bool.false_eq_true, ↓reduceIte,
    Finset.mem_insert, Finset.mem_singleton] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl
  all_goals obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hl
  all_goals
    simp only [List.length_cons, List.length_nil, Nat.forall_lt_succ_left] at ho
    simp [List.getD] at ho
    rcases List.cons_sublist_cons'.mp hs with htriple | ⟨hx, hpair⟩
    · have hn' := hn.sublist htriple
      have hne : y ≠ z := by simpa using (List.nodup_cons.mp hn').2
      have hh := h x y z htriple
      simp only [Bool.false_eq_true, ↓reduceIte] at hh
      omega
    · have hne : y ≠ z := by simpa using hn.sublist hpair
      omega

private theorem zero_duplicate (side : Bool) (w : List ℕ) :
    (∀ p ∈ patterns side, ¬ ContainsPattern (0 :: 0 :: w) p) ↔
      ∀ p ∈ patterns side, ¬ ContainsPattern (0 :: w) p := by
  constructor
  · intro h p hp ⟨s, hs, hl, ho⟩
    exact h p hp ⟨s, hs.cons 0, hl, ho⟩
  · intro h p hp ⟨s, hs, hl, ho⟩
    have hnot := h p hp
    cases side <;> simp only [patterns, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton] at hp <;>
      rcases hp with rfl | rfl | rfl | rfl
    all_goals obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hl
    all_goals
      rcases List.cons_sublist_cons'.mp hs with htriple | ⟨hx, hpair⟩
      · exact hnot ⟨[x, y, z], htriple, rfl, ho⟩
      · rcases List.cons_sublist_cons'.mp hpair with hpair' | ⟨hy, hlast⟩
        · subst x
          exact hnot ⟨[0, y, z], hpair'.cons_cons 0, rfl, ho⟩
        · simp only [List.length_cons, List.length_nil, Nat.forall_lt_succ_left] at ho
          simp [List.getD, hx, hy] at ho

private def turn (side : Bool) : List ℕ → List ℕ
  | [] => []
  | 0 :: t => 0 :: turn side t
  | (a + 1) :: t => arrange side ((a + 1) :: t)

private theorem turn_spec (side : Bool) (b : ℕ) (w : List ℕ)
    (h : ∀ p ∈ patterns (!side), ¬ ContainsPattern (0 :: w) p)
    (hb : StepBound b 0 w) :
    (turn side w).length = w.length ∧ StepBound b 0 (turn side w) ∧
      (∀ p ∈ patterns side, ¬ ContainsPattern (0 :: turn side w) p) ∧
      turn (!side) (turn side w) = w := by
  induction w generalizing b with
  | nil =>
    refine ⟨rfl, trivial,
      tail_avoid (side := side) (w := []) (by simp) (by intro a b c ht; simp at ht), rfl⟩
  | cons a t ih =>
    cases a with
    | zero =>
      have ht := (zero_duplicate (!side) t).mp h
      have hb' : StepBound (b + 1) 0 t := by simpa [StepBound] using hb
      obtain ⟨hl, hb'', hav, hinv⟩ := ih (b + 1) ht hb'
      refine ⟨by simpa [turn] using hl, by simpa [turn, StepBound] using hb'', ?_, ?_⟩
      · exact (zero_duplicate side (turn side t)).mpr hav
      · simpa [turn] using congrArg (List.cons 0) hinv
    | succ a =>
      have hn := tail_distinct (by omega : 0 < a + 1) h
      have ho := tail_order h
      have hs := shape_of_order hn ho hb
      have hs' := arrange_shape (side := side) hs
      refine ⟨arrange_length hs, bound_of_shape hs',
        tail_avoid (shape_nodup hs') (order_of_shape hs'), ?_⟩
      have hi := arrange_inverse hs
      simpa only [turn, arrange] using hi

private theorem turn_mem (side : Bool) (n : ℕ) (w : List ℕ)
    (hw : w ∈ weakAscentAvoiders (patterns (!side)) n) :
    turn side w ∈ weakAscentAvoiders (patterns side) n ∧
      turn (!side) (turn side w) = w := by
  cases w with
  | nil =>
    refine ⟨⟨hw.1, hw.2.1, ?_⟩, rfl⟩
    intro p hp
    cases side <;> simp only [patterns, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton] at hp <;>
      rcases hp with rfl | rfl | rfl | rfl <;>
      simp [turn, ContainsPattern]
  | cons a t =>
    have ha : a = 0 := hw.2.1.1 (by simp)
    subst a
    obtain ⟨hl, hb, hav, hi⟩ := turn_spec side 1 t hw.2.2 ((weak_zero_iff t).mp hw.2.1)
    refine ⟨⟨?_, (weak_zero_iff (turn side t)).mpr hb, hav⟩, ?_⟩
    · simpa only [turn, List.length_cons, hl] using hw.1
    · simpa only [turn] using congrArg (List.cons 0) hi

private def avoiderEquiv (n : ℕ) :
    weakAscentAvoiders (patterns false) n ≃
      weakAscentAvoiders (patterns true) n where
  toFun w := ⟨turn true w, (turn_mem true n w w.property).1⟩
  invFun w := ⟨turn false w, (turn_mem false n w w.property).1⟩
  left_inv w := Subtype.ext (turn_mem true n w w.property).2
  right_inv w := Subtype.ext (turn_mem false n w w.property).2

end weakAscent_wilf_class99

/-- **Weak ascent Wilf equivalence, class 99.** Write $\mathrm{WA}_n(P)$ for the set of weak
ascent sequences of length $n$ avoiding every pattern in $P$, with patterns written as words (for
example $011$). The pattern sets $\{011, 100, 102, 201\}$ and $\{011, 100, 120, 201\}$ are WA-Wilf
equivalent: for every $n \ge 0$,
$|\mathrm{WA}_n(\{011, 100, 102, 201\})| = |\mathrm{WA}_n(\{011, 100, 120, 201\})|$.

Source: the extracted record drops the `w` marker on `∼`; the weak-ascent reading follows from the
class number (the paper has 74 A-classes, and its class table numbered past 74 is the WA table).

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 5 (`integers-2025-A80-thm-5`). -/
public theorem weakAscent_wilf_class99 (n : ℕ) :
    (weakAscentAvoiders {[0, 1, 1], [1, 0, 0], [1, 0, 2], [2, 0, 1]} n).ncard =
      (weakAscentAvoiders {[0, 1, 1], [1, 0, 0], [1, 2, 0], [2, 0, 1]} n).ncard
    := by
  exact Set.ncard_congr' (weakAscent_wilf_class99.avoiderEquiv n)


end MetaMathlibExt
