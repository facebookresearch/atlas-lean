/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Perm.Cycle.Transposition
import Mathlib.Tactic.Tauto

/-!
# Block exchanges in a cyclic word

The cut indices are positions of outgoing edges in the word. Equal middle indices
are allowed: exchanging adjacent blocks reconnects three edges rather than four.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Equiv.Perm

namespace Equiv.Perm.CycleSplice

variable {α : Type*}

variable [DecidableEq α]

private lemma formPerm_rotate_append (l r : List α) (hn : (l ++ r).Nodup) :
    (l ++ r).formPerm = (r ++ l).formPerm :=
  List.formPerm_eq_of_isRotated hn List.isRotated_append

private lemma formPerm_append_last (l r : List α) (hl : l ≠ []) (hr : r ≠ [])
    (hn : (l ++ r).Nodup) :
    (l ++ r).formPerm = l.formPerm * r.formPerm * swap (l.getLast hl) (r.getLast hr) := by
  have h := formPerm_append_tails (l.getLast hl) (r.getLast hr) l.dropLast r.dropLast
  simpa only [List.dropLast_append_getLast hl, List.dropLast_append_getLast hr] using h (by
    simpa only [List.dropLast_append_getLast hl, List.dropLast_append_getLast hr] using hn)

private lemma two_segments_after_tail_swap {l r : List α} (hl : l ≠ []) (hr : r ≠ [])
    (hn : (l ++ r).Nodup) :
    (l ++ r).formPerm * swap (l.getLast hl) (r.getLast hr) = l.formPerm * r.formPerm := by
  rw [formPerm_append_last l r hl hr hn, mul_assoc, swap_mul_self, mul_one]

omit [DecidableEq α] in
private lemma getLast_append_right' (p q : List α) (hq : q ≠ []) (hpq : p ++ q ≠ []) :
    (p ++ q).getLast hpq = q.getLast hq :=
  List.getLast_append_of_right_ne_nil p q hq

private lemma formPerm_exchange_pieces (P X M Y T : List α)
    (hp : P ≠ []) (hx : X ≠ []) (hy : Y ≠ []) (hn : (P ++ X ++ M ++ Y ++ T).Nodup) :
    (P ++ X ++ M ++ Y ++ T).formPerm *
      swap (P.getLast hp) ((X ++ M).getLast (by simp [hx])) *
      swap (X.getLast hx) (Y.getLast hy) = (P ++ Y ++ M ++ X ++ T).formPerm := by
  have hn1 : ((Y ++ T ++ P) ++ (X ++ M)).Nodup := by
    have h0 : ((P ++ (X ++ M)) ++ (Y ++ T)).Nodup := by simpa [List.append_assoc] using hn
    have h1 := List.nodup_append_comm.mp h0
    simpa [List.append_assoc] using h1
  have h0 : (P ++ X ++ M ++ Y ++ T).formPerm = ((Y ++ T ++ P) ++ (X ++ M)).formPerm := by
    have h1 : (P ++ X ++ M ++ Y ++ T).formPerm = ((P ++ (X ++ M)) ++ (Y ++ T)).formPerm := by
      simp [List.append_assoc]
    rw [h1, formPerm_rotate_append (P ++ (X ++ M)) (Y ++ T) (by
      simpa [List.append_assoc] using hn)]
    simp [List.append_assoc]
  have hA : (Y ++ T ++ P) ≠ [] := by simp [hp]
  have hB : (X ++ M) ≠ [] := by simp [hx]
  have hs := two_segments_after_tail_swap hA hB hn1
  rw [getLast_append_right' (Y ++ T) P hp hA] at hs
  rw [h0, hs]
  have hq : ((T ++ P ++ Y) ++ (M ++ X)).Nodup := by
    have h1 : ((Y ++ (T ++ P)) ++ (X ++ M)).Nodup := by
      simpa [List.append_assoc] using hn1
    exact ((List.nodup_append'.1 h1).1 |> fun u => List.nodup_append_comm.mp u).append
      (List.nodup_append_comm.mp (List.nodup_append'.1 h1).2.1) (by
        intro a ha hb
        apply h1.disjoint (a := a)
        · simp only [List.mem_append] at ha ⊢
          tauto
        · simpa only [List.mem_append, or_comm] using hb)
  have hC : (T ++ P ++ Y) ≠ [] := by simp [hy]
  have hD : (M ++ X) ≠ [] := by simp [hx]
  have hAeq : (Y ++ T ++ P).formPerm = (T ++ P ++ Y).formPerm := by
    simpa [List.append_assoc] using formPerm_rotate_append Y (T ++ P) (by
      simpa [List.append_assoc] using hn1.of_append_left)
  have hBeq := formPerm_rotate_append X M hn1.of_append_right
  rw [hAeq, hBeq]
  have hJ := formPerm_append_last _ _ hC hD hq
  rw [getLast_append_right' (T ++ P) Y hy hC, getLast_append_right' M X hx hD,
    swap_comm (Y.getLast hy) (X.getLast hx)] at hJ
  rw [← hJ]
  simpa [List.append_assoc] using formPerm_rotate_append T (P ++ Y ++ M ++ X) (by
    simpa [List.append_assoc] using hq)

-- Sorted outgoing cut indices. Repeated middle indices describe adjacent blocks.
private lemma classify_crossing_cuts {n : ℕ} (f : Fin n → α) (hf : Function.Injective f)
    {i j k l : Fin n} (hij : i < j) (hkl : k < l)
    (cross : ((i < k ∧ k ≤ j) ∧ ¬(i < l ∧ l ≤ j)) ∨
      ((i < l ∧ l ≤ j) ∧ ¬(i < k ∧ k ≤ j)))
    (hdiff : swap (f i) (f j) ≠ swap (f k) (f l)) :
    ∃ a b c d : Fin n, a < b ∧ b ≤ c ∧ c < d ∧
      swap (f i) (f j) * swap (f k) (f l) = swap (f a) (f c) * swap (f b) (f d) := by
  rcases cross with ⟨⟨hik, hkj⟩, hl⟩ | ⟨⟨hil, hlj⟩, hk⟩
  · have hjl : j < l := by omega
    exact ⟨i, k, j, l, hik, hkj, hjl, rfl⟩
  · have hki : k ≤ i := by omega
    rcases hki.eq_or_lt with hki | hki
    · subst k
      have hlj' : l < j := lt_of_le_of_ne hlj (fun e => hdiff (by rw [e]))
      refine ⟨i, l, l, j, hil, le_rfl, hlj', ?_⟩
      rw [swap_mul_eq_mul_swap (swap (f i) (f l)), swap_inv,
        swap_apply_left, swap_apply_of_ne_of_ne (fun h => (ne_of_gt hij) (hf h))
          (fun h => hlj'.ne' (hf h))]
    · rcases hlj.eq_or_lt with hlj | hlj
      · subst l
        refine ⟨k, i, i, j, hki, le_rfl, hij, ?_⟩
        rw [mul_swap_eq_swap_mul (swap (f i) (f j)), swap_apply_right,
          swap_apply_of_ne_of_ne (fun h => hki.ne (hf h)) (fun h => hkl.ne (hf h))]
      · refine ⟨k, i, l, j, hki, hil.le, hlj, ?_⟩
        rw [mul_swap_eq_swap_mul (swap (f i) (f j)),
          swap_apply_of_ne_of_ne (fun h => hki.ne (hf h)) (fun h => (hki.trans hij).ne (hf h)),
          swap_apply_of_ne_of_ne (fun h => hil.ne' (hf h)) (fun h => hlj.ne (hf h))]

omit [DecidableEq α] in
private lemma extract_length (w : List α) {a b : ℕ} (hab : a ≤ b) (h : b ≤ w.length) :
    (w.extract a b).length = b - a := by
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

omit [DecidableEq α] in
/- A half-open slice followed by the suffix after it is the
suffix starting at its left endpoint, for ordered endpoints. -/
lemma extract_append_drop (w : List α) {a b : ℕ} (h : a ≤ b) :
    w.extract a b ++ w.drop b = w.drop a := by
  rw [List.extract_eq_take_drop]
  have he : a + (b - a) = b := by omega
  simpa only [he] using List.drop_take_append_drop w a (b - a)

omit [DecidableEq α] in
private lemma extract_last (w : List α) {a b : ℕ} (h : a < b) (hb : b ≤ w.length) :
    (w.extract a b).getLast (by
      intro hnil
      have := extract_length w h.le hb
      rw [hnil, List.length_nil] at this
      omega) = w[b - 1]'(by omega) := by
  simp only [List.getLast_eq_getElem, List.extract_eq_take_drop, List.getElem_take,
    List.getElem_drop]
  have he : a + (((w.drop a).take (b - a)).length - 1) = b - 1 := by
    change a + ((w.extract a b).length - 1) = b - 1
    rw [extract_length w h.le hb]
    omega
  congr

omit [DecidableEq α] in
private lemma extract_nonempty (w : List α) {a b : ℕ} (h : a < b) (hb : b ≤ w.length) :
    w.extract a b ≠ [] := by
  intro hn
  have hh := extract_length w h.le hb
  rw [hn, List.length_nil] at hh
  omega

-- The linear order retains the prefix through cut a and the suffix after cut d.
omit [DecidableEq α] in
/- Exchange two blocks in a cyclic word given their outgoing cut indices
`a,b,c,d`, keeping the initial prefix through `a` and leaving the last suffix in place. -/
def exchangedWord (w : List α) (a b c d : ℕ) : List α :=
  w.extract 0 (a + 1) ++ w.extract (c + 1) (d + 1) ++
    w.extract (b + 1) (c + 1) ++ w.extract (a + 1) (b + 1) ++ w.drop (d + 1)

omit [DecidableEq α] in
private lemma lengthwise_pieces (w : List α) {a b c d : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) :
    w.extract 0 (a + 1) ++ w.extract (a + 1) (b + 1) ++
      w.extract (b + 1) (c + 1) ++ w.extract (c + 1) (d + 1) ++
      w.drop (d + 1) = w := by
  simp only [List.append_assoc, extract_append_drop w (Nat.succ_le_succ h₃),
    extract_append_drop w (Nat.succ_le_succ h₂),
    extract_append_drop w (Nat.succ_le_succ h₁), extract_append_drop w (Nat.zero_le _),
    List.drop_zero]

omit [DecidableEq α] in
/- Exchanging two list pieces without reversing either preserves the
multiset of letters. -/
lemma exchange_pieces_perm (P X M Y T : List α) :
    (P ++ Y ++ M ++ X ++ T).Perm (P ++ X ++ M ++ Y ++ T) := by
  apply List.Perm.append_right
  simp only [List.append_assoc]
  apply List.Perm.append_left
  calc
    (Y ++ (M ++ X)).Perm ((M ++ X) ++ Y) := List.perm_append_comm
    ((M ++ X) ++ Y).Perm (M ++ (Y ++ X)) := by
      rw [List.append_assoc]
      exact List.Perm.append_left M List.perm_append_comm
    (M ++ (Y ++ X)).Perm ((M ++ Y) ++ X) := by rw [List.append_assoc]
    ((M ++ Y) ++ X).Perm (X ++ (M ++ Y)) := List.perm_append_comm

section Permutations

/- The exact cyclic successor update for one block exchange on a
word without duplicates; `b = c` gives adjacent blocks. -/
lemma indexedExchange_formPerm (w : List α) (hn : w.Nodup) {a b c d : Fin w.length}
    (h₁ : a < b) (h₂ : b ≤ c) (h₃ : c < d) :
    (exchangedWord w a b c d).formPerm =
      w.formPerm * swap w[a.val] w[c.val] * swap w[b.val] w[d.val] := by
  let P := w.extract 0 (a.val + 1)
  let X := w.extract (a.val + 1) (b.val + 1)
  let M := w.extract (b.val + 1) (c.val + 1)
  let Y := w.extract (c.val + 1) (d.val + 1)
  let T := w.drop (d.val + 1)
  have hk : P ++ X ++ M ++ Y ++ T = w := lengthwise_pieces w (by omega) (by omega) (by omega)
  have hp : P ≠ [] := extract_nonempty w (by omega) (by omega)
  have hx : X ≠ [] := extract_nonempty w (by omega) (by omega)
  have hy : Y ≠ [] := extract_nonempty w (by omega) (by omega)
  have hpx : P.getLast hp = w[a.val] := by
    simpa only [P, Nat.add_sub_cancel] using extract_last w (a := 0) (b := a.val + 1)
      (by omega) (by omega)
  have hxx : X.getLast hx = w[b.val] := by
    simpa only [X, Nat.add_sub_cancel] using extract_last w (a := a.val + 1) (b := b.val + 1)
      (by omega) (by omega)
  have hyy : Y.getLast hy = w[d.val] := by
    simpa only [Y, Nat.add_sub_cancel] using extract_last w (a := c.val + 1) (b := d.val + 1)
      (by omega) (by omega)
  have hxm : (X ++ M).getLast (by simp [hx]) = w[c.val] := by
    by_cases heq : b = c
    · subst c
      simpa [M, List.extract_eq_take_drop] using hxx
    · have hm : M ≠ [] := extract_nonempty w (by omega) (by omega)
      rw [getLast_append_right' X M hm]
      simpa only [M, Nat.add_sub_cancel] using
        extract_last w (a := b.val + 1) (b := c.val + 1) (by omega) (by omega)
  have h := formPerm_exchange_pieces P X M Y T hp hx hy (hk ▸ hn)
  rw [hk, hpx, hxm, hxx, hyy] at h
  exact h.symm

omit [DecidableEq α] in
private lemma index_mem_slice_iff {w : List α} (hn : w.Nodup) (k : Fin w.length)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    w[k.val] ∈ w.extract a b ↔ a ≤ k.val ∧ k.val < b := by
  have hl := extract_length w hab hb
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
    have ht : a + i < w.length := by omega
    have he' : w[a + i]'ht = w[k.val] := by
      simpa only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop] using he
    have eq := (List.nodup_iff_injective_getElem.mp hn) (a₁ := ⟨a + i, ht⟩) (a₂ := k) he'
    have ee : a + i = k.val := Fin.mk.inj eq
    omega
  · rintro ⟨ha, hk⟩
    refine List.mem_iff_getElem.mpr ⟨k.val - a, by omega, ?_⟩
    simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
    congr
    omega

private lemma formPerm_split_indexed (w : List α) (hn : w.Nodup)
    {i j : Fin w.length} (hij : i < j) :
    w.formPerm * swap w[i.val] w[j.val] =
      (w.drop (j.val + 1) ++ w.take (i.val + 1)).formPerm *
        (w.extract (i.val + 1) (j.val + 1)).formPerm := by
  let P := w.take (i.val + 1)
  let X := w.extract (i.val + 1) (j.val + 1)
  let T := w.drop (j.val + 1)
  have hW : P ++ (X ++ T) = w := by
    simp only [P, X, T, extract_append_drop w (by omega : i.val + 1 ≤ j.val + 1),
      List.take_append_drop]
  have hn'' : (P ++ (X ++ T)).Nodup := hW ▸ hn
  have hn' : ((T ++ P) ++ X).Nodup := by
    have h0 : ((X ++ T) ++ P).Nodup := List.nodup_append_comm.mp hn''
    have h1 : (X ++ (T ++ P)).Nodup := by simpa only [List.append_assoc] using h0
    exact List.nodup_append_comm.mp h1
  have rot : w.formPerm = ((T ++ P) ++ X).formPerm := by
    calc
      w.formPerm = (P ++ (X ++ T)).formPerm := congrArg List.formPerm hW.symm
      _ = ((X ++ T) ++ P).formPerm := formPerm_rotate_append _ _ hn''
      _ = (X ++ (T ++ P)).formPerm := by rw [List.append_assoc]
      _ = _ := formPerm_rotate_append _ _ (List.nodup_append_comm.mp hn')
  have hp : P ≠ [] := by
    change w.extract 0 (i.val + 1) ≠ []
    exact extract_nonempty w (by omega) (by omega)
  have ha : T ++ P ≠ [] := by simp [hp]
  have hb : X ≠ [] := extract_nonempty w (by omega) (by omega)
  have hpa : (T ++ P).getLast ha = w[i.val] := by
    rw [getLast_append_right' T P hp]
    change (w.extract 0 (i.val + 1)).getLast _ = _
    simpa only [Nat.add_sub_cancel] using
      extract_last w (a := 0) (b := i.val + 1) (by omega) (by omega)
  have hxb : X.getLast hb = w[j.val] := by
    simpa only [X, Nat.add_sub_cancel] using extract_last w
      (a := i.val + 1) (b := j.val + 1) (by omega) (by omega)
  rw [rot, ← hpa, ← hxb]
  exact two_segments_after_tail_swap ha hb hn'

end Permutations

variable [Finite α]

private lemma cut_crosses_arcs {w : List α} (hn : w.Nodup) {i j k l : Fin w.length}
    (hij : i < j) (hc : ¬(w.formPerm * swap w[i.val] w[j.val]).SameCycle w[k.val] w[l.val]) :
    ((i < k ∧ k ≤ j) ∧ ¬(i < l ∧ l ≤ j)) ∨ ((i < l ∧ l ≤ j) ∧ ¬(i < k ∧ k ≤ j)) := by
  let P := w.take (i.val + 1)
  let X := w.extract (i.val + 1) (j.val + 1)
  let T := w.drop (j.val + 1)
  have hW : P ++ (X ++ T) = w := by
    simp only [P, X, T, extract_append_drop w (by omega : i.val + 1 ≤ j.val + 1),
      List.take_append_drop]
  have hn0 : (P ++ (X ++ T)).Nodup := hW ▸ hn
  have hn1 : ((X ++ T) ++ P).Nodup := List.nodup_append_comm.mp hn0
  have hn2 : (X ++ (T ++ P)).Nodup := by simpa only [List.append_assoc] using hn1
  have hU : ((T ++ P) ++ X).Nodup := List.nodup_append_comm.mp hn2
  have hfull (x : Fin w.length) : w[x.val] ∈ T ++ P ∨ w[x.val] ∈ X := by
    have hp : w[x.val] ∈ P ++ (X ++ T) := by
      rw [hW]
      exact List.getElem_mem x.isLt
    simp only [List.mem_append] at hp ⊢
    tauto
  have hArc (x : Fin w.length) : w[x.val] ∈ X ↔ i < x ∧ x ≤ j := by
    change w[x.val] ∈ w.extract (i.val + 1) (j.val + 1) ↔ _
    rw [index_mem_slice_iff hn _ (by omega) (by omega)]
    constructor <;> intro hh <;> omega
  change ¬(w.formPerm * swap w[i.val] w[j.val]).SameCycle w[k.val] w[l.val] at hc
  rw [formPerm_split_indexed w hn hij] at hc
  change ¬((T ++ P).formPerm * X.formPerm).SameCycle w[k.val] w[l.val] at hc
  have ha (x : α) (_ : x ∈ (T ++ P) ++ X) : (1 : Perm α) x = x := rfl
  by_cases hk : w[k.val] ∈ X <;> by_cases hl : w[l.val] ∈ X
  · exfalso
    apply hc
    have := (formPerm_mul_pair_cycle_right hU ha hk).2 hl
    simpa only [one_mul] using this
  · exact Or.inl ⟨(hArc k).1 hk, fun h => hl ((hArc l).2 h)⟩
  · exact Or.inr ⟨(hArc l).1 hl, fun h => hk ((hArc k).2 h)⟩
  · exfalso
    apply hc
    have := (formPerm_mul_pair_cycle_left hU ha ((hfull k).resolve_right hk)).2
      ((hfull l).resolve_right hl)
    simpa only [one_mul] using this

/- If the second cut joins opposite arcs of the first cut, the product
of the two swaps is a block exchange, provided the swaps are nontrivial and distinct. -/
lemma realize_pair_of_cuts {w : List α} (hn : w.Nodup) {i j k l : Fin w.length}
    (hij : i ≠ j) (hkl : k ≠ l)
    (hcross : ¬(w.formPerm * swap w[i.val] w[j.val]).SameCycle w[k.val] w[l.val])
    (hdiff : swap w[i.val] w[j.val] ≠ swap w[k.val] w[l.val]) :
    ∃ a b c d : Fin w.length, a < b ∧ b ≤ c ∧ c < d ∧
      (exchangedWord w a b c d).formPerm =
        w.formPerm * swap w[i.val] w[j.val] * swap w[k.val] w[l.val] := by
  have forward {i j k l : Fin w.length} (hi : i < j) (hk : k < l)
      (hx : ¬(w.formPerm * swap w[i.val] w[j.val]).SameCycle w[k.val] w[l.val])
      (hd : swap w[i.val] w[j.val] ≠ swap w[k.val] w[l.val]) :
      ∃ a b c d : Fin w.length, a < b ∧ b ≤ c ∧ c < d ∧
        (exchangedWord w a b c d).formPerm =
          w.formPerm * swap w[i.val] w[j.val] * swap w[k.val] w[l.val] := by
    obtain ⟨a, b, c, d, hab, hbc, hcd, h⟩ :=
      classify_crossing_cuts (fun k : Fin w.length => w[k.val])
        (List.nodup_iff_injective_getElem.mp hn) hi hk (cut_crosses_arcs hn hi hx) hd
    refine ⟨a, b, c, d, hab, hbc, hcd, ?_⟩
    rw [indexedExchange_formPerm w hn hab hbc hcd, mul_assoc, mul_assoc, ← h]
  rcases lt_or_gt_of_ne hij with hi | hi <;> rcases lt_or_gt_of_ne hkl with hk | hk
  · exact forward hi hk hcross hdiff
  · rw [swap_comm w[k.val] w[l.val]] at hdiff ⊢
    exact forward hi hk (fun h => hcross h.symm) hdiff
  · rw [swap_comm w[i.val] w[j.val]] at hcross hdiff ⊢
    exact forward hi hk hcross hdiff
  · rw [swap_comm w[i.val] w[j.val], swap_comm w[k.val] w[l.val]] at hdiff ⊢
    rw [swap_comm w[i.val] w[j.val]] at hcross
    exact forward hi hk (fun h => hcross h.symm) hdiff

end Equiv.Perm.CycleSplice
