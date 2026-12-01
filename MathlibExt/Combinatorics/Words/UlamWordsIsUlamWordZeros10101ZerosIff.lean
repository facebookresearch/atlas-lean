/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.UlamWords

/-!
# Padding the word 10101 with zeros

This module characterizes the Ulam words obtained by padding `10101` with zeros.

Paul Adutwum, Hopper Clark, Ro Emerson, Alexandra (Sasha) Sheydvasser,
Arseniy (Senia) Sheydvasser, and Axelle Tougouma, *Distributions of Ulam Words up to Length
30*, INTEGERS 25 (2025), Article A102 (arXiv:2410.01217v2), Theorem 10.
-/

namespace MetaMathlibExt

namespace zeros10101

private abbrev pad (a : ℕ) (middle : List Bool) (b : ℕ) : List Bool :=
  List.replicate a false ++ middle ++ List.replicate b false

private theorem length_eq_one_of_replicate {f n : ℕ} {c : Bool}
    (h : ulamWordAux f (List.replicate n c) = true) : n = 1 := by
  induction f generalizing n with
  | zero => simp [ulamWordAux] at h
  | succ f ih =>
    by_contra hn
    simp only [ulamWordAux, List.length_replicate, ite_eq_right hn, beq_iff_eq] at h
    obtain ⟨k, _, hk⟩ := List.countP_pos_iff.mp (h ▸ Nat.zero_lt_one)
    simp only [List.take_replicate, List.drop_replicate, Bool.and_eq_true, bne_iff_ne] at hk
    obtain ⟨⟨hne, hl⟩, hr⟩ := hk
    exact hne (by rw [ih hl, ih hr])

private theorem aux_eq {w : List Bool} (f g : ℕ) (hf : w.length ≤ f) (hg : w.length ≤ g) :
    ulamWordAux f w = ulamWordAux g w := by
  cases w with
  | nil => cases f <;> cases g <;> rfl
  | cons c w =>
    have hw : 0 < (c :: w).length := Nat.succ_pos _
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
    obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
    rw [ulamWordAux, ulamWordAux]
    split
    · rfl
    · apply congrArg (· == 1)
      apply List.countP_congr
      intro k hk
      have hk' := List.mem_range.mp hk
      have ht := List.length_take (i := k + 1) (l := c :: w)
      have hd := List.length_drop (i := k + 1) (l := c :: w)
      rw [aux_eq (w := (c :: w).take (k + 1)) f g (by omega) (by omega),
        aux_eq (w := (c :: w).drop (k + 1)) f g (by omega) (by omega)]
termination_by f

private def cut (w : List Bool) (k : ℕ) : Bool :=
  decide (w.take (k + 1) ≠ w.drop (k + 1) ∧
    IsUlamWord (w.take (k + 1)) ∧ IsUlamWord (w.drop (k + 1)))

private theorem cut_iff (w : List Bool) (k : ℕ) :
    cut w k ↔ w.take (k + 1) ≠ w.drop (k + 1) ∧
      IsUlamWord (w.take (k + 1)) ∧ IsUlamWord (w.drop (k + 1)) :=
  decide_eq_true_iff

private theorem cut_append {w u v : List Bool} {k : ℕ} (hw : w = u ++ v)
    (hk : k + 1 = u.length) : cut w k ↔ u ≠ v ∧ IsUlamWord u ∧ IsUlamWord v := by
  rw [cut_iff, hw, hk, List.take_append_length, List.drop_append_length]

private theorem count_cuts {w : List Bool} (hw : 2 ≤ w.length) :
    IsUlamWord w ↔ (List.range (w.length - 1)).countP (cut w) = 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w.length ≠ 0)
  rw [IsUlamWord, hn, ulamWordAux, ite_eq_right (by omega), beq_iff_eq, ← hn]
  apply iff_of_eq
  apply congrArg (· = 1)
  apply List.countP_congr
  intro k hk
  have hk' := List.mem_range.mp hk
  have ht := List.length_take (i := k + 1) (l := w)
  have hd := List.length_drop (i := k + 1) (l := w)
  rw [cut_iff]
  simp only [IsUlamWord, Bool.and_eq_true, bne_iff_ne, and_assoc]
  rw [aux_eq (w := w.take (k + 1)) n _ (by omega) (Nat.le_refl _),
    aux_eq (w := w.drop (k + 1)) n _ (by omega) (Nat.le_refl _)]

private theorem eq_padding_of_eq {a b : ℕ} {u v : List Bool}
    (h : List.replicate a false ++ (true :: u) = List.replicate b false ++ (true :: v)) :
    a = b := by
  have less_impossible {i j : ℕ} {x y : List Bool} (hij : i < j)
      (he : List.replicate i false ++ (true :: x) = List.replicate j false ++ (true :: y)) :
      False := by
    have hget := congrArg (fun l : List Bool => l[i]?) he
    rw [List.getElem?_append_right (by simp),
      List.getElem?_append_left (by simpa using hij)] at hget
    simp [hij] at hget
  rcases lt_trichotomy a b with hlt | he | hgt
  · exact (less_impossible hlt h).elim
  · exact he
  · exact (less_impossible hgt h.symm).elim

private theorem ulam_iff_unique_cut {w : List Bool} (hw : 2 ≤ w.length) :
    IsUlamWord w ↔ ∃ k, (k < w.length - 1 ∧ cut w k) ∧
      ∀ j, j < w.length - 1 → cut w j → j = k := by
  rw [count_cuts hw, List.countP_eq_length_filter]
  let ks := (List.range (w.length - 1)).filter (cut w)
  change ks.length = 1 ↔ _
  have hmem (k : ℕ) : k ∈ ks ↔ k < w.length - 1 ∧ cut w k := by simp [ks]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp h
    exact ⟨k, (hmem k).mp (by simp [hk]), fun j hj hc => by
      simpa [hk] using (hmem j).mpr ⟨hj, hc⟩⟩
  · rintro ⟨k, hk, hu⟩
    have hnodup : ks.Nodup := List.nodup_range.filter _
    have hcount := List.count_eq_one_of_mem hnodup ((hmem k).mpr hk)
    rw [List.count_eq_length_filter, List.filter_eq_self.mpr ?_] at hcount
    · exact hcount
    · intro j hj
      obtain ⟨hj, hc⟩ := (hmem j).mp hj
      simp [hu j hj hc]

private abbrev spaced (a b : ℕ) : List Bool := pad a [true, false, true] b

private theorem spaced_left_cut (a b k : ℕ) (hk : k < a) :
    cut (spaced a b) k ↔ k = 0 ∧ IsUlamWord (spaced (a - 1) b) := by
  by_cases hzero : k = 0
  · subst k
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have hw : spaced (a + 1) b = [false] ++ spaced a b := rfl
    have hne : [false] ≠ spaced a b := by
      apply ne_of_apply_ne List.length
      simp [spaced]; omega
    rw [cut_append (k := 0) hw rfl, and_iff_right hne, and_iff_right isUlamWord_small.1]
    simp
  · have ht : (spaced a b).take (k + 1) = List.replicate (k + 1) false := by
      change (List.replicate a false ++ [true, false, true] ++
        List.replicate b false).take (k + 1) = _
      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega)]
      simp [Nat.min_eq_left (by omega : k + 1 ≤ a)]
    simp only [hzero, false_and, iff_false]
    intro h
    have hlen := length_eq_one_of_replicate (ht ▸ ((cut_iff _ _).mp h).2.1)
    omega

private theorem spaced_right_cut (a b k : ℕ) (hk : a + 2 ≤ k) (hk' : k < a + b + 2) :
    cut (spaced a b) k ↔ k = a + b + 1 ∧ IsUlamWord (spaced a (b - 1)) := by
  by_cases hend : k = a + b + 1
  · subst k
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hw : spaced a (b + 1) = spaced a b ++ [false] := by
      simp only [List.replicate_succ', List.append_assoc]
    have hne : spaced a b ≠ [false] := by
      apply ne_of_apply_ne List.length
      simp [spaced]; omega
    rw [cut_append hw (by simp; omega), and_iff_right hne, and_iff_left isUlamWord_small.1]
    simp
  · have hd : (spaced a b).drop (k + 1) = List.replicate (a + b + 2 - k) false := by
      change (List.replicate a false ++ [true, false, true] ++
        List.replicate b false).drop (k + 1) = _
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        List.drop_replicate]
      congr 1
      omega
    simp only [hend, false_and, iff_false]
    intro h
    have hlen := length_eq_one_of_replicate (hd ▸ ((cut_iff _ _).mp h).2.2)
    omega

private theorem spaced_inner_cuts (a b : ℕ) (hab : 2 ≤ a + b) :
    (cut (spaced a b) a ↔ b % 2 = 0) ∧
      (cut (spaced a b) (a + 1) ↔ a % 2 = 0) := by
  constructor
  · let u := List.replicate a false ++ [true]
    let v := false :: true :: List.replicate b false
    have hw : spaced a b = u ++ v := by simp [u, v, List.append_assoc]
    have hne : u ≠ v := by
      intro he
      have ha := eq_padding_of_eq (b := 1) (u := []) (v := List.replicate b false) he
      have hl := congrArg List.length he
      simp [u, v] at hl
      omega
    have hu : IsUlamWord u := by simpa [u] using (isUlamWord_zeros_one_zeros_iff a 0).2 (by simp)
    have hv : IsUlamWord v ↔ b % 2 = 0 := by
      change IsUlamWord (pad 1 [true] b) ↔ _
      rw [isUlamWord_zeros_one_zeros_iff, Nat.choose_one_right, Nat.odd_iff]
      omega
    rw [cut_append hw (by simp [u]), and_iff_right hne, and_iff_right hu, hv]
  · let u := List.replicate a false ++ [true, false]
    let v := true :: List.replicate b false
    have hw : spaced a b = u ++ v := by simp [u, v, List.append_assoc]
    have hne : u ≠ v := by
      intro he
      have ha := eq_padding_of_eq (b := 0) (u := [false]) (v := List.replicate b false) he
      have hl := congrArg List.length he
      simp [u, v] at hl
      omega
    have hv : IsUlamWord v := by
      exact (isUlamWord_zeros_one_zeros_iff 0 b).2 (by simp)
    have hu : IsUlamWord u ↔ a % 2 = 0 := by
      have hchoose : (a + 1).choose a = (a + 1).choose 1 := by
        simpa only [Nat.add_sub_cancel] using Nat.choose_symm (n := a + 1) (k := 1) (by omega)
      rw [show u = pad a [true] 1 by simp [u, List.append_assoc],
        isUlamWord_zeros_one_zeros_iff, hchoose, Nat.choose_one_right, Nat.odd_iff]
      omega
    rw [cut_append (k := a + 1) hw (by simp [u]), and_iff_right hne,
      and_iff_left hv, hu]

private theorem spaced_iff (a b : ℕ) (hab : 2 ≤ a + b) :
    IsUlamWord (spaced a b) ↔ (a + b) % 2 = 1 := by
  by_cases hsmall : a + b = 2
  · rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · have hb : b = 2 := by omega
      subst b
      decide
    · have hb : b = 1 := by omega
      subst b
      decide
    · have hb : b = 0 := by omega
      subst b
      decide
  have hlen : (spaced a b).length - 1 = a + b + 2 := by simp; omega
  rw [ulam_iff_unique_cut (by omega), hlen]
  have hl (ha : 0 < a) : IsUlamWord (spaced (a - 1) b) ↔ (a + b) % 2 = 0 :=
    (spaced_iff (a - 1) b (by omega)).trans (by omega)
  have hr (hb : 0 < b) : IsUlamWord (spaced a (b - 1)) ↔ (a + b) % 2 = 0 :=
    (spaced_iff a (b - 1) (by omega)).trans (by omega)
  have hc := spaced_inner_cuts a b hab
  by_cases hodd : (a + b) % 2 = 1
  · simp only [hodd, iff_true]
    have unique (j : ℕ) (hj : j < a + b + 2) (h : cut (spaced a b) j) :
        (j = a ∧ b % 2 = 0) ∨ (j = a + 1 ∧ a % 2 = 0) := by
      by_cases hleft : j < a
      · have hbad := (hl (by omega)).mp ((spaced_left_cut a b j hleft).mp h).2
        omega
      by_cases hright : a + 2 ≤ j
      · have hbad := (hr (by omega)).mp ((spaced_right_cut a b j hright hj).mp h).2
        omega
      rcases (show j = a ∨ j = a + 1 by omega) with rfl | rfl
      · exact Or.inl ⟨rfl, hc.1.mp h⟩
      · exact Or.inr ⟨rfl, hc.2.mp h⟩
    by_cases hb : b % 2 = 0
    · exact ⟨a, ⟨by omega, hc.1.mpr hb⟩, fun j hj h => by have := unique j hj h; omega⟩
    · exact ⟨a + 1, ⟨by omega, hc.2.mpr (by omega)⟩,
        fun j hj h => by have := unique j hj h; omega⟩
  · simp only [hodd, iff_false]
    rintro ⟨k, -, hu⟩
    by_cases hb : b % 2 = 0
    · have h₁ := hu a (by omega) (hc.1.mpr hb)
      have h₂ := hu (a + 1) (by omega) (hc.2.mpr (by omega))
      omega
    · have h₁ := hu 0 (by omega) ((spaced_left_cut a b 0 (by omega)).mpr
        ⟨rfl, (hl (by omega)).mpr (by omega)⟩)
      have h₂ := hu (a + b + 1) (by omega)
        ((spaced_right_cut a b _ (by omega) (by omega)).mpr
          ⟨rfl, (hr (by omega)).mpr (by omega)⟩)
      omega
termination_by a + b

private theorem spaced_all_iff (a b : ℕ) :
    IsUlamWord (spaced a b) ↔ 2 ≤ a + b ∧ (a + b) % 2 = 1 := by
  by_cases hab : 2 ≤ a + b
  · simpa only [hab, true_and] using spaced_iff a b hab
  · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide
    · have hb : b = 0 := by omega
      subst b
      decide

private theorem single_left (a : ℕ) : IsUlamWord (pad a [true] 0) := by
  exact (isUlamWord_zeros_one_zeros_iff a 0).2 (by simp)

private theorem single_right (b : ℕ) : IsUlamWord (pad 0 [true] b) := by
  exact (isUlamWord_zeros_one_zeros_iff 0 b).2 (by simp)

private theorem single_one_right (a : ℕ) :
    IsUlamWord (pad a [true] 1) ↔ a % 2 = 0 := by
  have hchoose : (a + 1).choose a = (a + 1).choose 1 := by
    simpa only [Nat.add_sub_cancel] using Nat.choose_symm (n := a + 1) (k := 1) (by omega)
  rw [isUlamWord_zeros_one_zeros_iff, hchoose, Nat.choose_one_right, Nat.odd_iff]
  omega

private theorem single_one_left (b : ℕ) :
    IsUlamWord (pad 1 [true] b) ↔ b % 2 = 0 := by
  rw [isUlamWord_zeros_one_zeros_iff, Nat.choose_one_right, Nat.odd_iff]
  omega

private abbrev five (a b : ℕ) : List Bool := pad a [true, false, true, false, true] b

private theorem five_inner_cuts (a b : ℕ) :
    (cut (five a b) a ↔ b % 2 = 0 ∧ b ≠ 0) ∧
    (cut (five a b) (a + 1) ↔ a % 2 = 0 ∧ 3 ≤ b ∧ b % 2 = 1) ∧
    (cut (five a b) (a + 2) ↔ 3 ≤ a ∧ a % 2 = 1 ∧ b % 2 = 0) ∧
    (cut (five a b) (a + 3) ↔ a % 2 = 0 ∧ a ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let u := pad a [true] 0
    let v := spaced 1 b
    have hw : five a b = u ++ v := by simp [u, v, five, pad, List.append_assoc]
    have hne : u ≠ v := by
      apply ne_of_apply_ne (List.count true)
      simp [u, v, List.count_replicate]
    rw [cut_append hw (by simp [u]), and_iff_right hne,
      and_iff_right (single_left a), spaced_all_iff]
    omega
  · let u := pad a [true] 1
    let v := spaced 0 b
    have hw : five a b = u ++ v := by simp [u, v, five, pad, List.append_assoc]
    have hne : u ≠ v := by
      apply ne_of_apply_ne (List.count true)
      simp [u, v, List.count_replicate]
    rw [cut_append hw (by simp [u]), and_iff_right hne,
      single_one_right, spaced_all_iff]
    omega
  · let u := spaced a 0
    let v := pad 1 [true] b
    have hw : five a b = u ++ v := by simp [u, v, five, pad, List.append_assoc]
    have hne : u ≠ v := by
      apply ne_of_apply_ne (List.count true)
      simp [u, v, List.count_replicate]
    rw [cut_append hw (by simp [u]), and_iff_right hne,
      spaced_all_iff, single_one_left]
    omega
  · let u := spaced a 1
    let v := pad 0 [true] b
    have hw : five a b = u ++ v := by simp [u, v, five, pad, List.append_assoc]
    have hne : u ≠ v := by
      apply ne_of_apply_ne (List.count true)
      simp [u, v, List.count_replicate]
    rw [cut_append hw (by simp [u]), and_iff_right hne,
      and_iff_left (single_right b), spaced_all_iff]
    omega

private theorem five_left_cut (a b k : ℕ) (hk : k < a) :
    cut (five a b) k ↔ k = 0 ∧ IsUlamWord (five (a - 1) b) := by
  by_cases hzero : k = 0
  · subst k
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have hw : five (a + 1) b = [false] ++ five a b := rfl
    have hne : [false] ≠ five a b := by
      apply ne_of_apply_ne List.length
      simp [five]; omega
    rw [cut_append (k := 0) hw rfl, and_iff_right hne, and_iff_right isUlamWord_small.1]
    simp
  · have ht : (five a b).take (k + 1) = List.replicate (k + 1) false := by
      change (List.replicate a false ++ [true, false, true, false, true] ++
        List.replicate b false).take (k + 1) = _
      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega)]
      simp [Nat.min_eq_left (by omega : k + 1 ≤ a)]
    simp only [hzero, false_and, iff_false]
    intro h
    have hlen := length_eq_one_of_replicate (ht ▸ ((cut_iff _ _).mp h).2.1)
    omega

private theorem five_right_cut (a b k : ℕ) (hk : a + 4 ≤ k) (hk' : k < a + b + 4) :
    cut (five a b) k ↔ k = a + b + 3 ∧ IsUlamWord (five a (b - 1)) := by
  by_cases hend : k = a + b + 3
  · subst k
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hw : five a (b + 1) = five a b ++ [false] := by
      simp only [List.replicate_succ', List.append_assoc]
    have hne : five a b ≠ [false] := by
      apply ne_of_apply_ne List.length
      simp [five]; omega
    rw [cut_append hw (by simp; omega), and_iff_right hne, and_iff_left isUlamWord_small.1]
    simp
  · have hd : (five a b).drop (k + 1) = List.replicate (a + b + 4 - k) false := by
      change (List.replicate a false ++ [true, false, true, false, true] ++
        List.replicate b false).drop (k + 1) = _
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        List.drop_replicate]
      congr 1
      omega
    simp only [hend, false_and, iff_false]
    intro h
    have hlen := length_eq_one_of_replicate (hd ▸ ((cut_iff _ _).mp h).2.2)
    omega

private theorem five_cut_cases (a b k : ℕ) (hk : k < a + b + 4) (h : cut (five a b) k) :
    (k = 0 ∧ 0 < a ∧ IsUlamWord (five (a - 1) b)) ∨
    (k = a + b + 3 ∧ 0 < b ∧ IsUlamWord (five a (b - 1))) ∨
    (k = a ∧ b % 2 = 0 ∧ b ≠ 0) ∨
    (k = a + 1 ∧ a % 2 = 0 ∧ 3 ≤ b ∧ b % 2 = 1) ∨
    (k = a + 2 ∧ 3 ≤ a ∧ a % 2 = 1 ∧ b % 2 = 0) ∨
    (k = a + 3 ∧ a % 2 = 0 ∧ a ≠ 0) := by
  by_cases hleft : k < a
  · obtain ⟨he, hw⟩ := (five_left_cut a b k hleft).mp h
    exact Or.inl ⟨he, by omega, hw⟩
  by_cases hright : a + 4 ≤ k
  · obtain ⟨he, hw⟩ := (five_right_cut a b k hright hk).mp h
    exact Or.inr (Or.inl ⟨he, by omega, hw⟩)
  have hc := five_inner_cuts a b
  rcases (show k = a ∨ k = a + 1 ∨ k = a + 2 ∨ k = a + 3 by omega) with
    rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hc.1.mp h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hc.2.1.mp h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hc.2.2.1.mp h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hc.2.2.2.mp h⟩))))

private theorem five_iff (a b : ℕ) (hab : 1 ≤ a + b) :
    IsUlamWord (five a b) ↔ a % 2 = 0 ∧ b % 2 = 0 ∧ (a = 0 ∨ b = 0) := by
  by_cases hsmall : a + b = 1
  · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · have hb : b = 1 := by omega
      subst b
      decide
    · have hb : b = 0 := by omega
      subst b
      decide
  have hlen : (five a b).length - 1 = a + b + 4 := by simp; omega
  have hl (ha : 0 < a) : IsUlamWord (five (a - 1) b) ↔
      (a - 1) % 2 = 0 ∧ b % 2 = 0 ∧ (a - 1 = 0 ∨ b = 0) :=
    five_iff (a - 1) b (by omega)
  have hr (hb : 0 < b) : IsUlamWord (five a (b - 1)) ↔
      a % 2 = 0 ∧ (b - 1) % 2 = 0 ∧ (a = 0 ∨ b - 1 = 0) :=
    five_iff a (b - 1) (by omega)
  have hc := five_inner_cuts a b
  rw [ulam_iff_unique_cut (by simp; omega), hlen]
  constructor
  · rintro ⟨k, ⟨hk, hcut⟩, hu⟩
    have h₁ : b % 2 = 0 ∧ b ≠ 0 → a = k := fun h =>
      hu a (by omega) (hc.1.mpr h)
    have h₂ : a % 2 = 0 ∧ 3 ≤ b ∧ b % 2 = 1 → a + 1 = k := fun h =>
      hu (a + 1) (by omega) (hc.2.1.mpr h)
    have h₃ : 3 ≤ a ∧ a % 2 = 1 ∧ b % 2 = 0 → a + 2 = k := fun h =>
      hu (a + 2) (by omega) (hc.2.2.1.mpr h)
    have h₄ : a % 2 = 0 ∧ a ≠ 0 → a + 3 = k := fun h =>
      hu (a + 3) (by omega) (hc.2.2.2.mpr h)
    have hleft : (0 < a ∧ (a - 1) % 2 = 0 ∧ b % 2 = 0 ∧ (a - 1 = 0 ∨ b = 0)) →
        0 = k := by
      rintro ⟨ha, h⟩
      exact hu 0 (by omega) ((five_left_cut a b 0 ha).mpr ⟨rfl, (hl ha).mpr h⟩)
    have hright : (0 < b ∧ a % 2 = 0 ∧ (b - 1) % 2 = 0 ∧ (a = 0 ∨ b - 1 = 0)) →
        a + b + 3 = k := by
      rintro ⟨hb, h⟩
      exact hu (a + b + 3) (by omega)
        ((five_right_cut a b _ (by omega) (by omega)).mpr ⟨rfl, (hr hb).mpr h⟩)
    rcases five_cut_cases a b k hk hcut with h | h | h | h | h | h
    · have hw := (hl h.2.1).mp h.2.2
      clear hc hl hr hcut hu h₂ h₄ hleft hright
      omega
    · have hw := (hr h.2.1).mp h.2.2
      clear hc hl hr hcut hu h₁ h₃ hleft hright
      omega
    · clear hc hl hr hcut hu h₁ h₂ hright
      omega
    · clear hc hl hr hcut hu h₁ h₂ h₃ hleft
      omega
    · clear hc hl hr hcut hu h₂ h₃ h₄ hright
      omega
    · clear hc hl hr hcut hu h₃ h₄ hleft
      omega
  · rintro ⟨ha, hb, hzero⟩
    rcases hzero with hzero | hzero
    · subst a
      refine ⟨0, ⟨by omega, hc.1.mpr ⟨hb, by omega⟩⟩, ?_⟩
      intro j hj hcut
      rcases five_cut_cases 0 b j hj hcut with h | h | h | h | h | h
      · omega
      · have hw := (hr h.2.1).mp h.2.2
        omega
      · exact h.1
      · omega
      · omega
      · omega
    · subst b
      refine ⟨a + 3, ⟨by omega, hc.2.2.2.mpr ⟨ha, by omega⟩⟩, ?_⟩
      intro j hj hcut
      rcases five_cut_cases a 0 j hj hcut with h | h | h | h | h | h
      · have hw := (hl h.2.1).mp h.2.2
        omega
      · omega
      · omega
      · omega
      · omega
      · exact h.1
termination_by a + b
decreasing_by all_goals omega

end zeros10101

open zeros10101 in
/-- **Padding the word 10101 with zeros.** For natural numbers $a$ and $b$ with $a + b \ge 1$, the
word $0^a 10101 0^b$ ($a$ zeros, then $10101$, then $b$ zeros) is an Ulam word if and only if $a$
and $b$ are both even and at least one of $a$ and $b$ is zero.

Source: Adutwum, Clark, Emerson, A. Sheydvasser, A. Sheydvasser, and Tougouma,
*Distributions of Ulam Words up to Length 30*, INTEGERS 25 (2025), Article A102, Theorem 10. -/
public theorem isUlamWord_zeros_10101_zeros_iff (a b : ℕ) (hab : 1 ≤ a + b) :
    IsUlamWord (List.replicate a false ++ [true, false, true, false, true] ++
        List.replicate b false) ↔
      Even a ∧ Even b ∧ (a = 0 ∨ b = 0) := by
  simpa only [Nat.even_iff] using five_iff a b hab

end MetaMathlibExt
