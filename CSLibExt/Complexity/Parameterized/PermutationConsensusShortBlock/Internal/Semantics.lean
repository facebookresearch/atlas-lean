/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus
public import CSLibExt.Complexity.NPComplete.ClosestString.Basic
public import CSLibExt.Complexity.NPComplete.ClosestStringDefs
import Mathlib.Tactic.Ring

/-!
# The short-block-move distance of the rows of a closest-string instance

A bit string `s` of length `n` is sent to a permutation `lamFrom 0 s` of `1, …, 2n`: the pair of
letters `2i+1, 2i+2` of position `i` appears in order for a zero bit and swapped for a one bit.

The pair `i` of a list is inverted when `2i+2` comes before `2i+1`. A short block move, an
exchange of two adjacent blocks of total length at most three, changes the status of at most one
pair (`sd_neighbors_le`): two changed pairs would put two letters in each of the two blocks. Hence
a permutation within `t` short block moves of `lamFrom 0 s` differs from it in the status of at
most `t` pairs, and a permutation `c` is within `hd c s` moves of `lamFrom 0 s`, by swapping the
pairs one at a time. This gives `accepts_lam`: the closest-string instance `(S, D)` is feasible
exactly when the rows `lamFrom 0 s` of `s ∈ S` have a center within `D` short block moves.

## References

* [L. Cunha, I. Sau and U. Souza, *On the complexity of the median and closest permutation
  problems* (§4.2)][cunha2023median]
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ShortBlock

open scoped List
open MetaMathlibExt.Complexity.NPComplete.ClosestString (hd ClosestStringFeasible)

/-- The neighbours of a list under a short block move: the exchange of two adjacent blocks of total
length at most three.

Source: derived here. -/
theorem mem_neighbors_shortBlock (x z : List ℕ) :
    z ∈ neighbors .shortBlock x ↔ ∃ i j l, i < j ∧ j < l ∧ l ≤ x.length ∧ l ≤ i + 3 ∧
      z = x.take i ++ ((x.drop j).take (l - j) ++ ((x.drop i).take (j - i) ++ x.drop l)) := by
  constructor
  · intro h
    simp only [neighbors, tsub_le_iff_right, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.append_assoc, List.pure_def, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range,
      List.mem_range'_1, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false,
      ↓existsAndEq, Std.le_refl, lt_add_iff_pos_right, tsub_pos_iff_lt, true_and, tsub_self,
      List.take_zero, List.nil_append, exists_and_left] at h
    obtain ⟨i, hi, j, ⟨hj1, hj2⟩, hj3, l, ⟨hl1, hl2⟩, hl3, rfl⟩ := h
    exact ⟨i, j, l, by omega, by omega, by omega, by omega, rfl⟩
  · rintro ⟨i, j, l, h1, h2, h3, h4, rfl⟩
    simp only [neighbors, tsub_le_iff_right, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.append_assoc, List.pure_def, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range,
      List.mem_range'_1, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false,
      ↓existsAndEq, Std.le_refl, lt_add_iff_pos_right, tsub_pos_iff_lt, true_and, tsub_self,
      List.take_zero, List.nil_append, exists_and_left]
    exact ⟨i, by omega, j, ⟨by omega, by omega⟩, by omega, l, ⟨by omega, by omega⟩, by omega, rfl⟩

private theorem before_append (a b : ℕ) (L1 L2 : List ℕ) :
    [a, b] <+ L1 ++ L2 ↔ [a, b] <+ L1 ∨ [a, b] <+ L2 ∨ (a ∈ L1 ∧ b ∈ L2) := by
  rw [List.sublist_append_iff]
  constructor
  · rintro ⟨l1, l2, h, h1, h2⟩
    rcases l1 with _ | ⟨x, _ | ⟨y, l1'⟩⟩
    · obtain rfl : l2 = [a, b] := h.symm
      exact Or.inr (Or.inl h2)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj (show a :: [b] = x :: l2 from h)
      exact Or.inr (Or.inr ⟨List.singleton_sublist.mp h1, List.singleton_sublist.mp h2⟩)
    · obtain ⟨rfl, h'⟩ := List.cons.inj (show a :: b :: [] = x :: y :: (l1' ++ l2) from h)
      obtain ⟨rfl, h3⟩ := List.cons.inj h'
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h3.symm
      exact Or.inl h1
  · rintro (h | h | ⟨ha, hb⟩)
    · exact ⟨[a, b], [], rfl, h, List.nil_sublist _⟩
    · exact ⟨[], [a, b], rfl, List.nil_sublist _, h⟩
    · exact ⟨[a], [b], rfl, List.singleton_sublist.mpr ha, List.singleton_sublist.mpr hb⟩

theorem before_swap_iff (a b : ℕ) (P B1 B2 Q : List ℕ)
    (h : ¬((a ∈ B1 ∧ b ∈ B2) ∨ (a ∈ B2 ∧ b ∈ B1))) :
    ([a, b] <+ P ++ B1 ++ B2 ++ Q ↔ [a, b] <+ P ++ B2 ++ B1 ++ Q) := by
  simp only [before_append, List.mem_append]
  tauto

private theorem two_le_length_of_mem {u v : ℕ} {L : List ℕ} (hu : u ∈ L) (hv : v ∈ L)
    (hne : u ≠ v) : 2 ≤ L.length := by
  rcases L with _ | ⟨e, _ | ⟨e', t⟩⟩
  · simp at hu
  · simp at hu hv; omega
  · simp

/-- The pair `i` is inverted: `2i+2` comes before `2i+1`.

Source: derived here. -/
def inv (x : List ℕ) (i : ℕ) : Prop := [2 * i + 2, 2 * i + 1] <+ x

theorem flip_unique (P B1 B2 Q : List ℕ) (hlen : B1.length + B2.length ≤ 3) (i i' : ℕ)
    (hi : ¬(inv (P ++ B1 ++ B2 ++ Q) i ↔ inv (P ++ B2 ++ B1 ++ Q) i))
    (hi' : ¬(inv (P ++ B1 ++ B2 ++ Q) i' ↔ inv (P ++ B2 ++ B1 ++ Q) i')) : i = i' := by
  by_contra hne
  have s1 : (2 * i + 2 ∈ B1 ∧ 2 * i + 1 ∈ B2) ∨ (2 * i + 2 ∈ B2 ∧ 2 * i + 1 ∈ B1) := by
    by_contra hh
    exact hi (before_swap_iff _ _ P B1 B2 Q hh)
  have s2 : (2 * i' + 2 ∈ B1 ∧ 2 * i' + 1 ∈ B2) ∨ (2 * i' + 2 ∈ B2 ∧ 2 * i' + 1 ∈ B1) := by
    by_contra hh
    exact hi' (before_swap_iff _ _ P B1 B2 Q hh)
  rcases s1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases s2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have := two_le_length_of_mem h1 h3 (by omega)
    have := two_le_length_of_mem h2 h4 (by omega)
    omega
  · have := two_le_length_of_mem h1 h4 (by omega)
    have := two_le_length_of_mem h2 h3 (by omega)
    omega
  · have := two_le_length_of_mem h2 h3 (by omega)
    have := two_le_length_of_mem h1 h4 (by omega)
    omega
  · have := two_le_length_of_mem h2 h4 (by omega)
    have := two_le_length_of_mem h1 h3 (by omega)
    omega

open Classical in
/-- The status of pair `i` of a list: whether it is inverted.

Source: derived here. -/
noncomputable def st (x : List ℕ) (i : ℕ) : Bool := decide (inv x i)

/-- The number of pairs, among the first `m`, whose status differs.

Source: derived here. -/
noncomputable def sd (x y : List ℕ) (m : ℕ) : ℕ :=
  ((List.range m).filter (fun i => st x i != st y i)).length

theorem sd_self (x : List ℕ) (m : ℕ) : sd x x m = 0 := by simp [sd]

private theorem countP_le_add {α : Type} (p q r : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = true → q a = true ∨ r a = true) →
      l.countP p ≤ l.countP q + l.countP r := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a (List.mem_cons_self ..)
    simp only [List.countP_cons]
    by_cases hp : p a = true
    · rcases ha hp with hq | hr
      · simp [hp, hq]; omega
      · simp [hp, hr]; omega
    · simp [hp]; omega

theorem sd_triangle (x y z : List ℕ) (m : ℕ) : sd x y m ≤ sd x z m + sd z y m := by
  unfold sd
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
    ← List.countP_eq_length_filter]
  apply countP_le_add
  intro a _ h
  simp only [bne_iff_ne, ne_eq] at h ⊢
  by_cases h1 : st x a = st z a
  · right; rw [← h1]; exact h
  · left; exact h1

theorem slice3 (x : List ℕ) (i j l : ℕ) (hij : i ≤ j) (hjl : j ≤ l) :
    x = x.take i ++ ((x.drop i).take (j - i) ++ ((x.drop j).take (l - j) ++ x.drop l)) := by
  have h1 : (x.drop i).drop (j - i) = x.drop j := by
    rw [List.drop_drop]; congr 1; omega
  have h2 : (x.drop j).drop (l - j) = x.drop l := by
    rw [List.drop_drop]; congr 1; omega
  conv_lhs => rw [← List.take_append_drop i x, ← List.take_append_drop (j - i) (x.drop i), h1,
    ← List.take_append_drop (l - j) (x.drop j), h2]

private theorem length_le_one_of_unique {α : Type} {L : List α} (hnd : L.Nodup)
    (h : ∀ a ∈ L, ∀ b ∈ L, a = b) : L.length ≤ 1 := by
  rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · have := h a (by simp) b (by simp)
    exact absurd (List.mem_cons.mpr (Or.inl this)) (List.nodup_cons.mp hnd).1

/-- A short block move changes the order of at most one pair `2i+2, 2i+1`: two changed pairs would
put two letters in each of the two exchanged blocks, of total length at most three.

Source: derived here. -/
theorem sd_neighbors_le {x z : List ℕ} (hz : z ∈ neighbors .shortBlock x) (m : ℕ) :
    sd x z m ≤ 1 := by
  obtain ⟨i, j, l, h1, h2, h3, h4, rfl⟩ := (mem_neighbors_shortBlock x z).mp hz
  set P := x.take i
  set B1 := (x.drop i).take (j - i)
  set B2 := (x.drop j).take (l - j)
  set Q := x.drop l
  have hx : x = P ++ B1 ++ B2 ++ Q := by
    rw [List.append_assoc, List.append_assoc]
    exact slice3 x i j l (by omega) (by omega)
  have hz' : P ++ (B2 ++ (B1 ++ Q)) = P ++ B2 ++ B1 ++ Q := by simp
  have hlen : B1.length + B2.length ≤ 3 := by
    simp only [B1, B2, List.length_take, List.length_drop]
    omega
  rw [hz']
  unfold sd
  rw [hx]
  refine length_le_one_of_unique (List.nodup_range.filter _) ?_
  intro a ha b hb
  simp only [List.mem_filter, bne_iff_ne, ne_eq, st, decide_eq_decide] at ha hb
  exact flip_unique P B1 B2 Q hlen a b ha.2 hb.2

theorem within_zero (x y : List ℕ) : within (.moves .shortBlock) x y 0 = true ↔ x = y := by
  simp [within]

theorem within_succ (x y : List ℕ) (b : ℕ) :
    within (.moves .shortBlock) x y (b + 1) = true ↔
      x = y ∨ ∃ z ∈ neighbors .shortBlock x, within (.moves .shortBlock) z y b = true := by
  simp [within]

/-- A list within `t` short block moves of `y` differs from `y` in the order of at most `t`
pairs.

Source: derived here. -/
theorem within_sd : ∀ (t : ℕ) (x y : List ℕ) (m : ℕ),
    within (.moves .shortBlock) x y t = true → sd x y m ≤ t := by
  intro t
  induction t with
  | zero =>
    intro x y m h
    rw [within_zero] at h
    subst h
    simp [sd_self]
  | succ b ih =>
    intro x y m h
    rw [within_succ] at h
    rcases h with rfl | ⟨z, hz, hzy⟩
    · simp [sd_self]
    · have h1 := sd_neighbors_le hz m
      have h2 := ih z y m hzy
      have h3 := sd_triangle x y z m
      omega

theorem within_mono_succ : ∀ (b : ℕ) (x y : List ℕ),
    within (.moves .shortBlock) x y b = true → within (.moves .shortBlock) x y (b + 1) = true := by
  intro b
  induction b with
  | zero =>
    intro x y h
    rw [within_zero] at h
    rw [within_succ]
    exact Or.inl h
  | succ b ih =>
    intro x y h
    rw [within_succ] at h ⊢
    rcases h with h | ⟨z, hz, hzy⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, hz, ih z y hzy⟩

theorem within_mono {b b' : ℕ} (h : b ≤ b') {x y : List ℕ}
    (hx : within (.moves .shortBlock) x y b = true) :
    within (.moves .shortBlock) x y b' = true := by
  induction h with
  | refl => exact hx
  | step _ ih => exact within_mono_succ _ _ _ ih

theorem within_trans : ∀ (a : ℕ) (x y z : List ℕ) (b : ℕ),
    within (.moves .shortBlock) x y a = true → within (.moves .shortBlock) y z b = true →
      within (.moves .shortBlock) x z (a + b) = true := by
  intro a
  induction a with
  | zero =>
    intro x y z b h1 h2
    rw [within_zero] at h1
    subst h1
    simpa using h2
  | succ a ih =>
    intro x y z b h1 h2
    rw [within_succ] at h1
    rcases h1 with rfl | ⟨w, hw, hwy⟩
    · exact within_mono (by omega) h2
    · rw [show a + 1 + b = (a + b) + 1 by omega, within_succ]
      exact Or.inr ⟨w, hw, ih w y z b hwy h2⟩

theorem neighbors_prefix (X L z : List ℕ) (hz : z ∈ neighbors .shortBlock L) :
    X ++ z ∈ neighbors .shortBlock (X ++ L) := by
  obtain ⟨i, j, l, h1, h2, h3, h4, rfl⟩ := (mem_neighbors_shortBlock L z).mp hz
  rw [mem_neighbors_shortBlock]
  refine ⟨X.length + i, X.length + j, X.length + l, by omega, by omega, by simp; omega,
    by omega, ?_⟩
  simp only [List.take_length_add_append, List.drop_length_add_append, Nat.add_sub_add_left,
    List.append_assoc]

theorem within_prefix (X : List ℕ) : ∀ (b : ℕ) (L1 L2 : List ℕ),
    within (.moves .shortBlock) L1 L2 b = true →
      within (.moves .shortBlock) (X ++ L1) (X ++ L2) b = true := by
  intro b
  induction b with
  | zero =>
    intro L1 L2 h
    rw [within_zero] at h
    subst h
    simp [within_zero]
  | succ b ih =>
    intro L1 L2 h
    rw [within_succ] at h ⊢
    rcases h with rfl | ⟨z, hz, hzy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨X ++ z, neighbors_prefix X L1 z hz, ih z L2 hzy⟩

theorem within_front_swap (x y : ℕ) (T : List ℕ) :
    within (.moves .shortBlock) ([x, y] ++ T) ([y, x] ++ T) 1 = true := by
  rw [within_succ]
  refine Or.inr ⟨[y, x] ++ T, ?_, (within_zero _ _).mpr rfl⟩
  rw [mem_neighbors_shortBlock]
  exact ⟨0, 1, 2, by omega, by omega, by simp, by omega, by simp⟩

/-- The permutation of a bit string from offset `k`: the pair of letters `k+2i+1, k+2i+2`
appears in order for a zero bit and swapped for a one bit.

Source: [L. Cunha, I. Sau and U. Souza, *On the complexity of the median and closest permutation
problems* (§4.2, Algorithm 1)][cunha2023median]. The offset `k` and the 0-based letters are derived
here. -/
def lamFrom : ℕ → List Bool → List ℕ
  | _, [] => []
  | k, b :: t => (if b then [k + 2, k + 1] else [k + 1, k + 2]) ++ lamFrom (k + 2) t

/-- The permutation of a bit string `s` is a rearrangement of the letters `k+1, …, k+2|s|`.

Source: derived here. -/
theorem lamFrom_perm (s : List Bool) :
    ∀ k, (lamFrom k s).Perm (List.range' (k + 1) (2 * s.length)) := by
  induction s with
  | nil => intro k; simp [lamFrom]
  | cons b t ih =>
    intro k
    rw [show 2 * (b :: t).length = 2 * t.length + 2 by simp; ring, List.range'_succ,
      List.range'_succ]
    have hP : (if b = true then [k + 2, k + 1] else [k + 1, k + 2]).Perm [k + 1, k + 2] := by
      cases b
      · simp
      · simpa using List.Perm.swap (k + 1) (k + 2) []
    have := (hP.append (ih (k + 2)))
    simpa [lamFrom, show k + 1 + 1 = k + 2 by ring, add_assoc] using this

theorem length_lamFrom (k : ℕ) (s : List Bool) : (lamFrom k s).length = 2 * s.length := by
  simpa using (lamFrom_perm s k).length_eq

theorem mem_lamFrom {k : ℕ} {s : List Bool} {e : ℕ} :
    e ∈ lamFrom k s ↔ k + 1 ≤ e ∧ e < k + 1 + 2 * s.length := by
  rw [(lamFrom_perm s k).mem_iff, List.mem_range'_1]

theorem inv_lamFrom (s : List Bool) : ∀ (k i : ℕ),
    [k + 2 * i + 2, k + 2 * i + 1] <+ lamFrom k s ↔ s[i]? = some true := by
  induction s with
  | nil => intro k i; simp [lamFrom]
  | cons b t ih =>
    intro k i
    have hT : ∀ e, e ∈ lamFrom (k + 2) t → k + 3 ≤ e := fun e he => by
      have := mem_lamFrom.mp he; omega
    have hSub : ∀ e e' (L : List ℕ), [e, e'] <+ L → e ∈ L ∧ e' ∈ L := fun e e' L h =>
      ⟨h.subset (by simp), h.subset (by simp)⟩
    rw [lamFrom, before_append]
    rcases i with _ | i
    · cases b
      · simp only [Nat.mul_zero, Nat.add_zero]
        constructor
        · rintro (h | h | ⟨h1, h2⟩)
          · exfalso
            revert h
            simp [List.sublist_cons_iff]
          · have := hT _ (hSub _ _ _ h).1; omega
          · have := hT _ h2; omega
        · simp
      · simp only [Nat.mul_zero, Nat.add_zero]
        constructor
        · intro _; simp
        · intro _; exact Or.inl (by simp)
    · rw [show k + 2 * (i + 1) + 2 = k + 2 + 2 * i + 2 by ring,
        show k + 2 * (i + 1) + 1 = k + 2 + 2 * i + 1 by ring]
      have hne : ¬ ([k + 2 + 2 * i + 2, k + 2 + 2 * i + 1] <+
          (if b = true then [k + 2, k + 1] else [k + 1, k + 2])) := by
        intro h
        have := hSub _ _ _ h
        cases b <;> simp at this <;> omega
      have hne2 :
          ¬ (k + 2 + 2 * i + 2 ∈ (if b = true then [k + 2, k + 1] else [k + 1, k + 2])) := by
        cases b <;> simp <;> omega
      have := ih (k + 2) i
      simp only [hne, hne2, false_and, false_or, or_false, List.getElem?_cons_succ]
      exact this

theorem st_lamFrom (s : List Bool) (i : ℕ) : st (lamFrom 0 s) i = decide (s[i]? = some true) := by
  have := inv_lamFrom s 0 i
  simp only [Nat.zero_add] at this
  unfold st inv
  exact decide_eq_decide.mpr this

theorem hd_cons_cons (b b' : Bool) (c s : List Bool) :
    hd (b :: c) (b' :: s) = (if b = b' then 0 else 1) + hd c s := by
  unfold hd
  rw [List.zip_cons_cons, List.filter_cons]
  cases b <;> cases b' <;> simp <;> omega

theorem hd_eq_count : ∀ (c s : List Bool), c.length = s.length →
    hd c s = ((List.range c.length).filter
      (fun i => decide (c[i]? = some true) != decide (s[i]? = some true))).length := by
  intro c
  induction c with
  | nil => intro s h; simp [hd]
  | cons b c ih =>
    intro s h
    rcases s with _ | ⟨b', s⟩
    · simp at h
    · have h' : c.length = s.length := by simpa using h
      rw [hd_cons_cons, ih s h', List.length_cons, List.range_succ_eq_map, List.filter_cons,
        List.filter_map]
      simp only [Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ]
      cases b <;> cases b' <;> simp <;> omega

/-- The number of pairs, among the first `|c|`, that are in different order in the permutations of
two bit strings of the same length is the Hamming distance of the bit strings.

Source: [L. Cunha, I. Sau and U. Souza, *On the complexity of the median and closest permutation
problems* (§4.2, Lemma 11)][cunha2023median]. The statement for two arbitrary bit strings and the
proof are derived here. -/
theorem sd_lam_eq_hd (c s : List Bool) (h : c.length = s.length) :
    sd (lamFrom 0 c) (lamFrom 0 s) c.length = hd c s := by
  rw [hd_eq_count c s h]
  unfold sd
  simp only [st_lamFrom]

/-- The permutation of a bit string `c` is within `hd c s` short block moves of the permutation
of a bit string `s` of the same length: swap the pairs at which they differ, one move each.

Source: [L. Cunha, I. Sau and U. Souza, *On the complexity of the median and closest permutation
problems* (§4.2, Lemma 11)][cunha2023median]. The source gives the case of the identity permutation;
the proof is derived here. -/
theorem within_lamFrom : ∀ (c s : List Bool) (k : ℕ), c.length = s.length →
    within (.moves .shortBlock) (lamFrom k c) (lamFrom k s) (hd c s) = true := by
  intro c
  induction c with
  | nil =>
    intro s k h
    have : s = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst this
    simp [lamFrom, hd, within_zero]
  | cons b c ih =>
    intro s k h
    rcases s with _ | ⟨b', s⟩
    · simp at h
    · have h' : c.length = s.length := by simpa using h
      have IH := ih s (k + 2) h'
      rw [hd_cons_cons]
      simp only [lamFrom]
      by_cases hb : b = b'
      · subst hb
        simpa using within_prefix _ _ _ _ IH
      · have hswap : within (.moves .shortBlock)
            ((if b = true then [k + 2, k + 1] else [k + 1, k + 2]) ++ lamFrom (k + 2) c)
            ((if b' = true then [k + 2, k + 1] else [k + 1, k + 2]) ++ lamFrom (k + 2) c) 1 =
              true := by
          cases b <;> cases b'
          · exact absurd rfl hb
          · exact within_front_swap (k + 1) (k + 2) _
          · exact within_front_swap (k + 2) (k + 1) _
          · exact absurd rfl hb
        have h2 := within_prefix (if b' = true then [k + 2, k + 1] else [k + 1, k + 2]) _ _ _ IH
        have := within_trans _ _ _ _ _ hswap h2
        simpa [hb, add_comm] using this

/-- The permutations of the strings of a closest-string instance have a center within `D` short
block moves of every row exactly when the instance is feasible.

Source: [L. Cunha, I. Sau and U. Souza, *On the complexity of the median and closest permutation
problems* (§4.2, Lemma 12)][cunha2023median]. The proof, which counts inverted pairs
(`sd_neighbors_le`) instead of sorting components separately (Lemma 10), is derived here. -/
theorem accepts_lam (S : List (List Bool)) (D : ℕ) (hne : S ≠ [])
    (hwf : ∀ s ∈ S, ∀ t ∈ S, s.length = t.length) :
    accepts (.moves .shortBlock) .closest none (S.map (lamFrom 0), D) = true ↔
      ClosestStringFeasible (S, D) := by
  obtain ⟨s₁, S', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hlen : ∀ s ∈ s₁ :: S', s.length = s₁.length := fun s hs => hwf s hs s₁ (by simp)
  have hwfm : wellFormed ((s₁ :: S').map (lamFrom 0)) = true := by
    simp only [List.map_cons, wellFormed, List.all_eq_true, List.mem_cons, List.mem_map,
      decide_eq_true_eq]
    rintro _ (rfl | ⟨s, hs, rfl⟩)
    · rw [length_lamFrom]; simpa using lamFrom_perm s₁ 0
    · rw [length_lamFrom, ← hlen s (List.mem_cons_of_mem _ hs)]
      simpa using lamFrom_perm s 0
  have hhead : (((s₁ :: S').map (lamFrom 0)).headD []).length = 2 * s₁.length := by
    simp [length_lamFrom]
  unfold accepts
  simp only [hwfm, Bool.true_and, hhead, List.any_eq_true, List.mem_permutations]
  simp only [fits, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨x, hx, hfit⟩
    refine ⟨(List.range s₁.length).map (fun i => st x i), by simp, ?_⟩
    intro s hs
    have hfs := within_sd D x (lamFrom 0 s) s₁.length (by simpa using hfit s hs)
    have hl : ((List.range s₁.length).map (fun i => st x i)).length = s.length := by
      simp [hlen s hs]
    have hcnt : hd ((List.range s₁.length).map (fun i => st x i)) s =
        sd x (lamFrom 0 s) s₁.length := by
      rw [hd_eq_count _ s hl]
      unfold sd
      have hcl : ((List.range s₁.length).map (fun i => st x i)).length = s₁.length := by simp
      rw [hcl]
      congr 1
      apply List.filter_congr
      intro i hi
      have hi' := List.mem_range.mp hi
      simp [st_lamFrom, hi']
    change hd ((List.range s₁.length).map (fun i => st x i)) s ≤ D
    rw [hcnt]
    exact hfs
  · rintro ⟨c, hc, hdist⟩
    refine ⟨lamFrom 0 c, ?_, ?_⟩
    · have := lamFrom_perm c 0
      simpa [hc] using this
    · intro s hs
      have hl : c.length = s.length := hc.trans (hlen s hs).symm
      exact within_mono (hdist s hs) (within_lamFrom c s 0 hl)

end Cslib.Complexity.PermutationConsensus.ShortBlock
