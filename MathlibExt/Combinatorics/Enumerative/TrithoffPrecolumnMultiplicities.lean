/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TrithoffPrecolumns
public import MathlibExt.Combinatorics.Enumerative.TribonacciWordDigits
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
-- Use the increment and ordered enumeration of valid Tribonacci numerals.
import all MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber
-- Use the increment validity, block starts, first-column characterization and rank identity.
import all MathlibExt.Combinatorics.Enumerative.TrithoffColumnGaps
-- Bound the digits of a zero-padded binary list.
import all MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccRecordOfPartialSum

/-!
# The three columns to the left of the Trithoff array

Group the first-column numerals by deleting their low two or three digits. Each group
has a fixed number of rows giving its group index and at most one further row giving
the next index. The allowed low digits decide whether this further row occurs.
See [Chen et al., Theorem 14,
pp. 19–20](https://cs.uwaterloo.ca/journals/JIS/VOL28/Khovanova/khova43.pdf#page=19).
-/

namespace MetaMathlibExt.TrithoffMultiplicities

open InfiniteWord trithoff_row_number_eq

private abbrev W := tribonacciWord
private noncomputable abbrev F := Nat.nth column

-- High zero padding makes the low three digits available even for the first row.
private def repr : ℕ → List ℕ
  | 0 => [0, 0, 0]
  | n + 1 => inc (repr n)

private lemma repr_valid (n : ℕ) : Valid (repr n) := by
  induction n with
  | zero => exact ⟨by simp [repr], by decide⟩
  | succ n ih => exact TrithoffGaps.valid_inc _ ih

private lemma repr_length (n : ℕ) : 3 ≤ (repr n).length := by
  have h (w : List ℕ) : w.length ≤ (inc w).length := by
    induction w with
    | nil => decide
    | cons d w ih => rw [inc]; split <;> simp_all
  induction n with
  | zero => decide
  | succ n ih => exact ih.trans (h _)

private abbrev V (n k : ℕ) := value (repr n) k

private lemma V_zero (n : ℕ) : V n 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (value_inc_zero _ (repr_valid n)).trans (congrArg (· + 1) ih)

private lemma shift_value {u : List ℕ} (hu : Valid u) {n : ℕ} (hv : value u 0 = n) (k : ℕ) :
    value u k = V n k := value_congr (digits_unique n hu (repr_valid n) hv (V_zero n)) k

private lemma class_of_word {u : List ℕ} (hu : Valid u) (n : ℕ) (hv : value u 0 = n) :
    (W n = .a ↔ u.getD 0 0 = 0) ∧ (W n ≠ .c ↔ free u = true) := by
  have e := digits_unique n hu (TrithoffGaps.valid_digits n) hv (TrithoffGaps.val_digits n)
  simpa only [free, e 0, e 1] using TrithoffGaps.classify n

private lemma delta (n k : ℕ) : V (n + 1) k = V n k +
    (if W n = .a then tribonacci (k + 3) else if W n ≠ .c then
      tribonacci (k + 2) + tribonacci (k + 1) else tribonacci (k + 2)) := by
  rw [V, repr, value_inc _ (repr_valid n)]
  simp only [V, gap, (class_of_word (repr_valid n) n (V_zero n)).1,
    (class_of_word (repr_valid n) n (V_zero n)).2]

private lemma incr2 (n : ℕ) : V (n + 1) 2 =
    V n 2 + if W n = .a then 4 else if W n = .b then 3 else 2 := by
  rw [delta]; cases W n <;> rfl
private lemma incr3 (n : ℕ) : V (n + 1) 3 =
    V n 3 + if W n = .a then 7 else if W n = .b then 6 else 4 := by
  rw [delta]; cases W n <;> rfl

private lemma inc2 : StrictMono (fun n => V n 2) := strictMono_nat_of_lt_succ fun n => by
  rw [incr2]; split_ifs <;> omega
private lemma inc3 : StrictMono (fun n => V n 3) := strictMono_nat_of_lt_succ fun n => by
  rw [incr3]; split_ifs <;> omega

private lemma valid10 (u : List ℕ) (hu : Valid u) : Valid (1 :: 0 :: u) := by
  apply (valid_cons ..).mpr
  exact ⟨(valid_cons ..).mpr ⟨hu, by decide, by simp⟩, le_rfl, by simp [free]⟩

private lemma columnInf : (Set.ofPred column).Infinite := by
  apply Set.infinite_of_forall_exists_gt; intro n
  let u := 1 :: 0 :: repr n
  refine ⟨value u 0, (column_iff u (valid10 _ (repr_valid n))).mpr rfl, ?_⟩
  have h : n ≤ V n 2 := inc2.le_apply
  change n < value (1 :: 0 :: repr n) 0
  simp only [value_cons, one_mul, zero_mul, zero_add]; change n < 1 + V n 2; omega

private lemma repr_row (i : ℕ) : ∃ c b u, repr (F i) = 1 :: c :: b :: u := by
  have hc := Nat.nth_mem_of_infinite columnInf i
  have dig := (column_iff _ (repr_valid (F i))).mp
    (show column (V (F i) 0) by rw [V_zero]; exact hc)
  have len := repr_length (F i)
  rcases h : repr (F i) with _ | ⟨d, _ | ⟨c, _ | ⟨b, u⟩⟩⟩ <;> rw [h] at len dig
  all_goals simp only [List.length_nil, List.length_cons, List.getD_cons_zero] at len dig
  all_goals first | omega | exact ⟨_, _, _, by rw [dig]⟩

private abbrev G₂ (R : ℕ → List ℕ) (i : ℕ) : ℤ := tribonacciValue (0 :: R i)
private abbrev G₃ (R : ℕ → List ℕ) (i : ℕ) : ℤ := tribonacciValue (0 :: 0 :: R i)
private noncomputable abbrev wall (R : ℕ → List ℕ) (i : ℕ) : ℤ := G₃ R i - G₂ R i - F i
private noncomputable abbrev seed (R : ℕ → List ℕ) (i : ℕ) := G₂ R i - F i - wall R i
private noncomputable abbrev pre (R : ℕ → List ℕ) (i : ℕ) := (F i : ℤ) - wall R i - seed R i

private lemma coordinates {R : ℕ → List ℕ} (hR : ∀ i, IsTribonacciRepr (R i) (F i))
    (i b c : ℕ) (u : List ℕ) (hw : Valid (1 :: c :: b :: u))
    (hf : value (1 :: c :: b :: u) 0 = F i) : wall R i = value (c :: b :: u) 0 + 1 ∧
      seed R i = value (b :: u) 0 + c ∧ pre R i = value u 0 + b := by
  let v := 1 :: c :: b :: u
  have de := digits_unique (F i) (show Valid (R i) from ⟨(hR i).1, (hR i).2.1⟩) hw (hR i).2.2 hf
  have cmp (k) := value_congr de k
  have e₂ : tribonacciValue (0 :: R i) = tribonacciValue (0 :: v) := by
    change value (0 :: R i) 0 = value (0 :: v) 0
    simp only [value_cons, zero_mul, zero_add]; exact cmp 1
  have e₃ : tribonacciValue (0 :: 0 :: R i) = tribonacciValue (0 :: 0 :: v) := by
    change value (0 :: 0 :: R i) 0 = value (0 :: 0 :: v) 0
    simp only [value_cons, zero_mul, zero_add]; exact cmp 2
  simp only [wall, seed, pre, G₃, G₂, e₃, e₂]
  simpa only [v, value, tribonacciValue, Nat.add_zero] using
    (trithoff_precolumns u b c (F i) ⟨hw.1, hw.2, hf⟩)

private abbrev tag (z : ℕ → ℕ) (m j : ℕ) := z m + 2 * j + 1
private abbrev Adm (a : ℕ) (P : ℕ → Prop) (m j : ℕ) := j < a ∨ j = a ∧ P m
private abbrev score (a m j : ℕ) := m + if j < a then 0 else 1

-- A group indexed by m has a compulsory block of a rows scoring m, followed by
-- one optional row scoring m + 1. Rows from different groups are ordered by m.
private lemma group_counts (g : ℕ → ℤ) (z : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (a : ℕ) (ha : 0 < a) (hz : Monotone z) (hzero : z 0 = 0)
    (gap : ∀ m j, Adm a P m j → z m + 2 * j < z (m + 1))
    (into : ∀ m j, Adm a P m j → ∃ i, F i = tag z m j ∧ g i = (score a m j : ℕ))
    (onto : ∀ i, ∃ m j, Adm a P m j ∧ F i = tag z m j ∧ g i = (score a m j : ℕ)) :
    g 0 = 0 ∧ Monotone g ∧ ∀ m : ℕ, {i | g i = m}.ncard =
      if m ≠ 0 ∧ P (m - 1) then a + 1 else a := by
  classical
  have strict := Nat.nth_strictMono columnInf
  have lt {m l j k : ℕ} (hj : Adm a P m j) (h : m < l) : tag z m j < tag z l k := by
    have H := (gap m j hj).trans_le (hz h); unfold tag; omega
  have uniq {m l j k : ℕ} (hj : Adm a P m j) (hk : Adm a P l k) (eq : tag z m j = tag z l k) :
      m = l ∧ j = k := by
    have H : m = l := by
      rcases lt_trichotomy m l with h | h | h
      · exact ((lt (k := k) hj h).ne eq).elim
      · exact h
      · exact ((lt (k := j) hk h).ne eq.symm).elim
    subst l; exact ⟨rfl, by unfold tag at eq; omega⟩
  let row (m j : ℕ) := Nat.count column (tag z m j)
  have eval {m j : ℕ} (hj : Adm a P m j) : F (row m j) = tag z m j ∧
      g (row m j) = (score a m j : ℕ) := by
    obtain ⟨i, he, hg⟩ := into m j hj
    have hr : row m j = i := by unfold row; rw [← he]; exact Nat.count_nth_of_infinite columnInf i
    rw [hr]; exact ⟨he, hg⟩
  have e₀ := eval (m := 0) (j := 0) (Or.inl ha)
  have row₀ : row 0 0 = 0 := by
    unfold row; simp only [tag, hzero, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.count_one]
    rw [ite_eq_right (fun h : column 0 => Nat.lt_irrefl _ h.1)]
  refine ⟨by simpa [row₀, score, ha] using e₀.2, ?_, ?_⟩
  · intro i k hik
    obtain ⟨m, j, hj, ei, gi⟩ := onto i
    obtain ⟨l, t, ht, ek, gk⟩ := onto k
    have htag : tag z m j ≤ tag z l t := ei ▸ ek ▸ strict.monotone hik
    have hml : m ≤ l := le_of_not_gt fun h => (lt ht h).not_ge htag
    rw [gi, gk]; apply Nat.cast_le.mpr
    rcases hml.lt_or_eq with h | rfl
    · unfold score; split_ifs <;> omega
    · unfold tag at htag; unfold score; split_ifs <;> omega
  · intro m
    let core := (Finset.range a).image (row m)
    have hcore : core.card = a := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro j hj k hk eq
      have ej := (eval (m := m) (j := j) (Or.inl (Finset.mem_range.mp hj))).1
      have ek := (eval (m := m) (j := k) (Or.inl (Finset.mem_range.mp hk))).1
      rw [eq, ek] at ej; unfold tag at ej; omega
    let extra := row (m - 1) a
    have base {i} (hi : i ∈ core) : g i = (m : ℤ) := by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have hja := Finset.mem_range.mp hj
      simpa [score, hja] using (eval (m := m) (j := j) (Or.inl hja)).2
    have cov {i} (hi : g i = (m : ℤ)) : i ∈ core ∨ ((m ≠ 0 ∧ P (m - 1)) ∧ i = extra) := by
      obtain ⟨l, j, hj, ei, gi⟩ := onto i
      have er := eval hj
      have ri : i = row l j := strict.injective (ei.trans er.1.symm)
      have sm : score a l j = m := by exact_mod_cast gi.symm.trans hi
      rcases hj with h | ⟨rfl, hp⟩
      · simp only [score, ite_eq_left h, Nat.add_zero] at sm; subst l
        exact .inl (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr h, ri.symm⟩)
      · simp only [score, lt_self_iff_false, ite_false] at sm; subst m
        exact .inr ⟨⟨Nat.succ_ne_zero _, hp⟩, ri⟩
    by_cases h : m ≠ 0 ∧ P (m - 1)
    · have er := eval (m := m - 1) (j := a) (Or.inr ⟨rfl, h.2⟩)
      have add : g extra = (m : ℤ) := by
        change g (row (m - 1) a) = _; rw [er.2]; apply congrArg (Nat.cast : ℕ → ℤ)
        simp only [score, lt_self_iff_false, ite_false]; omega
      have ne : extra ∉ core := by
        intro he; obtain ⟨j, hj, he⟩ := Finset.mem_image.mp he
        have hja := Finset.mem_range.mp hj
        have eb := (eval (m := m) (j := j) (Or.inl hja)).1
        have fg : tag z m j = tag z (m - 1) a := eb.symm.trans ((congrArg F he).trans er.1)
        have := (uniq (.inl hja) (.inr ⟨rfl, h.2⟩) fg).2; omega
      have seteq : {i | g i = (m : ℤ)} = ↑(insert extra core : Finset ℕ) := by
        ext i; change g i = (m : ℤ) ↔ _; simp only [Finset.mem_coe, Finset.mem_insert]
        exact ⟨fun hg => (cov hg).elim Or.inr (fun he => Or.inl he.2),
          fun hi => hi.elim (fun he => he ▸ add) base⟩
      rw [seteq, Set.ncard_coe_finset, Finset.card_insert_of_notMem ne, hcore, ite_eq_left h]
    · have seteq : {i | g i = (m : ℤ)} = ↑core := by
        ext i; exact ⟨fun hi => (cov hi).resolve_right (fun hh => h hh.1), base⟩
      rw [seteq, Set.ncard_coe_finset, hcore, ite_eq_right h]

private lemma valid_two {u : List ℕ} (c : ℕ) (hu : Valid u) :
    Valid (1 :: c :: u) ↔ c = 0 ∨ (c = 1 ∧ u.getD 0 0 = 0) := by
  have hd := digit_bound _ hu.1 0
  simp only [valid_cons, hu, true_and, le_refl, forall_const]
  unfold free
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with e | e <;> rw [e] <;>
    simp <;> omega

private lemma valid_three {u : List ℕ} (b c : ℕ) (hu : Valid u) :
    Valid (1 :: c :: b :: u) ↔
      (b = 0 ∧ (c = 0 ∨ c = 1)) ∨ (b = 1 ∧ c = 0 ∧ free u = true) := by
  by_cases hb : Valid (b :: u)
  · rw [valid_two c hb]; change (c = 0 ∨ c = 1 ∧ b = 0) ↔ _
    obtain ⟨_, hle, hh⟩ := (valid_cons b u).mp hb
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with e | e <;> subst b <;> simp_all [or_comm]
  · have not : ¬ Valid (1 :: c :: b :: u) := fun h =>
      hb ((valid_cons ..).mp ((valid_cons ..).mp h).1).1
    rw [iff_false_intro not]; symm; apply iff_false_intro; rintro (⟨rfl, _⟩ | ⟨rfl, _, hf⟩)
    · exact hb ((valid_cons ..).mpr ⟨hu, by decide, by simp⟩)
    · exact hb ((valid_cons ..).mpr ⟨hu, le_rfl, fun _ => hf⟩)

private lemma occurs {w : List ℕ} (hh : Valid (1 :: w)) : ∃ i, F i = value (1 :: w) 0 := by
  classical
  exact ⟨_, Nat.nth_count ((column_iff _ hh).mpr rfl)⟩

private lemma one_val {w : List ℕ} (hw : Valid w) {m : ℕ} (hm : value w 0 = m) :
    value (1 :: w) 0 = V m 1 + 1 := by
  rw [value_cons, shift_value hw hm]; change 1 * 1 + V m 1 = V m 1 + 1; omega

private lemma two_val {w : List ℕ} (hw : Valid w) {m : ℕ} (hm : value w 0 = m) (c : ℕ) :
    value (1 :: c :: w) 0 = tag (fun n => V n 2) m c := by
  rw [value_cons, value_cons, shift_value hw hm]
  change 1 * 1 + (c * 2 + V m 2) = V m 2 + 2 * c + 1; omega

private lemma three_val {w : List ℕ} (hw : Valid w) {m : ℕ} (hm : value w 0 = m) (b c : ℕ) :
    value (1 :: c :: b :: w) 0 = tag (fun n => V n 3) m (c + 2 * b) := by
  rw [value_cons, value_cons, value_cons, shift_value hw hm]
  change 1 * 1 + (c * 2 + (b * 4 + V m 3)) = V m 3 + 2 * (c + 2 * b) + 1; omega

private lemma wall_formula {R : ℕ → List ℕ} (hR : ∀ i, IsTribonacciRepr (R i) (F i)) (r : ℕ) :
    wall R r = 1 + Nat.nth (fun m => W m ≠ .c) r := by
  let k := Nat.nth TrithoffGaps.nonC r
  have h := TrithoffGaps.col_entry (Nat.nth_mem_of_infinite TrithoffGaps.infinite_nonC r)
  rw [Nat.count_nth_of_infinite TrithoffGaps.infinite_nonC r, ← TrithoffGaps.first_column] at h
  change F r = TrithoffGaps.start k + 1 at h
  obtain ⟨c, b, u, e⟩ := repr_row r
  have hv := repr_valid (F r); have val := V_zero (F r); change value (repr (F r)) 0 = F r at val
  rw [e] at hv val
  have ht := ((valid_cons ..).mp hv).1
  have same : Nat.nth (fun m => W m ≠ .c) r = value (c :: b :: u) 0 :=
    TrithoffGaps.start_mono.injective (by
      have hs' : TrithoffGaps.start (value (c :: b :: u) 0) = V (value (c :: b :: u) 0) 1 :=
        shift_value (TrithoffGaps.valid_digits _) (TrithoffGaps.val_digits _) 1
      have he := one_val ht rfl
      change TrithoffGaps.start k = _
      rw [hs']; omega)
  rw [same, (coordinates hR r b c u hv val).1, add_comm]

private lemma seed_formula {R : ℕ → List ℕ} (hR : ∀ i, IsTribonacciRepr (R i) (F i)) :
    seed R 0 = 0 ∧ Monotone (seed R) ∧ ∀ m : ℕ, {i | seed R i = m}.ncard =
      if m ≠ 0 ∧ W (m - 1) = .a then 2 else 1 := by
  apply group_counts (seed R) (fun n => V n 2) (fun m => W m = .a) 1 (by decide) inc2.monotone rfl
  · intro m j hj; rw [incr2]; rcases hj with h | ⟨rfl, h⟩
    · split_ifs <;> omega
    · rw [ite_eq_left h]; omega
  · intro m c hc
    have hu := repr_valid m
    have hd : c = 0 ∨ (c = 1 ∧ (repr m).getD 0 0 = 0) := by
      rcases hc with h | ⟨rfl, h⟩
      · exact .inl (by omega)
      · exact .inr ⟨rfl, (class_of_word hu m (V_zero m)).1.mp h⟩
    have hv := (valid_two c hu).mpr hd
    obtain ⟨i, hi⟩ := occurs hv
    refine ⟨i, hi.trans (two_val hu (V_zero m) c), ?_⟩
    have hlen := repr_length m
    rcases e : repr m with _ | ⟨b, u⟩
    · simp [e] at hlen
    · rw [e] at hv hi
      have v := (coordinates hR i b c u hv hi.symm).2.1
      have hm := V_zero m; change value (repr m) 0 = m at hm; rw [e] at hm
      rw [v, hm]; unfold score; rcases hd with rfl | ⟨rfl, _⟩ <;> simp
  · intro i; obtain ⟨c, b, u, e⟩ := repr_row i
    have hv := repr_valid (F i); have hi := V_zero (F i); change value (repr (F i)) 0 = F i at hi
    rw [e] at hv hi
    have hu := ((valid_cons ..).mp ((valid_cons ..).mp hv).1).1
    let m := value (b :: u) 0
    have hd := (valid_two c hu).mp hv
    have admiss : Adm 1 (fun m => W m = .a) m c := hd.elim (fun he => .inl (by omega))
      (fun h => .inr ⟨h.1, (class_of_word hu m rfl).1.mpr h.2⟩)
    refine ⟨m, c, admiss, hi.symm.trans (two_val hu rfl c), ?_⟩
    rw [(coordinates hR i b c u hv hi).2.1]; rcases hd with rfl | ⟨rfl, _⟩ <;> simp [score, m]

private lemma pre_formula {R : ℕ → List ℕ} (hR : ∀ i, IsTribonacciRepr (R i) (F i)) :
    pre R 0 = 0 ∧ Monotone (pre R) ∧ ∀ m : ℕ, {i | pre R i = m}.ncard =
      if m ≠ 0 ∧ W (m - 1) ≠ .c then 3 else 2 := by
  apply group_counts (pre R) (fun n => V n 3) (fun m => W m ≠ .c) 2 (by decide) inc3.monotone rfl
  · intro m j hj; rw [incr3]; rcases hj with h | ⟨rfl, h⟩
    · split_ifs <;> omega
    · rcases (show W m = .a ∨ W m = .b by cases e : W m <;> simp_all) with e | e <;> simp [e]
  · intro m j hj
    have hu := repr_valid m
    obtain ⟨b, c, ok, tagj, sc⟩ : ∃ b c, Valid (1 :: c :: b :: repr m) ∧ c + 2 * b = j ∧
        m + b = score 2 m j := by
      rcases hj with hl | ⟨rfl, h⟩
      · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact ⟨0, 0, (valid_three 0 0 hu).mpr (.inl ⟨rfl, .inl rfl⟩), rfl, by simp [score]⟩
        · exact ⟨0, 1, (valid_three 0 1 hu).mpr (.inl ⟨rfl, .inr rfl⟩), rfl, by simp [score]⟩
      · have hf := (class_of_word hu m (V_zero m)).2.mp h
        exact ⟨1, 0, (valid_three 1 0 hu).mpr (.inr ⟨rfl, rfl, hf⟩), rfl, by simp [score]⟩
    obtain ⟨i, hi⟩ := occurs ok
    refine ⟨i, hi.trans (by rw [three_val hu (V_zero m), tagj]), ?_⟩
    rw [(coordinates hR i b c (repr m) ok hi.symm).2.2, ← sc, Nat.cast_add]
    change (V m 0 : ℤ) + b = _; rw [V_zero]
  · intro i; obtain ⟨c, b, u, e⟩ := repr_row i
    have hv := repr_valid (F i); have hi := V_zero (F i); change value (repr (F i)) 0 = F i at hi
    rw [e] at hv hi
    have hu := ((valid_cons ..).mp ((valid_cons ..).mp ((valid_cons ..).mp hv).1).1).1
    let m := value u 0
    have forms := (valid_three b c hu).mp hv
    refine ⟨m, c + 2 * b,?_, hi.symm.trans (three_val hu rfl b c),?_⟩
    · rcases forms with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl, h⟩
      · exact .inl (by decide)
      · exact .inl (by decide)
      · exact .inr ⟨rfl, (class_of_word hu m rfl).2.mpr h⟩
    · rw [(coordinates hR i b c u hv hi).2.2]
      rcases forms with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl, _⟩ <;> simp [m, score]

end MetaMathlibExt.TrithoffMultiplicities

namespace MetaMathlibExt

open TrithoffMultiplicities in
/-- **Wall, seed and pre-seed of the Trithoff array via the Tribonacci word.** Let
$f_1 < f_2 < \cdots$ be the positive integers whose Tribonacci representation ends in $1$ (the
first column of the Trithoff array). For each row $r \ge 1$ let $\mathrm{out}(f_r)$ and
$\mathrm{out}^2(f_r)$ be the Tribonacci values of the Tribonacci representation of $f_r$,
written most significant digit first, followed by one and by two zeros, that is, with one and
with two new least significant digits $0$. Define, in the integers, the wall
$W_r = \mathrm{out}^2(f_r) - \mathrm{out}(f_r) - f_r$, the seed
$S_r = \mathrm{out}(f_r) - f_r - W_r$ and the pre-seed $P_r = f_r - W_r - S_r$. Count positions
in the infinite Tribonacci word from $1$. Then (i) for every $r \ge 1$, $W_r$ is the $r$-th
position holding $a$ or $b$; (ii) $S_1 = 0$, the seed is non-decreasing in $r$, it takes the
value $0$ exactly once, and it takes each value $m \ge 1$ exactly twice if position $m$ holds
$a$ and exactly once otherwise; and (iii) $P_1 = 0$, the pre-seed is non-decreasing in $r$, it
takes the value $0$ exactly twice, and it takes each value $m \ge 1$ exactly three times if
position $m$ holds $a$ or $b$ and exactly twice if it holds $c$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Theorem 14 (`jis-2025-25.5.4-thm-14`). -/
public theorem trithoff_wall_seed_preseed (R : ℕ → List ℕ)
    (hR : ∀ r, IsTribonacciRepr (R r) (Nat.nth (fun m => 0 < m ∧ ∃ w,
        IsTribonacciRepr w m ∧ w.getD 0 0 = 1) r)) :
    let g₁ : ℕ → ℤ := fun r => Nat.nth (fun m => 0 < m ∧ ∃ w,
        IsTribonacciRepr w m ∧ w.getD 0 0 = 1) r
    let g₂ : ℕ → ℤ := fun r => tribonacciValue (0 :: R r)
    let g₃ : ℕ → ℤ := fun r => tribonacciValue (0 :: 0 :: R r)
    let wall := fun r => g₃ r - g₂ r - g₁ r
    let seed := fun r => g₂ r - g₁ r - wall r
    let preseed := fun r => g₁ r - wall r - seed r
    (∀ r, wall r = 1 + Nat.nth (fun m => InfiniteWord.tribonacciWord m ≠ .c) r) ∧
    (seed 0 = 0 ∧ Monotone seed ∧ ∀ m : ℕ, {r | seed r = m}.ncard =
      if m ≠ 0 ∧ InfiniteWord.tribonacciWord (m - 1) = .a then 2 else 1) ∧
    (preseed 0 = 0 ∧ Monotone preseed ∧ ∀ m : ℕ, {r | preseed r = m}.ncard =
      if m ≠ 0 ∧ InfiniteWord.tribonacciWord (m - 1) ≠ .c then 3 else 2) :=
  ⟨wall_formula hR, seed_formula hR, pre_formula hR⟩

end MetaMathlibExt
