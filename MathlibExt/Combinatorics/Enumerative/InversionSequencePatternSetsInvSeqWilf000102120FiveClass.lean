/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Triplewise


/-!
# Three inversion-sequence pattern sets containing 000, 102 and 120

We prove the two equalities of avoidance-count functions in Theorem 7. A sequence is
decomposed into a nondecreasing prefix, its first global maximum, and a monotone lower tail.
Reversing the lower tail exchanges `201` and `210`; moving a second maximum to the end
exchanges `101` and `110`. Both transformations preserve multiplicities and inversion bounds.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
  (2024), Article A76, Theorem 7.
-/

namespace MetaMathlibExt

private inductive Family where
  | descending | ascending | trailing
  deriving DecidableEq

private def fivePatterns (k : Family) : Set (Fin 3 → ℕ) :=
  match k with
  | .descending => {![0, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1]}
  | .ascending => {![0, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
  | .trailing => {![0, 0, 0], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}

private def otherRestrictions (k : Family) (x y z : ℕ) : Prop :=
  (x < y → x ≤ z) ∧ (y < x → z ≤ x) ∧
    (if k = .trailing then x = y → x ≤ z else x = z → x ≤ y) ∧
    (if k = .descending then y < z → x ≤ z else z < y → x ≤ y)

private theorem sameOrder000 (x y z : ℕ) :
    InvSeqPatternSameOrder x y z ![0, 0, 0] ↔ x = y ∧ y = z := by
  simp [invSeqPatternSameOrder_iff]
  omega

private theorem sameOrder101 (x y z : ℕ) :
    InvSeqPatternSameOrder x y z ![1, 0, 1] ↔ x = z ∧ y < x := by
  simp [invSeqPatternSameOrder_iff]
  omega

private theorem sameOrder102 (x y z : ℕ) :
    InvSeqPatternSameOrder x y z ![1, 0, 2] ↔ y < x ∧ x < z := by
  simp [invSeqPatternSameOrder_iff]
  omega

private theorem sameOrder110 (x y z : ℕ) :
    InvSeqPatternSameOrder x y z ![1, 1, 0] ↔ x = y ∧ z < x := by
  simp [invSeqPatternSameOrder_iff]
  omega

private theorem sameOrder120 (x y z : ℕ) :
    InvSeqPatternSameOrder x y z ![1, 2, 0] ↔ z < x ∧ x < y := by
  simp [invSeqPatternSameOrder_iff]
  omega

private theorem sameOrder201 (x y z : ℕ) :
    InvSeqPatternSameOrder x y z ![2, 0, 1] ↔ y < z ∧ z < x := by
  simp [invSeqPatternSameOrder_iff]
  omega

private theorem sameOrder210 (x y z : ℕ) :
    InvSeqPatternSameOrder x y z ![2, 1, 0] ↔ z < y ∧ y < x := by
  simp [invSeqPatternSameOrder_iff]
  omega

private theorem restrictions_iff (k : Family) (x y z : ℕ) :
    ((x = y → y ≠ z) ∧ otherRestrictions k x y z) ↔
      ∀ p ∈ fivePatterns k, ¬ InvSeqPatternSameOrder x y z p := by
  cases k <;>
    simp [fivePatterns, otherRestrictions, sameOrder000, sameOrder101, sameOrder102,
      sameOrder110, sameOrder120, sameOrder201, sameOrder210] <;> omega

private theorem triplewise_sublist {l r : List ℕ} {P : ℕ → ℕ → ℕ → Prop}
    (hs : l.Sublist r) (h : r.Triplewise P) : l.Triplewise P := by
  induction hs with
  | slnil => exact .nil
  | cons _ _ ih => exact ih (List.triplewise_cons.mp h).2
  | cons_cons _ _ ih =>
    exact .cons ((List.triplewise_cons.mp h).1.sublist ‹_›) (ih (List.triplewise_cons.mp h).2)

private theorem no_triple_iff_count (l : List ℕ) :
    l.Triplewise (fun x y z => x = y → y ≠ z) ↔ ∀ x, l.count x ≤ 2 := by
  constructor
  · intro h x
    by_contra hx
    have hs : (List.replicate 3 x).Sublist l := List.replicate_sublist_iff.mpr (by omega)
    have ht := triplewise_sublist hs h
    simp [List.replicate_succ] at ht
  · intro h
    have pair (a : ℕ) (r : List ℕ) (hr : r.count a ≤ 1) :
        r.Pairwise (fun x y => a = x → x ≠ y) := by
      induction r with
      | nil => exact .nil
      | cons x r ih =>
        rw [List.pairwise_cons]
        constructor
        · intro y hy he
          subst x
          have hz : r.count a = 0 := by simpa using hr
          have hn : a ∉ r := List.count_eq_zero.mp hz
          exact fun hxy => hn (hxy ▸ hy)
        · apply ih
          simp only [List.count_cons] at hr
          omega
    induction l with
    | nil => exact .nil
    | cons a l ih =>
      refine .cons (pair a l ?_) (ih ?_)
      · have := h a
        simpa using this
      · intro x
        have := h x
        simp only [List.count_cons] at this
        omega

private theorem sorted_restrictions (k : Family) (l : List ℕ)
    (h : l.Pairwise (· ≤ ·)) : l.Triplewise (otherRestrictions k) := by
  rw [List.triplewise_iff_getElem]
  intro i j a hij hja ha
  have hp := List.pairwise_iff_getElem.mp h
  have h₁ := hp i j (by omega) (by omega) hij
  have h₂ := hp j a (by omega) ha hja
  cases k <;> simp [otherRestrictions] <;> omega

private theorem joined_restrictions {k : Family} {p q : List ℕ}
    (hp : p.Pairwise (· ≤ ·)) (hq : q.Triplewise (otherRestrictions k))
    (hs : ∀ x ∈ p, ∀ y ∈ q, x ≤ y) :
    (p ++ q).Triplewise (otherRestrictions k) := by
  refine List.triplewise_append.mpr ⟨sorted_restrictions k p hp, hq, ?_, ?_⟩
  · intro x hx
    apply List.pairwise_of_forall_mem_list
    intro y hy z hz
    have hxy := hs x hx y hy
    have hxz := hs x hx z hz
    cases k <;> simp [otherRestrictions] <;> omega
  · intro z hz
    apply hp.imp_of_mem
    intro x y hx hy hxy
    have hxz := hs x hx z hz
    have hyz := hs y hy z hz
    cases k <;> simp [otherRestrictions] <;> omega

private theorem split_maximum (l : List ℕ) (m : ℕ) (hm : m ∈ l)
    (hb : ∀ x ∈ l, x ≤ m) :
    ∃ p r, l = p ++ m :: r ∧ (∀ x ∈ p, x < m) ∧ ∀ x ∈ r, x ≤ m := by
  induction l with
  | nil => simp at hm
  | cons x l ih =>
    by_cases he : x = m
    · subst x
      exact ⟨[], l, rfl, by simp, fun y hy => hb y (by simp [hy])⟩
    · obtain ⟨p, r, hpr, hp, hr⟩ := ih (by simpa [ne_comm.mp he] using hm)
        (fun y hy => hb y (by simp [hy]))
      refine ⟨x :: p, r, by simp [hpr], ?_, hr⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · have := hb y (by simp)
        omega
      · exact hp y hy

private theorem split_restrictions {k : Family} {p r : List ℕ} {m : ℕ}
    (h : (p ++ m :: r).Triplewise (otherRestrictions k)) (hp : ∀ x ∈ p, x < m) :
    p.Pairwise (· ≤ ·) ∧ (∀ x ∈ p, ∀ y ∈ r, x ≤ y) ∧
      r.Pairwise (otherRestrictions k m) := by
  obtain ⟨_, ht, hcross, hprefix⟩ := List.triplewise_append.mp h
  refine ⟨?_, ?_, (List.triplewise_cons.mp ht).1⟩
  · apply (hprefix m (by simp)).imp_of_mem
    intro x y hx _ hxy
    have := hp x hx
    have hh := hxy.2.1
    omega
  · intro x hx y hy
    exact (List.pairwise_cons.mp (hcross x hx)).1 y hy |>.1 (hp x hx)

private def tailOrdered (k : Family) (x y : ℕ) : Prop :=
  if k = .descending then y ≤ x else x ≤ y

private theorem lower_tail_ordered {k : Family} {m : ℕ} {t : List ℕ}
    (hp : t.Pairwise (otherRestrictions k m)) (ht : ∀ x ∈ t, x < m) :
    t.Pairwise (tailOrdered k) := by
  apply hp.imp_of_mem
  intro x y hx hy hxy
  have hxm := ht x hx
  have hym := ht y hy
  cases k <;> simp [tailOrdered, otherRestrictions] at hxy ⊢ <;> omega

private def extraMaximum (m : ℕ) (dup : Bool) : List ℕ := if dup then [m] else []

private theorem early_maximum_tail {k : Family} {m : ℕ} {r : List ℕ}
    (hk : k ≠ .trailing) (hp : r.Pairwise (otherRestrictions k m))
    (hr : ∀ x ∈ r, x ≤ m) (hc : r.count m ≤ 1) :
    ∃ t dup, r = extraMaximum m dup ++ t ∧ (∀ x ∈ t, x < m) ∧
      t.Pairwise (tailOrdered k) := by
  cases r with
  | nil => exact ⟨[], false, rfl, by simp, .nil⟩
  | cons x r =>
    by_cases he : x = m
    · subst x
      have hzero : r.count m = 0 := by simpa using hc
      have ht : ∀ y ∈ r, y < m := by
        intro y hy
        have hle := hr y (by simp [hy])
        have hne : m ≠ y := fun h => (List.count_eq_zero.mp hzero) (h ▸ hy)
        omega
      exact ⟨r, true, rfl, ht, lower_tail_ordered (List.pairwise_cons.mp hp).2 ht⟩
    · have ht : ∀ y ∈ x :: r, y < m := by
        intro y hy
        have hle := hr y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have hh := (List.pairwise_cons.mp hp).1 y hy
          have hxm := hr x (by simp)
          have hne : y ≠ m := by
            intro hym
            subst y
            cases k <;> simp [otherRestrictions] at hk hh <;> omega
          omega
      exact ⟨x :: r, false, rfl, ht, lower_tail_ordered hp ht⟩

private theorem trailing_maximum_tail {m : ℕ} {r : List ℕ}
    (hp : r.Pairwise (otherRestrictions .trailing m))
    (hr : ∀ x ∈ r, x ≤ m) (hc : r.count m ≤ 1) :
    ∃ t dup, r = t ++ extraMaximum m dup ∧ (∀ x ∈ t, x < m) ∧
      t.Pairwise (tailOrdered .trailing) := by
  by_cases hm : m ∈ r
  · obtain ⟨u, v, he, hul, _⟩ := split_maximum r m hm hr
    subst r
    have hzero : v.count m = 0 := by
      simp only [List.count_append, List.count_cons, beq_self_eq_true, ite_true] at hc
      omega
    have hv : v = [] := by
      cases v with
      | nil => rfl
      | cons y v =>
        have hy := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 y (by simp)
        have hym := hr y (by simp)
        have he : y = m := by simp [otherRestrictions] at hy; omega
        subst y
        simp at hzero
    subst v
    exact ⟨u, true, rfl, hul, lower_tail_ordered (List.pairwise_append.mp hp).1 hul⟩
  · have ht : ∀ x ∈ r, x < m := by
      intro x hx
      have hle := hr x hx
      have hne : m ≠ x := fun h => hm (h ▸ hx)
      omega
    exact ⟨r, false, by simp [extraMaximum], ht, lower_tail_ordered hp ht⟩

private theorem tail_restrictions {k : Family} {t : List ℕ}
    (h : t.Pairwise (tailOrdered k)) : t.Triplewise (otherRestrictions k) := by
  rw [List.triplewise_iff_getElem]
  intro i j a hij hja ha
  have hp := List.pairwise_iff_getElem.mp h
  have h₁ := hp i j (by omega) (by omega) hij
  have h₂ := hp j a (by omega) ha hja
  cases k <;> simp [tailOrdered, otherRestrictions] at h₁ h₂ ⊢ <;> omega

private theorem tail_pairs {k : Family} {m : ℕ} {t : List ℕ}
    (h : t.Pairwise (tailOrdered k)) (ht : ∀ x ∈ t, x < m) :
    t.Pairwise (otherRestrictions k m) := by
  apply h.imp_of_mem
  intro x y hx hy hxy
  have hxm := ht x hx
  have hym := ht y hy
  cases k <;> simp [tailOrdered, otherRestrictions] at hxy ⊢ <;> omega

private def arrangeTail (k : Family) (m : ℕ) (t : List ℕ) (dup : Bool) : List ℕ :=
  if k = .trailing then t ++ extraMaximum m dup else extraMaximum m dup ++ t

private theorem block_restrictions {k : Family} {m : ℕ} {t : List ℕ} (dup : Bool)
    (h : t.Pairwise (tailOrdered k)) (ht : ∀ x ∈ t, x < m) :
    (m :: arrangeTail k m t dup).Triplewise (otherRestrictions k) := by
  by_cases hk : k = .trailing
  · subst k
    have hsorted : (t ++ extraMaximum m dup).Pairwise (· ≤ ·) := by
      have hts : t.Pairwise (· ≤ ·) := h
      cases dup
      · simpa [extraMaximum] using hts
      · simp only [extraMaximum, ite_true, List.pairwise_append]
        refine ⟨hts, by simp, ?_⟩
        intro x hx y hy
        have he : y = m := by simpa using hy
        subst y
        exact (ht x hx).le
    have hbound : ∀ x ∈ t ++ extraMaximum m dup, x ≤ m := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (ht x hx).le
      · cases dup <;> simp [extraMaximum] at hx
        subst x
        exact le_rfl
    change (m :: (t ++ extraMaximum m dup)).Triplewise _
    apply List.Triplewise.cons _ (sorted_restrictions .trailing _ hsorted)
    apply hsorted.imp_of_mem
    intro x y hx hy hxy
    have hxle := hbound x hx
    have hyle := hbound y hy
    simp [otherRestrictions]
    omega
  · have hp := tail_pairs h ht
    have htrip := tail_restrictions h
    cases dup
    · simpa [arrangeTail, hk, extraMaximum] using List.Triplewise.cons hp htrip
    · change (m :: arrangeTail k m t true).Triplewise _
      simp only [arrangeTail, hk, ite_false, extraMaximum, ite_true,
        List.singleton_append]
      apply List.Triplewise.cons _ (List.Triplewise.cons hp htrip)
      rw [List.pairwise_cons]
      refine ⟨?_, hp⟩
      intro x hx
      have hxm := ht x hx
      cases k <;> simp [otherRestrictions] at hk ⊢; omega

private structure BlockDescription where
  initial : List ℕ
  maximum : ℕ
  tail : List ℕ
  duplicate : Bool

private def describeWord (k : Family) (d : BlockDescription) : List ℕ :=
  d.initial ++ d.maximum :: arrangeTail k d.maximum d.tail d.duplicate

private structure DescriptionOK (k : Family) (d : BlockDescription) : Prop where
  prefix_ordered : d.initial.Pairwise (· ≤ ·)
  prefix_lt : ∀ x ∈ d.initial, x < d.maximum
  tail_lt : ∀ x ∈ d.tail, x < d.maximum
  separated : ∀ x ∈ d.initial, ∀ y ∈ d.tail, x ≤ y
  tail_ordered : d.tail.Pairwise (tailOrdered k)
  prefix_bound : ∀ i : Fin d.initial.length, d.initial[i.val] ≤ i.val
  maximum_bound : d.maximum ≤ d.initial.length
  count_bound : ∀ x, (describeWord .trailing d).count x ≤ 2

private theorem describe_count (k : Family) (d : BlockDescription) (x : ℕ) :
    (describeWord k d).count x = (describeWord .trailing d).count x := by
  cases k <;> cases hd : d.duplicate <;>
    simp [describeWord, arrangeTail, extraMaximum, hd, List.count_append, List.count_cons,
      Nat.add_comm, Nat.add_left_comm]

private theorem describe_length (k : Family) (d : BlockDescription) :
    (describeWord k d).length = (describeWord .trailing d).length := by
  cases k <;> cases hd : d.duplicate <;> simp [describeWord, arrangeTail, extraMaximum, hd]

private theorem extra_member {m x : ℕ} {dup : Bool}
    (h : x ∈ extraMaximum m dup) : x = m := by
  cases dup
  · simp [extraMaximum] at h
  · simpa [extraMaximum] using h

private theorem describe_restrictions {k : Family} {d : BlockDescription}
    (h : DescriptionOK k d) : (describeWord k d).Triplewise (otherRestrictions k) := by
  apply joined_restrictions h.prefix_ordered
    (block_restrictions d.duplicate h.tail_ordered h.tail_lt)
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact (h.prefix_lt x hx).le
  · simp only [arrangeTail] at hy
    split at hy
    all_goals rcases List.mem_append.mp hy with hy | hy
    · exact h.separated x hx y hy
    · have he := extra_member hy
      subst y
      exact (h.prefix_lt x hx).le
    · have he := extra_member hy
      subst y
      exact (h.prefix_lt x hx).le
    · exact h.separated x hx y hy

private theorem describe_bound {k : Family} {d : BlockDescription}
    (h : DescriptionOK k d) :
    ∀ i : Fin (describeWord k d).length, (describeWord k d)[i.val] ≤ i.val := by
  intro i
  by_cases hi : i.val < d.initial.length
  · simpa [describeWord, List.getElem_append_left hi] using h.prefix_bound ⟨i.val, hi⟩
  · have hblock : ∀ x ∈ d.maximum :: arrangeTail k d.maximum d.tail d.duplicate,
        x ≤ d.maximum := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · simp only [arrangeTail] at hx
        split at hx
        all_goals rcases List.mem_append.mp hx with hx | hx
        · exact (h.tail_lt x hx).le
        · have he := extra_member hx
          subst x
          exact le_rfl
        · have he := extra_member hx
          subst x
          exact le_rfl
        · exact (h.tail_lt x hx).le
    change (d.initial ++ d.maximum :: arrangeTail k d.maximum d.tail d.duplicate)[i.val] ≤ i.val
    rw [List.getElem_append_right (by omega)]
    exact (hblock _ (List.getElem_mem _)).trans (h.maximum_bound.trans (by omega))

private def FiveWords (k : Family) (n : ℕ) : Type :=
  {l : List ℕ // l.length = n ∧ (∀ i : Fin l.length, l[i.val] ≤ i.val) ∧
    (∀ x, l.count x ≤ 2) ∧ l.Triplewise (otherRestrictions k)}

private theorem ofFn_avoids_iff {n : ℕ} (k : Family) (e : Fin n → ℕ) :
    ((∀ x, (List.ofFn e).count x ≤ 2) ∧ (List.ofFn e).Triplewise (otherRestrictions k)) ↔
      ∀ p ∈ fivePatterns k, ¬ InvSeqContainsPattern e p := by
  rw [← no_triple_iff_count]
  have hsplit : (List.ofFn e).Triplewise (fun x y z =>
      (x = y → y ≠ z) ∧ otherRestrictions k x y z) ↔
      (List.ofFn e).Triplewise (fun x y z => x = y → y ≠ z) ∧
        (List.ofFn e).Triplewise (otherRestrictions k) := by
    simp only [List.triplewise_iff_getElem, forall_and]
  rw [← hsplit, List.triplewise_iff_getElem]
  constructor
  · intro h p hp hcontains
    obtain ⟨i, j, a, hij, hja, hs⟩ := (invSeqContainsPattern_iff_exists_indices e p).mp hcontains
    have hh := h i.val j.val a.val hij hja (by simp)
    have hr : (e i = e j → e j ≠ e a) ∧ otherRestrictions k (e i) (e j) (e a) := by
      simpa using hh
    exact (restrictions_iff k _ _ _).mp hr p hp hs
  · intro h i j a hij hja ha
    have hain : a < n := by simpa using ha
    have hjin : j < n := hja.trans hain
    have hiin : i < n := hij.trans hjin
    apply (restrictions_iff k _ _ _).mpr
    intro p hp hs
    apply h p hp
    apply (invSeqContainsPattern_iff_exists_indices e p).mpr
    exact ⟨⟨i, hiin⟩, ⟨j, hjin⟩, ⟨a, hain⟩, hij, hja, by simpa using hs⟩

private def FiveSequences (k : Family) (n : ℕ) : Type :=
  {e : Fin n → ℕ // (∀ i, e i ≤ i.val) ∧ ∀ p ∈ fivePatterns k, ¬ InvSeqContainsPattern e p}

private def toFiveWord {k : Family} {n : ℕ} (e : FiveSequences k n) : FiveWords k n := by
  refine ⟨List.ofFn e.val, by simp, ?_, ?_⟩
  · intro i
    let j : Fin n := ⟨i.val, by simpa using i.isLt⟩
    simpa using e.property.1 j
  · exact (ofFn_avoids_iff k e.val).mpr e.property.2

private def wordFunction {k : Family} {n : ℕ} (w : FiveWords k n) : Fin n → ℕ :=
  fun i => w.val[i.val]'(by rw [w.property.1]; exact i.isLt)

private theorem ofFn_wordFunction {k : Family} {n : ℕ} (w : FiveWords k n) :
    List.ofFn (wordFunction w) = w.val := by
  apply List.ext_getElem (by simp [w.property.1])
  intro i hi hj
  simp [wordFunction]

private def toFiveSequence {k : Family} {n : ℕ} (w : FiveWords k n) : FiveSequences k n := by
  refine ⟨wordFunction w, ?_, (ofFn_avoids_iff k _).mp ?_⟩
  · intro i
    exact w.property.2.1 ⟨i.val, by rw [w.property.1]; exact i.isLt⟩
  · rw [ofFn_wordFunction]
    exact w.property.2.2

private def sequenceWordEquiv (k : Family) (n : ℕ) : FiveSequences k n ≃ FiveWords k n where
  toFun := toFiveWord
  invFun := toFiveSequence
  left_inv e := by
    apply Subtype.ext
    funext i
    simp [toFiveSequence, toFiveWord, wordFunction]
  right_inv w := by
    apply Subtype.ext
    exact ofFn_wordFunction w

private def DescriptionChoices (k : Family) (n : ℕ) : Type :=
  {d : Option BlockDescription //
    match d with
    | none => n = 0
    | some d => DescriptionOK k d ∧ (describeWord .trailing d).length = n}

private def encodeDescription {k : Family} {n : ℕ}
    (d : DescriptionChoices k n) : FiveWords k n := by
  rcases d with ⟨_ | d, h⟩
  · exact ⟨[], h.symm, fun i => Fin.elim0 i, by simp, .nil⟩
  · refine ⟨describeWord k d, (describe_length k d).trans h.2,
      describe_bound h.1, ?_, describe_restrictions h.1⟩
    intro x
    rw [describe_count]
    exact h.1.count_bound x

private theorem split_description {k : Family} {n : ℕ} (w : FiveWords k n)
    (hne : w.val ≠ []) :
    ∃ d, DescriptionOK k d ∧ describeWord k d = w.val := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, w.val.maximum = (m : WithBot ℕ) := by
    cases hm : w.val.maximum with
    | bot => exact False.elim (hne (List.maximum_eq_bot.mp hm))
    | coe m => exact ⟨m, rfl⟩
  obtain ⟨p, r, he, hp, hr⟩ := split_maximum w.val m (List.maximum_mem hm)
    (fun x hx => List.le_maximum_of_mem hx hm)
  have htrip : (p ++ m :: r).Triplewise (otherRestrictions k) := he ▸ w.property.2.2.2
  obtain ⟨hs, hsep, hpairs⟩ := split_restrictions htrip hp
  have hc : r.count m ≤ 1 := by
    have hcount := w.property.2.2.1 m
    rw [he] at hcount
    simp only [List.count_append, List.count_cons, beq_self_eq_true, ite_true] at hcount
    omega
  have htail : ∃ t dup, r = arrangeTail k m t dup ∧
      (∀ x ∈ t, x < m) ∧ t.Pairwise (tailOrdered k) := by
    by_cases hk : k = .trailing
    · subst k
      simpa [arrangeTail] using trailing_maximum_tail hpairs hr hc
    · simpa [arrangeTail, hk] using early_maximum_tail hk hpairs hr hc
  obtain ⟨t, dup, hrt, ht, hto⟩ := htail
  let d : BlockDescription := ⟨p, m, t, dup⟩
  have hd : describeWord k d = w.val := by simp [describeWord, d, ← hrt, he]
  refine ⟨d, ⟨hs, hp, ht, ?_, hto, ?_, ?_, ?_⟩, hd⟩
  · change ∀ x ∈ p, ∀ y ∈ t, x ≤ y
    intro x hx y hy
    apply hsep x hx y
    rw [hrt]
    simp only [arrangeTail]
    split <;> simp [hy]
  · change ∀ i : Fin p.length, p[i.val] ≤ i.val
    intro i
    have hib : i.val < w.val.length := by rw [he]; simp; omega
    have hb := w.property.2.1 ⟨i.val, hib⟩
    simpa [he, List.getElem_append_left i.isLt] using hb
  · change m ≤ p.length
    have hmb : p.length < w.val.length := by rw [he]; simp
    have hb := w.property.2.1 ⟨p.length, hmb⟩
    simpa [he] using hb
  · intro x
    rw [← describe_count k d x, hd]
    exact w.property.2.2.1 x

private theorem arrange_member {k : Family} {m x : ℕ} {t : List ℕ} {dup : Bool}
    (h : x ∈ arrangeTail k m t dup) : x ∈ t ∨ x = m := by
  simp only [arrangeTail] at h
  split at h
  all_goals rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (extra_member h)
  · exact Or.inr (extra_member h)
  · exact Or.inl h

private theorem describe_maximum_le {k : Family} {d : BlockDescription}
    (h : DescriptionOK k d) : ∀ x ∈ describeWord k d, x ≤ d.maximum := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact (h.prefix_lt x hx).le
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · rcases arrange_member hx with hx | rfl
      · exact (h.tail_lt x hx).le
      · exact le_rfl

private theorem describe_initial {k : Family} {d : BlockDescription}
    (h : DescriptionOK k d) :
    (describeWord k d).takeWhile (fun x => decide (x < d.maximum)) = d.initial := by
  rw [describeWord, List.takeWhile_append_of_pos (fun x hx => decide_eq_true (h.prefix_lt x hx))]
  simp

private theorem describe_maximum_count {k : Family} {d : BlockDescription}
    (h : DescriptionOK k d) :
    (describeWord k d).count d.maximum = if d.duplicate then 2 else 1 := by
  have hp : d.initial.count d.maximum = 0 := List.count_eq_zero.mpr (by
    intro hm
    have := h.prefix_lt d.maximum hm
    omega)
  have ht : d.tail.count d.maximum = 0 := List.count_eq_zero.mpr (by
    intro hm
    have := h.tail_lt d.maximum hm
    omega)
  cases k <;> cases hd : d.duplicate <;>
    simp [describeWord, arrangeTail, extraMaximum, hd, List.count_append, hp, ht]

private theorem describe_injective {k : Family} {a b : BlockDescription}
    (ha : DescriptionOK k a) (hb : DescriptionOK k b)
    (he : describeWord k a = describeWord k b) : a = b := by
  have hm : a.maximum = b.maximum := by
    apply le_antisymm
    · apply describe_maximum_le hb
      rw [← he]
      simp [describeWord]
    · apply describe_maximum_le ha
      rw [he]
      simp [describeWord]
  have hp : a.initial = b.initial := by
    rw [← describe_initial ha, he, hm, describe_initial hb]
  have hd : a.duplicate = b.duplicate := by
    have hc := congrArg (fun l => l.count a.maximum) he
    rw [describe_maximum_count ha, hm, describe_maximum_count hb] at hc
    cases hda : a.duplicate <;> cases hdb : b.duplicate <;> simp_all
  have hr : arrangeTail k b.maximum a.tail b.duplicate =
      arrangeTail k b.maximum b.tail b.duplicate := by
    have hh : b.initial ++ b.maximum :: arrangeTail k b.maximum a.tail b.duplicate =
        b.initial ++ b.maximum :: arrangeTail k b.maximum b.tail b.duplicate := by
      simpa only [describeWord, hp, hm, hd] using he
    exact (List.cons.inj (List.append_cancel_left hh)).2
  have ht : a.tail = b.tail := by
    cases k <;> cases hd : b.duplicate <;> simpa [arrangeTail, extraMaximum, hd] using hr
  cases a with
  | mk ap am atail ad =>
    cases b with
    | mk bp bm bt bd =>
      dsimp at hp hm ht hd
      subst bp
      subst bm
      subst bt
      subst bd
      rfl

private theorem encodeDescription_injective (k : Family) (n : ℕ) :
    Function.Injective (@encodeDescription k n) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ he
  have hv := congrArg Subtype.val he
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      change [] = describeWord k b at hv
      simp [describeWord] at hv
  | some a =>
    cases b with
    | none =>
      change describeWord k a = [] at hv
      simp [describeWord] at hv
    | some b =>
      change DescriptionOK k a ∧ _ at ha
      change DescriptionOK k b ∧ _ at hb
      change describeWord k a = describeWord k b at hv
      exact Subtype.ext (congrArg some (describe_injective ha.1 hb.1 hv))

private theorem encodeDescription_surjective (k : Family) (n : ℕ) :
    Function.Surjective (@encodeDescription k n) := by
  intro w
  by_cases hnil : w.val = []
  · have hn : n = 0 := by simpa [hnil] using w.property.1.symm
    refine ⟨⟨none, hn⟩, Subtype.ext ?_⟩
    exact hnil.symm
  · obtain ⟨d, hd, he⟩ := split_description w hnil
    have hlen : (describeWord .trailing d).length = n := by
      rw [← describe_length k d, he]
      exact w.property.1
    exact ⟨⟨some d, hd, hlen⟩, Subtype.ext he⟩

private noncomputable def descriptionWordEquiv (k : Family) (n : ℕ) :
    DescriptionChoices k n ≃ FiveWords k n :=
  Equiv.ofBijective encodeDescription
    ⟨encodeDescription_injective k n, encodeDescription_surjective k n⟩

private def orderedFamily (ascending : Bool) : Family :=
  if ascending then .ascending else .descending

private def reversedDescription (d : BlockDescription) : BlockDescription :=
  {d with tail := d.tail.reverse}

private theorem reversed_description_ok (ascending : Bool) {d : BlockDescription}
    (h : DescriptionOK (orderedFamily ascending) d) :
    DescriptionOK (orderedFamily (!ascending)) (reversedDescription d) := by
  refine ⟨h.prefix_ordered, h.prefix_lt, ?_, ?_, ?_, h.prefix_bound, h.maximum_bound, ?_⟩
  · intro x hx
    exact h.tail_lt x (List.mem_reverse.mp hx)
  · intro x hx y hy
    exact h.separated x hx y (List.mem_reverse.mp hy)
  · change d.tail.reverse.Pairwise (tailOrdered (orderedFamily (!ascending)))
    rw [List.pairwise_reverse]
    cases ascending <;> exact h.tail_ordered
  · intro x
    simpa [describeWord, reversedDescription, arrangeTail, List.count_append, List.count_cons]
      using h.count_bound x

private theorem reversed_description_length (d : BlockDescription) :
    (describeWord .trailing (reversedDescription d)).length =
      (describeWord .trailing d).length := by
  simp [describeWord, reversedDescription, arrangeTail]

private def reverseChoices (ascending : Bool) (n : ℕ)
    (d : DescriptionChoices (orderedFamily ascending) n) :
    DescriptionChoices (orderedFamily (!ascending)) n := by
  rcases d with ⟨_ | d, h⟩
  · exact ⟨none, h⟩
  · exact ⟨some (reversedDescription d), reversed_description_ok ascending h.1,
      (reversed_description_length d).trans h.2⟩

private def reverseChoicesEquiv (n : ℕ) :
    DescriptionChoices .descending n ≃ DescriptionChoices .ascending n where
  toFun := reverseChoices false n
  invFun := reverseChoices true n
  left_inv d := by
    rcases d with ⟨_ | d, h⟩
    · rfl
    · apply Subtype.ext
      change some (reversedDescription (reversedDescription d)) = some d
      cases d
      simp [reversedDescription]
  right_inv d := by
    rcases d with ⟨_ | d, h⟩
    · rfl
    · apply Subtype.ext
      change some (reversedDescription (reversedDescription d)) = some d
      cases d
      simp [reversedDescription]

private theorem ascending_trailing_description (d : BlockDescription) :
    DescriptionOK .ascending d ↔ DescriptionOK .trailing d := by
  constructor
  all_goals intro h
  all_goals exact ⟨h.prefix_ordered, h.prefix_lt, h.tail_lt, h.separated, h.tail_ordered,
    h.prefix_bound, h.maximum_bound, h.count_bound⟩

private def ascendingTrailingChoicesEquiv (n : ℕ) :
    DescriptionChoices .ascending n ≃ DescriptionChoices .trailing n :=
  Equiv.subtypeEquivRight fun d => by
    cases d with
    | none => rfl
    | some d => exact and_congr (ascending_trailing_description d) Iff.rfl

private theorem count_equiv (a b : Family) (n : ℕ)
    (h : DescriptionChoices a n ≃ DescriptionChoices b n) :
    invSeqAvoidCount (fivePatterns a) n = invSeqAvoidCount (fivePatterns b) n := by
  change Nat.card (FiveSequences a n) = Nat.card (FiveSequences b n)
  exact Nat.card_congr ((sequenceWordEquiv a n).trans ((descriptionWordEquiv a n).symm.trans
    (h.trans ((descriptionWordEquiv b n).trans (sequenceWordEquiv b n).symm))))

@[expose] public section

/-- **Three I-Wilf-equivalent sets of five patterns containing $000$, $102$ and $120$.** Write
length-3 patterns as digit strings ($101$ is the pattern $(1, 0, 1)$) and let $|I_n(B)|$ be the
number of inversion sequences of length $n$ that avoid every pattern in the set $B$. For
$B_1 = \{000, 101, 102, 120, 201\}$, $B_2 = \{000, 101, 102, 120, 210\}$ and
$B_3 = \{000, 102, 110, 120, 210\}$, and for every $n \ge 0$,
$|I_n(B_1)| = |I_n(B_2)| = |I_n(B_3)|$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 7 (`integers-2024-A76-thm-7`). -/
public theorem invSeq_wilf_000_102_120_five_class :
    invSeqAvoidCount ({![0, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) := by
  constructor
  · funext n
    exact count_equiv .descending .ascending n (reverseChoicesEquiv n)
  · funext n
    exact count_equiv .ascending .trailing n (ascendingTrailingChoicesEquiv n)

end

end MetaMathlibExt
