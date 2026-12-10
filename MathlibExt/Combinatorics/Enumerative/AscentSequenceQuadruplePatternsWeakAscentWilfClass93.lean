/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weak ascent Wilf equivalence and generating function, class 93

Reversing the suffix after the maximum exchanges the weak ascent sequences avoiding
`011, 102, 120, 201` and those avoiding `011, 102, 120, 210`.
The first family is counted by an all-zero word and nonempty subsets of `{1, …, N}` for
`N < n`, giving `2 ^ n - n` words and the stated generating-function identity.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 7 (`integers-2025-A80-thm-7`).
-/

/-
The triple and append helpers, and the subtype-equivalence construction, are adapted from
facebookresearch/atlas-lean, revision aa27190d999f97b54625ee488c257c56ca277041,
MathlibExt/Combinatorics/Enumerative/WeakAscentWilfClass162.lean:
`contains_triple`, `avoid_iff`, `pair_append`, `triple_append`, and `weakAscent_wilf_class162`.
Copyright (c) Meta Platforms, Inc. and affiliates. The source is licensed under its root LICENSE
and lists no individual authors.
-/

namespace MetaMathlibExt
namespace weakAscent_wilf_class93

open List

private def patterns : Bool → Finset (List ℕ)
  | false => {[0, 1, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]}
  | true => {[0, 1, 1], [1, 0, 2], [1, 2, 0], [2, 1, 0]}

private def Bad (side : Bool) (a b c : ℕ) : Prop :=
  (a < b ∧ b = c) ∨ (b < a ∧ a < c) ∨ (c < a ∧ a < b) ∨
    if side then c < b ∧ b < a else b < c ∧ c < a

private def Avoid (side : Bool) (w : List ℕ) : Prop :=
  ∀ ⦃a b c : ℕ⦄, [a, b, c] <+ w → ¬ Bad side a b c

private theorem contains_triple (w : List ℕ) (x y z : ℕ) :
    ContainsPattern w [x, y, z] ↔ ∃ a b c, [a, b, c] <+ w ∧
      ((a < b ↔ x < y) ∧ (b < a ↔ y < x) ∧ (a < c ↔ x < z) ∧
        (c < a ↔ z < x) ∧ (b < c ↔ y < z) ∧ (c < b ↔ z < y)) := by
  constructor
  · rintro ⟨s, hs, hl, ho⟩
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    refine ⟨a, b, c, hs, ?_⟩
    simp only [length_cons, length_nil, Nat.forall_lt_succ_left] at ho
    simpa [List.getD, and_assoc, and_left_comm, and_comm] using ho
  · rintro ⟨a, b, c, hs, ho⟩
    refine ⟨[a, b, c], hs, rfl, ?_⟩
    simp only [length_cons, length_nil, Nat.forall_lt_succ_left]
    simpa [List.getD, and_assoc, and_left_comm, and_comm] using ho

private theorem avoid_iff (side : Bool) (w : List ℕ) :
    (∀ p ∈ patterns side, ¬ ContainsPattern w p) ↔ Avoid side w := by
  cases side <;> simp [patterns, contains_triple, Avoid, Bad] <;> grind

private theorem pair_append (a b : ℕ) (u v : List ℕ) :
    [a, b] <+ u ++ v ↔ [a, b] <+ u ∨ (a ∈ u ∧ b ∈ v) ∨ [a, b] <+ v := by
  rw [sublist_append_iff]
  simp [cons_eq_append_iff, or_and_right, exists_or, and_assoc, or_comm, or_left_comm]

private theorem triple_append (a b c : ℕ) (u v : List ℕ) :
    [a, b, c] <+ u ++ v ↔ [a, b, c] <+ u ∨ ([a, b] <+ u ∧ c ∈ v) ∨
      (a ∈ u ∧ [b, c] <+ v) ∨ [a, b, c] <+ v := by
  rw [sublist_append_iff]
  simp [cons_eq_append_iff, or_and_right, exists_or, and_assoc, or_comm, or_left_comm,
    or_assoc]

private theorem wasc_mono (w : List ℕ) (i j : ℕ) (hij : i ≤ j) :
    wordWeakAscents (w.take i) ≤ wordWeakAscents (w.take j) := by
  induction w generalizing i j with
  | nil => simp [wordWeakAscents]
  | cons a w ih =>
    cases i with
    | zero => simp [wordWeakAscents]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases w with
        | nil => simp [wordWeakAscents]
        | cons b w =>
          cases i with
          | zero => simp [wordWeakAscents]
          | succ i =>
            cases j with
            | zero => omega
            | succ j =>
              have h := ih (i + 1) (j + 1) (by omega)
              simpa [wordWeakAscents] using Nat.add_le_add_left h
                (if a ≤ b then 1 else 0)

private theorem wasc_sorted (w : List ℕ) (hw : w.Pairwise (· ≤ ·)) :
    wordWeakAscents w = w.length - 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      obtain ⟨ha, ht⟩ := pairwise_cons.mp hw
      have hab := ha b (by simp)
      have h := ih ht
      simp only [wordWeakAscents, ite_eq_left hab, length_cons] at *
      omega

private def TailRel (side : Bool) (a b : ℕ) : Prop :=
  (if side then a ≤ b else b ≤ a) ∧ (a = b → a = 0)

private theorem peak_shape (side : Bool) (H : ℕ) (u v : List ℕ) (hH : 0 < H)
    (hmax : ∀ a ∈ u ++ H :: v, a ≤ H) (hav : Avoid side (0 :: (u ++ H :: v))) :
    (0 :: u).Pairwise (· ≤ ·) ∧
      (∀ a ∈ u, a < H) ∧ (∀ a ∈ v, a < H) ∧
      v.Pairwise (TailRel side) ∧
      (∀ a ∈ u, ∀ b ∈ v, a = 0 ∨ a < b) := by
  have duplicate (a : ℕ) (ha : 0 < a) (hs : [a, a] <+ u ++ H :: v) : False := by
    have h := hav (hs.cons_cons 0)
    simp [Bad] at h
    omega
  have hu (a : ℕ) (ha : a ∈ u) : a < H := by
    have hle := hmax a (by simp [ha])
    by_contra hn
    have heq : a = H := by omega
    subst a
    exact duplicate H hH ((pair_append H H u (H :: v)).mpr (Or.inr (Or.inl
      ⟨ha, by simp⟩)))
  have hv (a : ℕ) (ha : a ∈ v) : a < H := by
    have hle := hmax a (by simp [ha])
    by_contra hn
    have heq : a = H := by omega
    subst a
    have hs : [H, H] <+ H :: v := (singleton_sublist.mpr ha).cons_cons H
    exact duplicate H hH (hs.trans (sublist_append_right u (H :: v)))
  refine ⟨?_, hu, hv, ?_, ?_⟩
  · apply pairwise_cons.mpr
    refine ⟨fun a _ => Nat.zero_le a, pairwise_of_forall_sublist ?_⟩
    intro a b hs
    have ha := hu a (hs.subset (by simp))
    have h := hav (((triple_append a b H u (H :: v)).mpr
      (Or.inr (Or.inl ⟨hs, by simp⟩))).cons 0)
    simp [Bad] at h
    omega
  · apply pairwise_of_forall_sublist
    intro a b hs
    have ha := hv a (hs.subset (by simp))
    have hb := hv b (hs.subset (by simp))
    have h := hav ((hs.cons_cons H).trans (sublist_append_right u (H :: v)) |>.cons 0)
    have heq : a = b → a = 0 := by
      intro he
      by_contra hn
      have hs' : [a, a] <+ u ++ H :: v := by
        simpa [he] using hs.trans (((Sublist.refl v).cons H).trans
          (sublist_append_right u (H :: v)))
      exact duplicate a (by omega) hs'
    cases side <;> simp [Bad, TailRel] at * <;> omega
  · intro a ha b hb
    have h := hav (((triple_append a H b u (H :: v)).mpr
      (Or.inr (Or.inr (Or.inl ⟨ha, (singleton_sublist.mpr hb).cons_cons H⟩)))).cons 0)
    have hlt := hu a ha
    have hbt := hv b hb
    have hne : a = b → a = 0 := by
      intro he
      by_contra hn
      exact duplicate a (by omega) ((pair_append a a u (H :: v)).mpr
        (Or.inr (Or.inl ⟨ha, by simp [he, hb]⟩)))
    simp [Bad] at h
    omega

private def NoRep (w : List ℕ) : Prop := w.Pairwise (fun a b => a = b → a = 0)

private theorem noRep_of_avoid (side : Bool) (w : List ℕ) (hw : Avoid side (0 :: w)) :
    NoRep (0 :: w) := by
  apply pairwise_cons.mpr
  refine ⟨fun _ _ _ => rfl, pairwise_of_forall_sublist ?_⟩
  intro a b hs he
  subst b
  by_contra hn
  have h := hw (hs.cons_cons 0)
  simp [Bad] at h
  omega

private theorem noRep_perm (u v : List ℕ) (h : u ~ v) (hu : NoRep u) : NoRep v := by
  exact hu.perm h (by intro a b hab he; simpa [he] using hab he.symm)

private theorem avoid_shape (side : Bool) (H : ℕ) (u v : List ℕ)
    (hn : NoRep (u ++ H :: v)) (hu : u.Pairwise (· ≤ ·))
    (humax : ∀ a ∈ u, a < H) (hvmax : ∀ a ∈ v, a < H)
    (hv : v.Pairwise (TailRel side))
    (hcross : ∀ a ∈ u, ∀ b ∈ v, a = 0 ∨ a < b) : Avoid side (u ++ H :: v) := by
  intro a b c hs
  have hne : ¬ (a < b ∧ b = c) := by
    rintro ⟨hab, he⟩
    have hp : [b, c] <+ u ++ H :: v := ((nil_sublist [a]).append (Sublist.refl [b, c])).trans hs
    have hz := hn.sublist hp
    simp only [pairwise_cons, mem_cons] at hz
    have := hz.1 c (by simp) he
    omega
  rcases (triple_append a b c u (H :: v)).mp hs with hs | ⟨hp, hc⟩ | ⟨ha, hp⟩ | hs
  · have hsorted := hu.sublist hs
    simp only [pairwise_cons, mem_cons] at hsorted
    have hab := hsorted.1 b (by simp)
    have hac := hsorted.1 c (by simp)
    have hbc := hsorted.2.1 c (by simp)
    cases side <;> simp [Bad] at * <;> omega
  · have hsorted := hu.sublist hp
    have hab : a ≤ b := by simpa using hsorted
    have hac : a ≤ c := by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (humax a (hp.subset (by simp))).le
      · rcases hcross a (hp.subset (by simp)) c hc with rfl | h
        · omega
        · exact h.le
    cases side <;> simp [Bad] at * <;> omega
  · have hab : a ≤ b := by
      have hb := hp.subset (by simp : b ∈ [b, c])
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (humax a ha).le
      · rcases hcross a ha b hb with rfl | h
        · omega
        · exact h.le
    have hac : a ≤ c := by
      have hc := hp.subset (by simp : c ∈ [b, c])
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (humax a ha).le
      · rcases hcross a ha c hc with rfl | h
        · omega
        · exact h.le
    cases side <;> simp [Bad] at * <;> omega
  · rcases sublist_cons_iff.mp hs with hs | ⟨l, he, hp⟩
    · have ht := hv.sublist hs
      have hab : TailRel side a b := (pairwise_cons.mp ht).1 b (by simp)
      have hac : TailRel side a c := (pairwise_cons.mp ht).1 c (by simp)
      have hbc : TailRel side b c := (pairwise_cons.mp (pairwise_cons.mp ht).2).1 c (by simp)
      cases side <;> simp [Bad, TailRel] at * <;> omega
    · obtain ⟨rfl, rfl⟩ : a = H ∧ l = [b, c] := by
        have h := List.cons.inj he
        exact ⟨h.1, h.2.symm⟩
      have hb := hvmax b (hp.subset (by simp))
      have hc := hvmax c (hp.subset (by simp))
      have hbc : TailRel side b c := by simpa using hv.sublist hp
      cases side <;> simp [Bad, TailRel] at * <;> omega

private def turn (w : List ℕ) : List ℕ :=
  let H := w.toFinset.sup id
  let i := w.idxOf H + 1
  w.take i ++ (w.drop i).reverse

private theorem turn_perm (w : List ℕ) : turn w ~ w := by
  unfold turn
  exact ((Perm.refl _).append (reverse_perm _)).trans (by rw [take_append_drop])

private theorem turn_form (H : ℕ) (u v : List ℕ) (hu : H ∉ u)
    (hmax : ∀ a ∈ u ++ H :: v, a ≤ H) :
    turn (u ++ H :: v) = u ++ H :: v.reverse := by
  have hsup : (u ++ H :: v).toFinset.sup id = H := by
    apply le_antisymm
    · exact Finset.sup_le fun a ha => hmax a (by simpa only [mem_toFinset] using ha)
    · exact Finset.le_sup (f := id) (by simp : H ∈ (u ++ H :: v).toFinset)
  unfold turn
  rw [hsup]
  simp [idxOf_append, hu, take_append, drop_append,
    take_of_length_le (by omega : u.length ≤ u.length + 1),
    drop_of_length_le (by omega : u.length ≤ u.length + 1)]

private theorem first_split (H : ℕ) (w : List ℕ) (hH : H ∈ w) :
    ∃ u v : List ℕ, w = u ++ H :: v ∧ H ∉ u := by
  induction w with
  | nil => simp at hH
  | cons a w ih =>
    by_cases ha : a = H
    · subst a
      exact ⟨[], w, rfl, by simp⟩
    · obtain ⟨u, v, he, hu⟩ := ih (by simpa [Ne.symm ha] using hH)
      exact ⟨a :: u, v, by simp [he], by simp [hu, Ne.symm ha]⟩

private theorem turn_involution (w : List ℕ) : turn (turn w) = w := by
  by_cases hw : w = []
  · simp [hw, turn]
  · let H := w.toFinset.max' (by simpa using hw : w.toFinset.Nonempty)
    have hmem : H ∈ w := by simpa [H] using Finset.max'_mem w.toFinset _
    have hmax : ∀ a ∈ w, a ≤ H := fun a ha => Finset.le_max' _ _ (by simpa using ha)
    obtain ⟨u, v, he, hu⟩ := first_split H w hmem
    have hmaxu : ∀ a ∈ u ++ H :: v, a ≤ H := by simpa only [he] using hmax
    have hmax' : ∀ a ∈ u ++ H :: v.reverse, a ≤ H := by
      intro a ha
      exact hmaxu a (by simpa only [mem_append, mem_cons, mem_reverse] using ha)
    rw [he, turn_form H u v hu hmaxu, turn_form H u v.reverse hu hmax', reverse_reverse]

private theorem weak_turn_form (H : ℕ) (u v : List ℕ)
    (hw : IsWeakAscentSeq (u ++ H :: v)) (hmax : ∀ a ∈ v, a ≤ H) :
    IsWeakAscentSeq (u ++ H :: v.reverse) := by
  have hH := hw.2 u.length (by simp)
  have hb : H ≤ wordWeakAscents u + 1 := by
    simpa only [getElem_append_right (le_refl u.length), Nat.sub_self,
      getElem_cons_zero, take_append, take_length, take_zero, append_nil] using hH
  constructor
  · intro h
    cases u with
    | nil => simpa using hw.1 (by simp)
    | cons a u => simpa using hw.1 (by simp)
  · intro i hi
    by_cases hil : i < u.length
    · have hold := hw.2 i (by simpa using hi)
      simpa [getElem_append_left hil, take_append_of_le_length hil.le] using hold
    · have hle : u.length ≤ i := by omega
      have hm : (u ++ H :: v.reverse)[i] ≤ H := by
        rw [getElem_append_right (by omega)]
        have hmem := getElem_mem (l := H :: v.reverse) (n := i - u.length) (by
          simp only [length_cons, length_reverse]
          simp only [length_append, length_cons, length_reverse] at hi
          omega)
        rcases mem_cons.mp hmem with he | he
        · omega
        · exact hmax _ (by simpa using he)
      have hmon := wasc_mono (u ++ H :: v.reverse) u.length i hle
      simp only [take_append_of_le_length (le_refl u.length), take_length] at hmon
      exact hm.trans (hb.trans (Nat.add_le_add_right hmon 1))

private theorem tailRel_reverse (side : Bool) (v : List ℕ)
    (hv : v.Pairwise (TailRel side)) : v.reverse.Pairwise (TailRel (!side)) := by
  apply hv.reverse.imp
  intro a b hab
  cases side <;> simp only [TailRel, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true] at hab ⊢ <;> grind

private theorem avoid_zero (side : Bool) (w : List ℕ) (hw : ∀ a ∈ w, a = 0) :
    Avoid side w := by
  intro a b c hs
  have ha := hw a (hs.subset (by simp))
  have hb := hw b (hs.subset (by simp))
  have hc := hw c (hs.subset (by simp))
  simp [Bad, ha, hb, hc]

private theorem turn_maps (side : Bool) (w : List ℕ) (hw : IsWeakAscentSeq w)
    (hav : Avoid side w) : IsWeakAscentSeq (turn w) ∧ Avoid (!side) (turn w) := by
  cases w with
  | nil => simpa [turn] using And.intro hw (avoid_zero (!side) [] (by simp))
  | cons a w =>
    have ha : a = 0 := hw.1 (by simp)
    subst a
    let H := (0 :: w).toFinset.max' (by simp)
    have hmem : H ∈ 0 :: w := by simpa [H] using Finset.max'_mem (0 :: w).toFinset (by simp)
    have hmax : ∀ a ∈ 0 :: w, a ≤ H := fun a ha => Finset.le_max' _ _ (by simpa using ha)
    by_cases hH : H = 0
    · have hz : ∀ a ∈ turn (0 :: w), a = 0 := by
        intro a ha
        have hle := hmax a ((turn_perm (0 :: w)).mem_iff.mp ha)
        omega
      constructor
      · constructor
        · intro h
          exact hz _ (getElem_mem h)
        · intro i hi
          rw [hz _ (getElem_mem hi)]
          omega
      · exact avoid_zero (!side) _ hz
    · have hpos : 0 < H := by omega
      have ht : H ∈ w := by simpa [hH] using hmem
      obtain ⟨u, v, he, hu⟩ := first_split H w ht
      have hmaxu : ∀ a ∈ u ++ H :: v, a ≤ H := by
        intro a ha
        exact hmax a (by simp [he, ha])
      have havu : Avoid side (0 :: (u ++ H :: v)) := by simpa only [he] using hav
      obtain ⟨hpre, humax, hvmax, hv, hcross⟩ := peak_shape side H u v hpos hmaxu havu
      have hturn : turn (0 :: w) = (0 :: u) ++ H :: v.reverse := by
        rw [he]
        exact turn_form H (0 :: u) v (by simp [hH, hu]) (by simpa only [he, cons_append] using hmax)
      rw [hturn]
      constructor
      · apply weak_turn_form H (0 :: u) v
        · simpa only [he, cons_append] using hw
        · exact fun a ha => (hvmax a ha).le
      · apply avoid_shape (!side) H (0 :: u) v.reverse
        · rw [← hturn]
          exact noRep_perm (0 :: w) _ (turn_perm (0 :: w)).symm
            (noRep_of_avoid side w hav)
        · exact hpre
        · intro a ha
          rcases mem_cons.mp ha with rfl | ha
          · exact hpos
          · exact humax a ha
        · simpa only [mem_reverse] using hvmax
        · exact tailRel_reverse side v hv
        · intro a ha b hb
          rcases mem_cons.mp ha with rfl | ha
          · exact Or.inl rfl
          · exact hcross a ha b (by simpa using hb)

private theorem card_eq (n : ℕ) :
    (weakAscentAvoiders (patterns false) n).ncard =
      (weakAscentAvoiders (patterns true) n).ncard := by
  have maps (side : Bool) (w : List ℕ) (hw : w ∈ weakAscentAvoiders (patterns side) n) :
      turn w ∈ weakAscentAvoiders (patterns (!side)) n := by
    obtain ⟨hlen, hweak, hav⟩ := hw
    obtain ⟨hweak', hav'⟩ := turn_maps side w hweak ((avoid_iff side w).mp hav)
    exact ⟨(turn_perm w).length_eq.trans hlen, hweak', (avoid_iff (!side) (turn w)).mpr hav'⟩
  apply Set.ncard_congr'
  exact {
    toFun := fun w => ⟨turn w, maps false w w.property⟩
    invFun := fun w => ⟨turn w, maps true w w.property⟩
    left_inv := fun w => Subtype.ext (turn_involution w)
    right_inv := fun w => Subtype.ext (turn_involution w) }

private theorem zero_partition (w : List ℕ) (hw : w.Pairwise (· ≤ ·)) :
    w = replicate (w.count 0) 0 ++ w.filter (· != 0) := by
  have hleft : (w.filter (· == 0) ++ w.filter (fun a => !(a == 0))).Pairwise (· ≤ ·) := by
    apply pairwise_append.mpr
    refine ⟨hw.filter _, hw.filter _, ?_⟩
    intro a ha b hb
    have ha0 : a = 0 := by simpa using (mem_filter.mp ha).2
    omega
  have heq := Perm.eq_of_pairwise' hleft hw (filter_append_perm (· == 0) w)
  simpa only [filter_beq, bne] using heq.symm

private theorem positive_nodup (w : List ℕ) (hw : NoRep w) :
    (w.filter (· != 0)).Nodup := by
  apply nodup_iff_pairwise_ne.mpr
  apply (hw.filter (· != 0)).imp_of_mem
  intro a b ha hb hab he
  have hz := hab he
  have hn := (mem_filter.mp ha).2
  simp [hz] at hn

private theorem strict_sorted (w : List ℕ) (horder : w.Pairwise (· ≤ ·)) (hn : w.Nodup) :
    w.Pairwise (· < ·) := by
  exact (horder.and (nodup_iff_pairwise_ne.mp hn)).imp
    (fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)

private def Good (n N : ℕ) (s : List ℕ) : Prop :=
  0 < N ∧ N < n ∧ s ≠ [] ∧ s.Pairwise (· < ·) ∧ ∀ a ∈ s, 0 < a ∧ a ≤ N

private def render (n N : ℕ) (s : List ℕ) : List ℕ :=
  let j := N + s.length - n
  replicate (N - j) 0 ++ s.take j ++ (s.drop j).reverse ++
    replicate (n - N - s.length) 0

private theorem normal_encoding (n : ℕ) (w : List ℕ)
    (hw : w ∈ weakAscentAvoiders (patterns false) n) :
    w = replicate n 0 ∨ ∃ N s, Good n N s ∧ w = render n N s := by
  obtain ⟨hlen, hweak, hav⟩ := hw
  have hav := (avoid_iff false w).mp hav
  cases w with
  | nil => left; simpa using hlen.symm
  | cons a w =>
    have ha : a = 0 := hweak.1 (by simp)
    subst a
    let H := (0 :: w).toFinset.max' (by simp)
    have hmem : H ∈ 0 :: w := by simpa [H] using Finset.max'_mem (0 :: w).toFinset (by simp)
    have hmax : ∀ a ∈ 0 :: w, a ≤ H := fun a ha => Finset.le_max' _ _ (by simpa using ha)
    by_cases hH : H = 0
    · left
      apply eq_replicate_iff.mpr
      exact ⟨hlen, fun a ha => by have := hmax a ha; omega⟩
    · have hpos : 0 < H := by omega
      obtain ⟨u, v, he, hu⟩ := first_split H w (by simpa [hH] using hmem)
      have hmaxu : ∀ a ∈ u ++ H :: v, a ≤ H := by
        intro a ha
        exact hmax a (by simp [he, ha])
      have havu : Avoid false (0 :: (u ++ H :: v)) := by simpa only [he] using hav
      obtain ⟨hpre, humax, hvmax, hv, hcross⟩ := peak_shape false H u v hpos hmaxu havu
      let p := (0 :: u).filter (· != 0)
      let q := v.reverse.filter (· != 0)
      let z := (0 :: u).count 0
      let t := v.reverse.count 0
      let N := (0 :: u).length
      let s := p ++ q ++ [H]
      have hpartpre : 0 :: u = replicate z 0 ++ p := zero_partition _ hpre
      have hvorder : v.reverse.Pairwise (· ≤ ·) :=
        (tailRel_reverse false v hv).imp (fun h => h.1)
      have hpartv : v = q.reverse ++ replicate t 0 := by
        have h := congrArg List.reverse (zero_partition v.reverse hvorder)
        simpa only [reverse_reverse, reverse_append, reverse_replicate] using h
      have hnp : NoRep (0 :: u) :=
        (noRep_of_avoid false (u ++ H :: v) havu).sublist
          (sublist_append_left (0 :: u) (H :: v))
      have hnv : NoRep v :=
        (noRep_of_avoid false (u ++ H :: v) havu).sublist
          (((Sublist.refl v).cons H).trans (sublist_append_right (0 :: u) (H :: v)))
      have hporder : p.Pairwise (· < ·) := strict_sorted p (hpre.filter _)
        (positive_nodup _ hnp)
      have hqorder : q.Pairwise (· < ·) := strict_sorted q (hvorder.filter _)
        (positive_nodup _ (noRep_perm v v.reverse (reverse_perm v).symm hnv))
      have hpmem (a : ℕ) (ha : a ∈ p) : 0 < a ∧ a ∈ u := by
        have h := mem_filter.mp ha
        simp only [bne_iff_ne, ne_eq] at h
        rcases mem_cons.mp h.1 with rfl | hmem
        · simp at h
        · exact ⟨by omega, hmem⟩
      have hqmem (a : ℕ) (ha : a ∈ q) : 0 < a ∧ a ∈ v := by
        have h := mem_filter.mp ha
        simp only [bne_iff_ne, ne_eq, mem_reverse] at h
        exact ⟨by omega, h.1⟩
      have hsorder : s.Pairwise (· < ·) := by
        simp only [s, pairwise_append, pairwise_singleton]
        refine ⟨⟨hporder, hqorder, ?_⟩, trivial, ?_⟩
        · intro a ha b hb
          rcases hcross a (hpmem a ha).2 b (hqmem b hb).2 with heq | hlt
          · have := (hpmem a ha).1; omega
          · exact hlt
        · intro a ha b hb
          have hb : b = H := by simpa using hb
          subst b
          rcases mem_append.mp ha with ha | ha
          · exact humax a (hpmem a ha).2
          · exact hvmax a (hqmem a ha).2
      have hpeak : H ≤ N := by
        have hw' : IsWeakAscentSeq ((0 :: u) ++ H :: v) := by
          simpa only [he, cons_append] using hweak
        have h := hw'.2 (0 :: u).length (by simp)
        dsimp [N] at ⊢
        rw [getElem_append_right (le_refl (0 :: u).length),
          take_append_of_le_length (le_refl (0 :: u).length)] at h
        simp only [Nat.sub_self, getElem_cons_zero, take_length] at h
        rw [wasc_sorted (0 :: u) hpre] at h
        simp only [length_cons] at h ⊢
        omega
      have hz : 0 < z := by simp [z]
      have hN : N = z + p.length := by
        have := congrArg List.length hpartpre
        simpa only [length_append, length_replicate, N] using this
      have hlength : n = N + 1 + q.length + t := by
        have h := hlen
        rw [he, hpartv] at h
        simp only [length_cons, length_append, length_reverse, length_replicate] at h
        dsimp [N]
        omega
      have hpt : p = [] ∨ t = 0 := by
        by_cases hp : p = []
        · exact Or.inl hp
        · right
          obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil p hp
          have hn0 : 0 ∉ v := by
            intro h0
            have h := hcross a (hpmem a ha).2 0 h0
            have := (hpmem a ha).1
            omega
          simpa only [t, count_reverse] using count_eq_zero_of_not_mem hn0
      have hslen : s.length = p.length + q.length + 1 := by simp [s]; omega
      have hj : N + s.length - n = p.length := by
        rcases hpt with hp | ht
        · simp only [hp, length_nil] at hN hslen ⊢
          omega
        · omega
      right
      refine ⟨N, s, ⟨by omega, by omega, by simp [s], hsorder, ?_⟩, ?_⟩
      · intro a ha
        simp only [s, mem_append, mem_singleton] at ha
        rcases ha with (ha | ha) | rfl
        · exact ⟨(hpmem a ha).1, (humax a (hpmem a ha).2).le.trans hpeak⟩
        · exact ⟨(hqmem a ha).1, (hvmax a (hqmem a ha).2).le.trans hpeak⟩
        · exact ⟨hpos, hpeak⟩
      · have hzz : N - p.length = z := by omega
        have htt : n - N - s.length = t := by omega
        rw [he]
        change (0 :: u) ++ H :: v = render n N s
        rw [hpartpre, hpartv]
        unfold render
        rw [hj]
        dsimp only
        rw [hzz, htt]
        simp [s, append_assoc]


private theorem sorted_bound (H : ℕ) (p : List ℕ) (hp : p.Pairwise (· < ·))
    (hH : ∀ a ∈ p, a < H) (i : ℕ) (hi : i < p.length) :
    p[i] + (p.length - i) ≤ H := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a p ih =>
    obtain ⟨ha, ht⟩ := pairwise_cons.mp hp
    have htail : ∀ b ∈ p, b < H := fun b hb => hH b (by simp [hb])
    cases i with
    | zero =>
      cases p with
      | nil =>
        have h := hH a (by simp)
        simp only [getElem_cons_zero, length_cons, length_nil]
        omega
      | cons b p =>
        have hab := ha b (by simp)
        have h := ih ht htail 0 (by simp)
        simp only [getElem_cons_zero, length_cons] at h ⊢
        omega
    | succ i =>
      have h := ih ht htail i (by simp only [length_cons] at hi; omega)
      simpa only [getElem_cons_succ, length_cons, Nat.add_sub_add_right] using h

private theorem weak_shape (z H : ℕ) (p v : List ℕ) (hz : 0 < z)
    (hp : p.Pairwise (· < ·)) (hpH : ∀ a ∈ p, a < H)
    (hH : H ≤ z + p.length) (hv : ∀ a ∈ v, a ≤ H) :
    IsWeakAscentSeq ((replicate z 0 ++ p) ++ H :: v) := by
  let u := replicate z 0 ++ p
  have hupos : 0 < u.length := by simp [u]; omega
  have huorder : u.Pairwise (· ≤ ·) := by
    apply pairwise_append.mpr
    refine ⟨by simp, hp.imp (fun h => h.le), ?_⟩
    intro a ha b hb
    have ha0 : a = 0 := eq_of_mem_replicate ha
    omega
  constructor
  · intro h
    cases z with
    | zero => omega
    | succ z => simp [replicate_succ]
  · intro i hi
    change i < (u ++ H :: v).length at hi
    change (u ++ H :: v)[i] ≤ wordWeakAscents ((u ++ H :: v).take i) + 1
    by_cases hiu : i < u.length
    · rw [getElem_append_left hiu, take_append_of_le_length hiu.le]
      by_cases hiz : i < z
      · dsimp only [u]
        have hi0 : i < (replicate z 0).length := by simpa using hiz
        rw [getElem_append_left hi0]
        simp only [getElem_replicate]
        omega
      · have hle : z ≤ i := by omega
        have hip : i - z < p.length := by
          simp only [u, length_append, length_replicate] at hiu
          omega
        have hbound := sorted_bound H p hp hpH (i - z) hip
        have hvalue : u[i] ≤ i := by
          dsimp [u]
          rw [getElem_append_right (by simpa using hle)]
          simp only [length_replicate] at *
          omega
        have hwas := wasc_sorted (u.take i) (huorder.sublist (take_sublist i u))
        have hlen : (u.take i).length = i := length_take_of_le hiu.le
        rw [hwas, hlen]
        omega
    · have hle : u.length ≤ i := by omega
      have hvalue : (u ++ H :: v)[i] ≤ H := by
        rw [getElem_append_right hle]
        have hmem := getElem_mem (l := H :: v) (n := i - u.length) (by
          simp only [length_cons]
          simp only [length_append, length_cons] at hi
          omega)
        rcases mem_cons.mp hmem with he | he
        · omega
        · exact hv _ he
      have hmon := wasc_mono (u ++ H :: v) u.length i hle
      simp only [take_append_of_le_length (le_refl u.length), take_length] at hmon
      rw [wasc_sorted u huorder] at hmon
      have hn : H ≤ u.length := by simpa only [u, length_append, length_replicate] using hH
      omega

private theorem good_length (n N : ℕ) (s : List ℕ) (hs : Good n N s) : s.length ≤ N := by
  have hsub : s.toFinset ⊆ Finset.Icc 1 N := by
    intro a ha
    have h := hs.2.2.2.2 a (by simpa using ha)
    simp only [Finset.mem_Icc]
    omega
  have h := Finset.card_le_card hsub
  simpa only [List.toFinset_card_of_nodup hs.2.2.2.1.nodup, Nat.card_Icc,
    Nat.add_sub_cancel] using h

private theorem render_properties (n N : ℕ) (s : List ℕ) (hs : Good n N s) :
    render n N s ∈ weakAscentAvoiders (patterns false) n ∧
      (render n N s).toFinset.erase 0 = s.toFinset ∧
      (render n N s).idxOf (s.toFinset.sup id) = N := by
  obtain ⟨hNpos, hN, hsne, hsorder, hsmem⟩ := hs
  have hlen := good_length n N s ⟨hNpos, hN, hsne, hsorder, hsmem⟩
  let j := N + s.length - n
  let z := N - j
  let t := n - N - s.length
  let p := s.take j
  have hj : j < s.length := by dsimp [j]; have := List.length_pos_iff.mpr hsne; omega
  have hz : 0 < z := by dsimp [z, j]; omega
  have hp_len : p.length = j := length_take_of_le hj.le
  have hdropne : (s.drop j).reverse ≠ [] := by
    intro heq
    have h := congrArg List.length heq
    simp only [length_reverse, length_drop, length_nil] at h
    omega
  obtain ⟨H, v, hrev⟩ := List.exists_cons_of_ne_nil hdropne
  have hdrop : s.drop j = v.reverse ++ [H] := by
    simpa only [reverse_reverse, reverse_cons] using congrArg List.reverse hrev
  have he : s = p ++ (v.reverse ++ [H]) := by
    rw [← take_append_drop j s, hdrop]
  have hprefix := (pairwise_append.mp (he ▸ hsorder)).1
  have htail := (pairwise_append.mp (he ▸ hsorder)).2.1
  have hcross := (pairwise_append.mp (he ▸ hsorder)).2.2
  have hpH : ∀ a ∈ p, a < H := fun a ha => hcross a ha H (by simp)
  have hvH : ∀ a ∈ v, a < H := by
    intro a ha
    exact (pairwise_append.mp htail).2.2 a (by simpa using ha) H (by simp)
  have hHmem : H ∈ s := by simp [he]
  have hHpos := (hsmem H hHmem).1
  have hHbound := (hsmem H hHmem).2
  have hform : render n N s = (replicate z 0 ++ p) ++ H :: (v ++ replicate t 0) := by
    simp only [render]
    change replicate z 0 ++ p ++ (s.drop j).reverse ++ replicate t 0 = _
    rw [hrev]
    simp only [cons_append, append_assoc]
  have hperm : render n N s ~ (replicate z 0 ++ s) ++ replicate t 0 := by
    have hm : p ++ (s.drop j).reverse ~ s :=
      ((Perm.refl p).append (reverse_perm _)).trans (by rw [take_append_drop])
    simpa only [render, j, z, t, p, append_assoc] using
      (((Perm.refl (replicate z 0)).append hm).append (Perm.refl (replicate t 0)))
  have hncanonical : NoRep ((replicate z 0 ++ s) ++ replicate t 0) := by
    have hsnr : NoRep s := hsorder.imp (fun hab heq => False.elim (by omega))
    apply pairwise_append.mpr
    refine ⟨pairwise_append.mpr ⟨by simp, hsnr, ?_⟩, by simp, ?_⟩
    · intro a ha b hb hab
      exact eq_of_mem_replicate ha
    · intro a ha b hb hab
      exact hab.trans (eq_of_mem_replicate hb)
  have hn : NoRep (render n N s) := noRep_perm _ _ hperm.symm hncanonical
  have hweak : IsWeakAscentSeq (render n N s) := by
    rw [hform]
    apply weak_shape z H p (v ++ replicate t 0) hz hprefix hpH
    · simp only [z, hp_len]
      omega
    · intro a ha
      rcases mem_append.mp ha with ha | ha
      · exact (hvH a ha).le
      · have := eq_of_mem_replicate ha; omega
  have havoid : Avoid false (render n N s) := by
    rw [hform] at hn ⊢
    apply avoid_shape false H (replicate z 0 ++ p) (v ++ replicate t 0) hn
    · apply pairwise_append.mpr
      refine ⟨by simp, hprefix.imp (fun h => h.le), ?_⟩
      intro a ha b hb
      have := eq_of_mem_replicate ha
      omega
    · intro a ha
      rcases mem_append.mp ha with ha | ha
      · have := eq_of_mem_replicate ha; omega
      · exact hpH a ha
    · intro a ha
      rcases mem_append.mp ha with ha | ha
      · exact hvH a ha
      · have := eq_of_mem_replicate ha; omega
    · apply pairwise_append.mpr
      refine ⟨?_, by simp [TailRel], ?_⟩
      · have hvorder := (pairwise_append.mp htail).1.reverse
        have hvdesc : v.Pairwise (fun a b => b < a) := by simpa using hvorder
        exact hvdesc.imp (fun {a b} h => by
          change b ≤ a ∧ (a = b → a = 0)
          exact ⟨h.le, by intro heq; omega⟩)
      · intro a ha b hb
        have hb0 := eq_of_mem_replicate hb
        simp [TailRel, hb0]
    · intro a ha b hb
      rcases mem_append.mp ha with ha | ha
      · exact Or.inl (eq_of_mem_replicate ha)
      · rcases mem_append.mp hb with hb | hb
        · exact Or.inr (hcross a ha b (by simp [hb]))
        · have hbt : t ≠ 0 ∧ b = 0 := by simpa only [mem_replicate] using hb
          have ht := hbt.1
          have hj0 : j = 0 := by dsimp [t] at ht; dsimp [j]; omega
          simp [p, hj0] at ha
  have hlength : (render n N s).length = n := by
    simp only [render, length_append, length_replicate, length_take, length_reverse,
      length_drop]
    dsimp [j, z, t] at *
    omega
  have hpositive : (render n N s).toFinset.erase 0 = s.toFinset := by
    ext a
    simp only [Finset.mem_erase, mem_toFinset]
    rw [hperm.mem_iff]
    simp only [mem_append, mem_replicate]
    have hs0 : a ∈ s → a ≠ 0 := fun ha => Nat.ne_of_gt (hsmem a ha).1
    grind
  have hsup : s.toFinset.sup id = H := by
    apply le_antisymm
    · apply Finset.sup_le
      intro a ha
      have ha : a ∈ s := by simpa using ha
      rw [he] at ha
      simp only [mem_append, mem_reverse, mem_singleton] at ha
      rcases ha with ha | ha | rfl
      · exact (hpH a ha).le
      · exact (hvH a ha).le
      · rfl
    · exact Finset.le_sup (f := id) (by simpa using hHmem)
  have hidx : (render n N s).idxOf (s.toFinset.sup id) = N := by
    rw [hform, hsup, idxOf_append]
    have hnpre : H ∉ replicate z 0 ++ p := by
      simp only [mem_append, mem_replicate]
      have hn : H ∉ p := fun ha => Nat.lt_irrefl H (hpH H ha)
      simp [hn, Nat.ne_of_gt hHpos]
    rw [ite_eq_right hnpre]
    simp only [idxOf_cons_self, Nat.zero_add, length_append, length_replicate, hp_len, z]
    omega
  exact ⟨⟨hlength, hweak, (avoid_iff false _).mpr havoid⟩, hpositive, hidx⟩

private def codes (n : ℕ) : Finset (Σ _ : ℕ, Finset ℕ) :=
  (Finset.range n).sigma (fun N => (Finset.Icc 1 N).powerset.erase ∅)

private def codeWord (n : ℕ) (e : Σ _ : ℕ, Finset ℕ) : List ℕ :=
  render n e.1 (e.2.sort (· ≤ ·))

private theorem code_good (n : ℕ) (e : Σ _ : ℕ, Finset ℕ) (he : e ∈ codes n) :
    Good n e.1 (e.2.sort (· ≤ ·)) := by
  obtain ⟨hN, hS⟩ := Finset.mem_sigma.mp he
  obtain ⟨hSne, hSp⟩ := Finset.mem_erase.mp hS
  have hsub := Finset.mem_powerset.mp hSp
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
  have hNa := Finset.mem_Icc.mp (hsub ha)
  refine ⟨by omega, Finset.mem_range.mp hN, ?_,
    strict_sorted _ (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _), ?_⟩
  · intro hnil
    have h := congrArg List.toFinset hnil
    simp only [Finset.sort_toFinset, toFinset_nil] at h
    exact hSne h
  · intro a ha
    have h := Finset.mem_Icc.mp (hsub (by simpa using ha))
    omega

private theorem code_properties (n : ℕ) (e : Σ _ : ℕ, Finset ℕ) (he : e ∈ codes n) :
    codeWord n e ∈ weakAscentAvoiders (patterns false) n ∧
      (codeWord n e).toFinset.erase 0 = e.2 ∧
      (codeWord n e).idxOf (e.2.sup id) = e.1 := by
  simpa only [codeWord, Finset.sort_toFinset] using
    render_properties n e.1 (e.2.sort (· ≤ ·)) (code_good n e he)

private theorem codeWord_injective (n : ℕ) : Set.InjOn (codeWord n) (codes n) := by
  intro e he f hf hef
  obtain ⟨_, hSe, hNe⟩ := code_properties n e he
  obtain ⟨_, hSf, hNf⟩ := code_properties n f hf
  have hS : e.2 = f.2 := by rw [← hSe, ← hSf, hef]
  have hN : e.1 = f.1 := by rw [← hNe, ← hNf, hef, hS]
  exact Sigma.ext hN (by cases e; cases f; simp_all)

private theorem zero_word (n : ℕ) : replicate n 0 ∈ weakAscentAvoiders (patterns false) n := by
  refine ⟨by simp, by simp [IsWeakAscentSeq], ?_⟩
  apply (avoid_iff false _).mpr
  exact avoid_zero false _ (fun a ha => eq_of_mem_replicate ha)

private theorem zero_not_code (n : ℕ) : replicate n 0 ∉ (codes n).image (codeWord n) := by
  rintro hz
  obtain ⟨e, he, hword⟩ := Finset.mem_image.mp hz
  obtain ⟨_, hS, _⟩ := code_properties n e he
  have hSne := (Finset.mem_erase.mp (Finset.mem_sigma.mp he).2).1
  apply hSne
  rw [← hS, hword]
  ext a
  simp only [Finset.mem_erase, mem_toFinset, mem_replicate]
  grind

private def words (n : ℕ) : Finset (List ℕ) :=
  insert (replicate n 0) ((codes n).image (codeWord n))

private theorem avoiders_eq_words (n : ℕ) :
    weakAscentAvoiders (patterns false) n = (words n : Set (List ℕ)) := by
  ext w
  constructor
  · intro hw
    obtain he | ⟨N, s, hs, hword⟩ := normal_encoding n w hw
    · simp [words, he]
    · have hsort : s.toFinset.sort (· ≤ ·) = s :=
        (List.toFinset_sort (· ≤ ·) hs.2.2.2.1.nodup).mpr
          (hs.2.2.2.1.imp (fun h => h.le))
      have he : (⟨N, s.toFinset⟩ : Σ _ : ℕ, Finset ℕ) ∈ codes n := by
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_range.mpr hs.2.1, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
        · intro hnil
          have h : s = [] := by
            change s.toFinset = ∅ at hnil
            rw [hnil] at hsort
            simpa only [Finset.sort_empty] using hsort.symm
          exact hs.2.2.1 h
        · apply Finset.mem_powerset.mpr
          intro a ha
          have h := hs.2.2.2.2 a (by simpa using ha)
          simp only [Finset.mem_Icc]
          omega
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_image.mpr
      exact ⟨⟨N, s.toFinset⟩, he, by simpa only [codeWord, hsort] using hword.symm⟩
  · intro hw
    obtain rfl | hw := Finset.mem_insert.mp hw
    · exact zero_word n
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
      exact (code_properties n e he).1

private theorem codes_card (n : ℕ) : (codes n).card = ∑ N ∈ Finset.range n, (2 ^ N - 1) := by
  rw [codes, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro N hN
  rw [Finset.card_erase_of_mem (by simp)]
  simp only [Finset.card_powerset, Nat.card_Icc, Nat.add_sub_cancel]

private theorem powerset_sum (n : ℕ) :
    1 + (∑ N ∈ Finset.range n, (2 ^ N - 1)) + n = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hp : 0 < 2 ^ n := pow_pos (by decide) n
    omega

private theorem count_add_length (n : ℕ) :
    (weakAscentAvoiders (patterns false) n).ncard + n = 2 ^ n := by
  rw [avoiders_eq_words]
  simp only [Set.ncard_coe_finset]
  rw [words, Finset.card_insert_of_notMem (zero_not_code n),
    Finset.card_image_of_injOn (codeWord_injective n), codes_card]
  have h := powerset_sum n
  omega

private theorem count_int (n : ℕ) :
    ((weakAscentAvoiders (patterns false) n).ncard : ℤ) = 2 ^ n - (n : ℤ) := by
  have h := count_add_length n
  have hc : ((weakAscentAvoiders (patterns false) n).ncard : ℤ) + (n : ℤ) = 2 ^ n := by
    exact_mod_cast h
  omega

private theorem series_identity (a : ℕ → ℤ) (hzero : a 0 = 0)
    (hpositive : ∀ n : ℕ, 0 < n → a n = 2 ^ n - (n : ℤ)) :
    PowerSeries.mk a * ((1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2) =
      PowerSeries.X * (2 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1) := by
  let F := PowerSeries.mk a
  have expand_left : F * ((1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2) =
      F - PowerSeries.C (4 : ℤ) * (PowerSeries.X ^ 1 * F) +
        PowerSeries.C (5 : ℤ) * (PowerSeries.X ^ 2 * F) -
        PowerSeries.C (2 : ℤ) * (PowerSeries.X ^ 3 * F) := by
    simp only [map_ofNat]
    ring
  have expand_right : (PowerSeries.X : PowerSeries ℤ) *
      (2 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1) =
      PowerSeries.X ^ 1 - PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 +
        PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 3 := by
    simp only [map_ofNat]
    ring
  change F * _ = _
  rw [expand_left, expand_right]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, F, PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | _ | n
  · simp [hzero]
  · norm_num [hzero, hpositive]
  · norm_num [hzero, hpositive]
  · norm_num [hzero, hpositive]
  · have h1 : n + 1 + 1 + 1 + 1 - 1 = n + 3 := by omega
    have h2 : n + 1 + 1 + 1 + 1 - 2 = n + 2 := by omega
    have h3 : n + 1 + 1 + 1 + 1 - 3 = n + 1 := by omega
    simp only [h1, h2, h3]
    simp [hpositive, pow_succ, Nat.cast_add, Nat.cast_one]
    ring

end weakAscent_wilf_class93

@[expose] public section

/-- **Weak ascent Wilf equivalence and generating function, class 93.** Write $\mathrm{WA}_n(P)$
for the set of weak ascent sequences of length $n$ avoiding every pattern in $P$, with patterns
written as words (for example $011$). The pattern sets $P = \{011, 102, 120, 201\}$ and
$\{011, 102, 120, 210\}$ are WA-Wilf equivalent, that is,
$|\mathrm{WA}_n(P)| = |\mathrm{WA}_n(\{011, 102, 120, 210\})|$ for every $n \ge 0$. Moreover, the
formal power series $F(x) = \sum_{n \ge 1} |\mathrm{WA}_n(P)| \, x^n$ in $\mathbb{Z}[[x]]$
(without the $n = 0$ term) satisfies $F(x) \, (1 - 2x)(1 - x)^2 = x(2x^2 - 2x + 1)$, that is,
$F(x) = \frac{x(2x^2 - 2x + 1)}{(1 - 2x)(1 - x)^2}$.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 7 (`integers-2025-A80-thm-7`). -/
public theorem weakAscent_wilf_class93 :
    (∀ n : ℕ, (weakAscentAvoiders {[0, 1, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]} n).ncard =
      (weakAscentAvoiders {[0, 1, 1], [1, 0, 2], [1, 2, 0], [2, 1, 0]} n).ncard) ∧
    PowerSeries.mk (fun n : ℕ => if n = 0 then (0 : ℤ) else
        ((weakAscentAvoiders {[0, 1, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]} n).ncard : ℤ)) *
        ((1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2) =
      PowerSeries.X * (2 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1) := by
  constructor
  · intro n
    simpa only [weakAscent_wilf_class93.patterns] using weakAscent_wilf_class93.card_eq n
  · apply weakAscent_wilf_class93.series_identity
    · rfl
    · intro n hn
      simp only [ite_eq_right (Nat.ne_of_gt hn)]
      simpa only [weakAscent_wilf_class93.patterns] using weakAscent_wilf_class93.count_int n

end

end MetaMathlibExt
