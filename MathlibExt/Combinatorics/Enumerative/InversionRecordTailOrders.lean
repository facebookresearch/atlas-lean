/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
import all MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf201210
import all MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000102120FiveClass
import Mathlib.Data.List.Sort

/-! # Reordering record blocks of inversion sequences avoiding five patterns -/

namespace MetaMathlibExt
namespace RecordTailOrder

open invSeq_wilf_010_100_101_120_201_210

private inductive OrderMode where
  | decreasing | front | increasing
  deriving DecidableEq

private def forbidden : OrderMode → Set (Fin 3 → ℕ)
  | .decreasing => {![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 2, 0], ![2, 0, 1]}
  | .front => {![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 2, 0], ![2, 1, 0]}
  | .increasing => {![0, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}

-- A record a heads its block. In the middle order, copies of the record come
-- first but all smaller entries come in increasing order.
private def key : OrderMode → ℕ → ℕ → ℕ
  | .decreasing, a, x => a - x
  | .front, a, x => if x = a then 0 else x + 1
  | .increasing, _, x => x

private def Rule (k : OrderMode) (a x y : ℕ) : Prop :=
  (a < x → a < y) ∧ (x ≤ a → y ≤ a → key k a x ≤ key k a y)

private def Legal (k : OrderMode) (a x y : ℕ) : Prop := (a = x → x ≠ y) ∧ Rule k a x y

private lemma legal_iff (k : OrderMode) (a x y : ℕ) :
    Legal k a x y ↔ ∀ p ∈ forbidden k, ¬ SameOrder a x y p := by
  change Legal k a x y ↔ ∀ p ∈ forbidden k, ¬ InvSeqPatternSameOrder a x y p
  have h010 : InvSeqPatternSameOrder a x y ![0, 1, 0] ↔ a = y ∧ a < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  cases k <;> simp only [Legal, Rule, forbidden, key, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, sameOrder000, h010, sameOrder101, sameOrder110, sameOrder120,
    sameOrder201, sameOrder210] <;> first | omega | split_ifs <;> omega

private lemma legal_word (k : OrderMode) (l : List ℕ) : l.Triplewise (Legal k) ↔
    (∀ x, l.count x ≤ 2) ∧ l.Triplewise (Rule k) := by
  rw [← no_triple_iff_count]
  simp only [List.triplewise_iff_getElem, Legal]; grind

private def orderTail (k : OrderMode) (a : ℕ) (t : List ℕ) : List ℕ :=
  t.mergeSort fun x y ↦ decide (key k a x ≤ key k a y)

private lemma tail_perm (k : OrderMode) (a : ℕ) (t : List ℕ) : (orderTail k a t).Perm t :=
  List.mergeSort_perm ..

private lemma tail_order (k : OrderMode) (a : ℕ) (t : List ℕ) :
    (orderTail k a t).Pairwise (fun x y ↦ key k a x ≤ key k a y) := by
  apply (List.pairwise_mergeSort (le := fun x y ↦ decide (key k a x ≤ key k a y)) ?_ ?_ t).imp
    (fun h ↦ of_decide_eq_true h)
  · intro x y z; simp only [decide_eq_true_eq]; exact le_trans
  · intro x y; simp [le_total]

private lemma undo_tail (k j : OrderMode) (a : ℕ) (t : List ℕ) (ht : ∀ x ∈ t, x ≤ a)
    (ho : t.Pairwise (fun x y ↦ key k a x ≤ key k a y)) : orderTail k a (orderTail j a t) = t := by
  have hp := (tail_perm k a (orderTail j a t)).trans (tail_perm j a t)
  apply List.Perm.eq_of_pairwise _ (tail_order ..) ho hp
  intro x y hx hy hxy hyx
  have h₁ := ht x (hp.mem_iff.mp hx); have h₂ := ht y hy
  cases k <;> simp only [key] at hxy hyx <;> first | omega | split_ifs at * <;> omega

private lemma block_valid (k : OrderMode) (a : ℕ) (t : List ℕ) (ht : ∀ x ∈ t, x ≤ a)
    (ho : t.Pairwise (fun x y ↦ key k a x ≤ key k a y)) : (a :: t).Triplewise (Rule k) := by
  refine List.Triplewise.cons (ho.imp_of_mem ?_) ?_
  · intro x y hx hy hxy; exact ⟨fun h ↦ False.elim ((ht x hx).not_gt h), fun _ _ ↦ hxy⟩
  rw [List.triplewise_iff_getElem]; intro i j s hij hjs hs
  have hi : i < t.length := by omega
  have hj : j < t.length := by omega
  have x := ht _ (List.getElem_mem hi); have y := ht _ (List.getElem_mem hj)
  have z := ht _ (List.getElem_mem hs)
  have xy := List.pairwise_iff_getElem.mp ho i j hi hj hij
  have yz := List.pairwise_iff_getElem.mp ho j s hj hs hjs
  cases k <;> simp only [Rule, key] at * <;> first | omega | split_ifs at * <;> omega

private lemma join_blocks {k : OrderMode} {t w : List ℕ} (ht : t.Triplewise (Rule k))
    (hw : w.Triplewise (Rule k)) (sep : ∀ x ∈ t, ∀ y ∈ w, x < y) :
    (t ++ w).Triplewise (Rule k) := by
  refine List.triplewise_append.mpr ⟨ht, hw, ?_, ?_⟩
  · intro x hx; apply List.pairwise_of_forall_mem_list; intro y hy z hz
    exact ⟨fun _ ↦ sep _ hx _ hz, fun h ↦ False.elim ((sep _ hx _ hy).not_ge h)⟩
  · intro z hz; apply List.pairwise_of_forall_mem_list; intro x hx y _
    exact ⟨fun _ ↦ sep _ hx _ hz, fun _ h ↦ False.elim ((sep _ hx _ hz).not_ge h)⟩

-- Keep each record in place and reorder precisely the entries before the next record.
private def normalize (k : OrderMode) : List ℕ → List ℕ
  | [] => []
  | a :: r => a :: (orderTail k a (r.takeWhile (· ≤ a)) ++ normalize k (r.dropWhile (· ≤ a)))
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le ..)

private lemma normalized_block (k : OrderMode) (a : ℕ) (t w : List ℕ) (ht : ∀ x ∈ t, x ≤ a)
    (hw : ∀ x ∈ w, a < x) :
    normalize k (a :: (t ++ w)) = (a :: orderTail k a t) ++ normalize k w := by
  have h (x) (hx : x ∈ t) : decide (x ≤ a) = true := decide_eq_true (ht x hx)
  rw [normalize, List.takeWhile_append_of_pos h, List.dropWhile_append_of_pos h]
  cases w with
  | nil => simp
  | cons x w => simp [(hw x (by simp)).not_ge]

private lemma transform {k : OrderMode} (j : OrderMode) {m : ℕ} {l : List ℕ}
    (h : l.Triplewise (Rule k)) (bound : Bounded m l) :
    (normalize j l).Perm l ∧ (normalize j l).Triplewise (Rule j) ∧
      Bounded m (normalize j l) ∧ normalize k (normalize j l) = l := by
  cases l with
  | nil => simp [normalize, bound]
  | cons a r =>
    have head := (List.triplewise_cons.mp h).1
    obtain ⟨t, w, rfl, ht, hw⟩ := split_prefix (P := (· ≤ a))
      (head.imp (fun hh hn ↦ not_le_of_gt (hh.1 (lt_of_not_ge hn))))
    have above (x) (hx : x ∈ w) := lt_of_not_ge (hw x hx)
    have ord : t.Pairwise (fun x y ↦ key k a x ≤ key k a y) :=
      (List.pairwise_append.mp head).1.imp_of_mem (fun {x y} hx hy hr ↦ hr.2 (ht x hx) (ht y hy))
    have blocks : ((a :: t) ++ w).Triplewise (Rule k) := h
    have bounds : Bounded m ((a :: t) ++ w) := bound
    obtain ⟨perm, legal, tailBound, inv⟩ := transform j (List.triplewise_append.mp blocks).2.1
      (bounded_append.mp bounds).2
    let v := orderTail j a t
    have hp : v.Perm t := tail_perm j a t
    have hv (x) (hx : x ∈ v) : x ≤ a := ht x (hp.mem_iff.mp hx)
    have hall (x) (hx : x ∈ a :: v) : x ≤ a := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact hv _ hx
    have hw' (x) (hx : x ∈ normalize j w) : a < x := above _ (perm.mem_iff.mp hx)
    rw [normalized_block _ _ _ _ ht above]
    refine ⟨(hp.cons a).append perm, join_blocks (block_valid _ _ _ hv (tail_order ..)) legal
      (fun x hx y hy ↦ (hall x hx).trans_lt (hw' y hy)), bounded_append.mpr ⟨?_, ?_⟩, ?_⟩
    · have ha : a ≤ m := by simpa using bound 0 (by simp)
      intro i hi; exact (hall _ (List.getElem_mem hi)).trans (by omega)
    · change Bounded (m + (a :: v).length) _
      simpa only [List.length_cons, hp.length_eq] using tailBound
    · change normalize k (a :: (v ++ normalize j w)) = _
      rw [normalized_block _ _ _ _ hv hw', inv,
        show orderTail k a v = t from undo_tail k j a t ht ord]
      rfl
termination_by l.length
decreasing_by simp_all

private def mapWord {k : OrderMode} (j : OrderMode) {n : ℕ} (x : Words (Legal k) n) :
    Words (Legal j) n := by
  obtain ⟨count, triples⟩ := (legal_word ..).mp x.property.1
  obtain ⟨perm, ok, bound, _⟩ := transform j triples x.property.2.1
  exact ⟨normalize j x.val, (legal_word ..).mpr ⟨fun a ↦ perm.count_eq a ▸ count a, ok⟩,
    bound, perm.length_eq.trans x.property.2.2⟩

private def wordEquiv (k j : OrderMode) (n : ℕ) : Words (Legal k) n ≃ Words (Legal j) n where
  toFun := mapWord j
  invFun := mapWord k
  left_inv x := Subtype.ext (transform j ((legal_word ..).mp x.property.1).2 x.property.2.1).2.2.2
  right_inv x := Subtype.ext (transform k ((legal_word ..).mp x.property.1).2 x.property.2.1).2.2.2

private theorem same_count (k j : OrderMode) :
    invSeqAvoidCount (forbidden k) = invSeqAvoidCount (forbidden j) := by
  funext n
  exact Nat.card_congr ((listEquiv (legal_iff k) n).trans
    ((wordEquiv k j n).trans (listEquiv (legal_iff j) n).symm))

end RecordTailOrder

/-- **Three I-Wilf-equivalent sets of five patterns containing $000$, $010$ and $120$.** Write
length-3 patterns as digit strings ($101$ is the pattern $(1, 0, 1)$) and let $|I_n(B)|$ be the
number of inversion sequences of length $n$ that avoid every pattern in the set $B$. For
$B_1 = \{000, 010, 101, 120, 201\}$, $B_2 = \{000, 010, 101, 120, 210\}$ and
$B_3 = \{000, 010, 110, 120, 210\}$, and for every $n \ge 0$,
$|I_n(B_1)| = |I_n(B_2)| = |I_n(B_3)|$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 5 (`integers-2024-A76-thm-5`), [pp. 30–31](https://math.colgate.edu/~integers/y76/y76.pdf#page=30). -/
public theorem invSeq_wilf_000_010_120_five_class :
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) := by
  exact ⟨RecordTailOrder.same_count .decreasing .front,
    RecordTailOrder.same_count .front .increasing⟩

end MetaMathlibExt
