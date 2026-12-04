/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.GreedySetPacking
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.Sort

/-!
# The greedy allocation for single-minded bidders

Lehmann, O'Callaghan and Shoham, *Truth revelation in approximately efficient combinatorial
auctions*, J. ACM 49(5), 2002, Sections 5 and 7; Nisan, Roughgarden, Tardos and Vazirani (eds.),
*Algorithmic Game Theory*, 2007, Section 11.2, Figure 11.1.

A single-minded bidder `i` reports one requested bundle `req i : Finset G` of goods and one
scalar bid `bid i`, the value it claims for every bundle containing `req i`. The greedy
mechanism ranks the bidders by `bid i / √|req i|`, scans them in that order and accepts a bidder
exactly when its request is disjoint from every request accepted before it.

## Representation

* Bidders are the entries of a list `order : List ι`; position in `order` is the fixed tie
  priority, which does not depend on any report. For `n` bidders indexed by `Fin n`, take
  `order := List.finRange n`. A report change is `Function.update req i S` or
  `Function.update bid i b`, and the run without bidder `i` is the run on `order.erase i`.
* Values lie in any linearly ordered field `K`, so rational examples evaluate by `decide`.
  The square-root score is compared through `rankKey i = bid i * |bid i| / |req i|`, the
  sign-preserving square of `bid i / √|req i|`: for nonempty requests the two rankings agree
  (`rankKey_le_rankKey_iff_score`), and one comparison is a cross-multiplication of
  `b * |b|` by request sizes (`rankKey_le_rankKey_iff_mul`), exact for encoded rational bids.
* `scanOrder` is the stable insertion sort of `order` by `Outranks` (equal to
  `List.insertionSort`), so ties keep their order in `order` (`scanOrder_stable`).
  `scanFrom req used l` is the scan itself; `winners` runs it from the empty set of used goods
  on `scanOrder`.

## Relation to greedy set packing

`Cslib.Algorithms.Lean.Approximation.GreedySetPacking` runs the same scan on bids indexed by
`Fin n` in index order, with any ranking key (`greedyBy`). This file builds on it:

* `scanOrder_finRange`, `winners_finRange`: on `List.finRange n` the scan order is
  `greedyOrder (rankKey req bid)` and the winners are `greedyByList req (rankKey req bid)`, for
  signed bids and empty requests alike.
* `scanOrder_eq_map_greedyOrder`, `winners_eq_map_greedyByList`: for an arbitrary list of
  bidders, duplicates allowed, run the generic scan on the positions `k` and map its result back
  to bidders by `order.get`; position in `order` determines tie priority.
* `winners_finRange_toFinset_eq_greedyPacking`: for nonnegative bids `rankKey` is
  `sqrtDensityKey`, so the winners are `greedyPacking req bid`. For signed bids `sqrtDensityKey`
  ranks a negative bid like its absolute value (`greedyByList_sqrtDensityKey_eq_winners_abs`),
  while `rankKey` gives a negative bid on a nonempty request a negative key. Empty requests have
  key zero under both rules. The two rankings can give different winners on signed bids.
* `winners_pairwise_disjoint` and `blocker_outranks` are obtained from `foldl_acceptStep` and
  `greedyBy_charge`. The scan from a nonempty initial set of occupied goods
  (`scanFrom req used`, `scanFrom_append`, `mem_scanFrom_append_cons_iff`), the first blocking
  winner at a position of an unsorted list (`exists_blocker`, `firstBlocker_spec`) and the
  dependence on reports (`scanOrder_erase`, `winners_congr`, `winners_erase_update`) have no
  counterpart there.

## Main statements

* `winners_pairwise_disjoint`, `isFeasible_winners`: the winners' requests are disjoint.
* `scanFrom_append`, `mem_scanFrom_append_cons_iff`: an acceptance decision depends on the
  initial occupied set and the requests accepted before that position.
* `exists_blocker`, `firstBlocker_spec`: when the scan starts empty, a rejected bidder is
  blocked by an earlier winner in the executed scan, which ranks at least as high
  (`blocker_outranks`).
* `scanOrder_erase`: for distinct bidders, removing bidder `i` removes it from the scan order and
  leaves every other bidder in place, so the run without `i` agrees with the run with `i` before
  `i`'s position.
-/

@[expose] public section

namespace Cslib.GameTheory.SingleMinded

open Finset
open scoped List

variable {ι G K : Type*}

variable [Field K] [LinearOrder K]

/-! ### Ranking -/

/-- **Ranking key.** The key of bidder $i$ is $b_i |b_i| / |S_i|$, where $b_i$ is its bid and
$S_i$ its request. -/
def rankKey (req : ι → Finset G) (bid : ι → K) (i : ι) : K :=
  bid i * |bid i| / (req i).card

/-- Bidder `i` **outranks** bidder `j` when its ranking key is at least that of `j`. -/
def Outranks (req : ι → Finset G) (bid : ι → K) (i j : ι) : Prop :=
  rankKey req bid j ≤ rankKey req bid i

instance (req : ι → Finset G) (bid : ι → K) : DecidableRel (Outranks req bid) :=
  fun _ _ => inferInstanceAs (Decidable (_ ≤ _))

instance (req : ι → Finset G) (bid : ι → K) : Std.Total (Outranks req bid) :=
  ⟨fun _ _ => le_total _ _⟩

instance (req : ι → Finset G) (bid : ι → K) : IsTrans ι (Outranks req bid) :=
  ⟨fun _ _ _ h₁ h₂ => le_trans h₂ h₁⟩

instance (req : ι → Finset G) (bid : ι → K) : Std.Refl (Outranks req bid) :=
  ⟨fun _ => le_refl _⟩

theorem mul_abs_strictMono [IsStrictOrderedRing K] :
    StrictMono fun x : K => x * |x| := by
  intro x y hxy
  simp only
  rcases le_or_gt 0 x with hx | hx
  · have hy : 0 < y := lt_of_le_of_lt hx hxy
    rw [abs_of_nonneg hx, abs_of_pos hy]
    exact mul_self_lt_mul_self hx hxy
  · rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_neg hx, abs_of_nonneg hy]
      nlinarith [mul_self_nonneg y]
    · rw [abs_of_neg hx, abs_of_neg hy]
      nlinarith

/-- For nonempty requests, ranking keys compare by cross-multiplication with request sizes. -/
theorem rankKey_le_rankKey_iff_mul [IsStrictOrderedRing K] {req : ι → Finset G} {bid : ι → K}
    {i j : ι}
    (hi : (req i).Nonempty) (hj : (req j).Nonempty) :
    rankKey req bid i ≤ rankKey req bid j ↔
      bid i * |bid i| * (req j).card ≤ bid j * |bid j| * (req i).card := by
  have hi' : (0 : K) < (req i).card := by exact_mod_cast hi.card_pos
  have hj' : (0 : K) < (req j).card := by exact_mod_cast hj.card_pos
  unfold rankKey
  rw [div_le_div_iff₀ hi' hj']

/-- **LOS score.** The real score of bidder $i$ is $b_i / \sqrt{|S_i|}$. -/
noncomputable def score (req : ι → Finset G) (bid : ι → ℝ) (i : ι) : ℝ :=
  bid i / √((req i).card : ℝ)

theorem rankKey_eq_score_mul_abs (req : ι → Finset G) (bid : ι → ℝ) (i : ι) :
    rankKey req bid i = score req bid i * |score req bid i| := by
  unfold rankKey score
  have hs : (0 : ℝ) ≤ √((req i).card : ℝ) := Real.sqrt_nonneg _
  rw [abs_div, abs_of_nonneg hs, div_mul_div_comm, ← Real.sqrt_mul_self (Nat.cast_nonneg _),
    Real.sqrt_mul_self (Nat.cast_nonneg _)]
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _)]

/-- The ranking keys order bidders exactly as the LOS scores $b_i / \sqrt{|S_i|}$ do. -/
theorem rankKey_le_rankKey_iff_score (req : ι → Finset G) (bid : ι → ℝ) (i j : ι) :
    rankKey req bid i ≤ rankKey req bid j ↔ score req bid i ≤ score req bid j := by
  rw [rankKey_eq_score_mul_abs, rankKey_eq_score_mul_abs]
  exact mul_abs_strictMono.le_iff_le

/-- For a nonnegative bid the ranking key is $b_i^2 / |S_i|$. -/
theorem rankKey_of_nonneg [IsStrictOrderedRing K] {req : ι → Finset G} {bid : ι → K} {i : ι}
    (h : 0 ≤ bid i) :
    rankKey req bid i = bid i ^ 2 / (req i).card := by
  rw [rankKey, abs_of_nonneg h, sq]

/-! ### The scan -/

/-- **Ranked insertion.** Insert bidder `a` into a list just before the first entry that it
outranks, or at the end if it outranks none. -/
def rankInsert (req : ι → Finset G) (bid : ι → K) (a : ι) : List ι → List ι
  | [] => [a]
  | b :: l => if Outranks req bid a b then a :: b :: l else b :: rankInsert req bid a l

/-- **Scan order.** The empty list scans as itself, and `a :: l` scans as the scan order of `l`
with bidder `a` inserted by `rankInsert`. -/
def scanOrder (req : ι → Finset G) (bid : ι → K) : List ι → List ι
  | [] => []
  | a :: l => rankInsert req bid a (scanOrder req bid l)

theorem rankInsert_eq_orderedInsert (req : ι → Finset G) (bid : ι → K) (a : ι) (l : List ι) :
    rankInsert req bid a l = l.orderedInsert (Outranks req bid) a := by
  induction l with
  | nil => simp [rankInsert]
  | cons b l ih => simp [rankInsert, ih]

theorem scanOrder_eq_insertionSort (req : ι → Finset G) (bid : ι → K) (order : List ι) :
    scanOrder req bid order = order.insertionSort (Outranks req bid) := by
  induction order with
  | nil => simp [scanOrder]
  | cons a l ih => simp [scanOrder, ih, rankInsert_eq_orderedInsert]

theorem scanOrder_perm (req : ι → Finset G) (bid : ι → K) (order : List ι) :
    (scanOrder req bid order).Perm order := by
  rw [scanOrder_eq_insertionSort]
  exact List.perm_insertionSort _ _

@[simp] theorem mem_scanOrder {req : ι → Finset G} {bid : ι → K} {order : List ι} {i : ι} :
    i ∈ scanOrder req bid order ↔ i ∈ order := by
  rw [scanOrder_eq_insertionSort]
  exact List.mem_insertionSort _

theorem scanOrder_pairwise (req : ι → Finset G) (bid : ι → K) (order : List ι) :
    (scanOrder req bid order).Pairwise (Outranks req bid) := by
  rw [scanOrder_eq_insertionSort]
  exact List.pairwise_insertionSort _ _

/-- **Fixed tie priority.** Of two bidders with equal ranking keys, the one earlier in `order`
is scanned first. -/
theorem scanOrder_stable {req : ι → Finset G} {bid : ι → K} {order : List ι} {i j : ι}
    (hij : rankKey req bid i = rankKey req bid j) (h : [i, j] <+ order) :
    [i, j] <+ scanOrder req bid order := by
  rw [scanOrder_eq_insertionSort]
  exact List.pair_sublist_insertionSort (le_of_eq hij.symm) h

/-! ### Removing a bidder -/

section Removal

variable (req : ι → Finset G) (bid : ι → K)

/-- Two distinct members of a list occur in one order or the other. -/
theorem pair_sublist_or {l : List ι} {x y : ι} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    [x, y] <+ l ∨ [y, x] <+ l := by
  induction l with
  | nil => simp at hx
  | cons c t ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact Or.inl ((List.singleton_sublist.mpr hy').cons_cons x)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr ((List.singleton_sublist.mpr hx').cons_cons y)
      · rcases ih hx' hy' with h | h
        · exact Or.inl (h.cons c)
        · exact Or.inr (h.cons c)

/-- In a list without duplicates two entries cannot occur in both orders. -/
theorem eq_of_pair_sublist_of_pair_sublist {l : List ι} (hl : l.Nodup) {x y : ι}
    (h₁ : [x, y] <+ l) (h₂ : [y, x] <+ l) : x = y := by
  induction l with
  | nil => simp at h₁
  | cons c t ih =>
    rw [List.nodup_cons] at hl
    rw [List.sublist_cons_iff] at h₁ h₂
    rcases h₁ with h₁ | ⟨r, hr, h₁⟩ <;> rcases h₂ with h₂ | ⟨r', hr', h₂⟩
    · exact ih hl.2 h₁ h₂
    · obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp hr'
      exact absurd (h₁.subset (by simp)) hl.1
    · obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp hr
      exact absurd (h₂.subset (by simp)) hl.1
    · obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp hr
      obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp hr'
      rfl

theorem scanOrder_nodup {order : List ι} (hl : order.Nodup) :
    (scanOrder req bid order).Nodup :=
  (scanOrder_perm req bid order).nodup_iff.mpr hl

/-- **Stability, converse form.** In the scan order of a list without duplicates, a bidder
scanned before another bidder that it does not strictly outrank comes first in the list. -/
theorem pair_sublist_of_scanOrder {l : List ι} (hl : l.Nodup) {x y : ι}
    (h : [x, y] <+ scanOrder req bid l) (hyx : Outranks req bid y x) : [x, y] <+ l := by
  have hnd := scanOrder_nodup req bid hl
  have hxy : x ≠ y := by
    intro e
    subst e
    exact absurd (h.nodup hnd) (by simp)
  have hx : x ∈ l := mem_scanOrder.mp (h.subset (by simp))
  have hy : y ∈ l := mem_scanOrder.mp (h.subset (by simp))
  rcases pair_sublist_or hx hy hxy with h' | h'
  · exact h'
  · have h'' : [y, x] <+ scanOrder req bid l := by
      rw [scanOrder_eq_insertionSort]
      exact List.pair_sublist_insertionSort hyx h'
    exact absurd (eq_of_pair_sublist_of_pair_sublist hnd h h'') hxy

/-- **Removing a bidder.** For a list of distinct bidders, the scan order without bidder `i` is
the scan order with `i` deleted. -/
theorem scanOrder_erase [DecidableEq ι] {order : List ι} (hl : order.Nodup) (i : ι) :
    scanOrder req bid (order.erase i) = (scanOrder req bid order).erase i := by
  let R : ι → ι → Prop := fun x y => Outranks req bid x y ∧ (Outranks req bid y x → [x, y] <+ order)
  have hR : ∀ {l : List ι}, l.Nodup → l <+ order → (scanOrder req bid l).Pairwise R := by
    intro l hnd hsub
    refine List.pairwise_iff_forall_sublist.mpr fun {x y} hxy => ⟨?_, fun hyx => ?_⟩
    · exact List.pairwise_pair.mp ((scanOrder_pairwise req bid l).sublist hxy)
    · exact (pair_sublist_of_scanOrder req bid hnd hxy hyx).trans hsub
  refine List.Perm.eq_of_pairwise (le := R) ?_ (hR (hl.erase i) (List.erase_sublist ..))
    ((hR hl (List.Sublist.refl _)).sublist (List.erase_sublist ..))
    ((scanOrder_perm req bid _).trans ((scanOrder_perm req bid order).erase i).symm)
  intro a b _ _ hab hba
  exact eq_of_pair_sublist_of_pair_sublist hl (hab.2 hba.1) (hba.2 hab.1)

/-- For a list of distinct bidders containing `i`, the scan order splits around `i` into the
scan order without `i`, and every bidder before `i` outranks it. -/
theorem scanOrder_erase_split [DecidableEq ι] {order : List ι} (hl : order.Nodup) {i : ι}
    (hi : i ∈ order) :
    ∃ A B, scanOrder req bid order = A ++ i :: B ∧ scanOrder req bid (order.erase i) = A ++ B ∧
      ∀ a ∈ A, Outranks req bid a i := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (mem_scanOrder.mpr hi : i ∈ scanOrder req bid order)
  have hnd := scanOrder_nodup req bid hl
  rw [hAB] at hnd
  have hiA : i ∉ A := fun h => by
    have := List.nodup_append.mp hnd
    exact this.2.2 i h i List.mem_cons_self rfl
  refine ⟨A, B, hAB, ?_, fun a ha => ?_⟩
  · rw [scanOrder_erase req bid hl, hAB, List.erase_append_right _ hiA, List.erase_cons_head]
  · have hp := scanOrder_pairwise req bid order
    rw [hAB, List.pairwise_append] at hp
    exact hp.2.2 a ha i List.mem_cons_self

/-! ### Dependence of the scan order on reports -/

theorem orderedInsert_congr {r r' : ι → ι → Prop} [DecidableRel r] [DecidableRel r'] {a : ι}
    {L : List ι} (h : ∀ b ∈ L, r a b ↔ r' a b) : L.orderedInsert r a = L.orderedInsert r' a := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.orderedInsert_cons]
    rw [if_congr (h b List.mem_cons_self) rfl rfl,
      ih fun c hc => h c (List.mem_cons_of_mem _ hc)]

theorem insertionSort_congr {r r' : ι → ι → Prop} [DecidableRel r] [DecidableRel r']
    {l : List ι} (h : ∀ a ∈ l, ∀ b ∈ l, r a b ↔ r' a b) :
    l.insertionSort r = l.insertionSort r' := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.insertionSort_cons]
    rw [ih fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]
    exact orderedInsert_congr fun b hb =>
      h a List.mem_cons_self b (List.mem_cons_of_mem _ ((List.mem_insertionSort _).mp hb))

/-- The scan order depends only on the reports of the bidders being sorted. -/
theorem scanOrder_congr {req' : ι → Finset G} {bid' : ι → K} {l : List ι}
    (hreq : ∀ j ∈ l, req j = req' j) (hbid : ∀ j ∈ l, bid j = bid' j) :
    scanOrder req bid l = scanOrder req' bid' l := by
  rw [scanOrder_eq_insertionSort, scanOrder_eq_insertionSort]
  refine insertionSort_congr fun a ha b hb => ?_
  simp only [Outranks, rankKey, hreq a ha, hreq b hb, hbid a ha, hbid b hb]

end Removal

variable [DecidableEq G]

/-- The goods requested by a list of bidders. -/
def goods (req : ι → Finset G) : List ι → Finset G
  | [] => ∅
  | w :: W => req w ∪ goods req W

@[simp] theorem goods_nil (req : ι → Finset G) : goods req [] = ∅ := rfl

@[simp] theorem goods_cons (req : ι → Finset G) (i : ι) (W : List ι) :
    goods req (i :: W) = req i ∪ goods req W := rfl

theorem goods_append (req : ι → Finset G) (W V : List ι) :
    goods req (W ++ V) = goods req W ∪ goods req V := by
  induction W with
  | nil => simp
  | cons w W ih => rw [List.cons_append, goods_cons, goods_cons, ih, union_assoc]

theorem mem_goods {req : ι → Finset G} {W : List ι} {g : G} :
    g ∈ goods req W ↔ ∃ w ∈ W, g ∈ req w := by
  induction W with
  | nil => simp
  | cons w W ih => simp [ih]

theorem disjoint_goods_iff {req : ι → Finset G} {W : List ι} {S : Finset G} :
    Disjoint S (goods req W) ↔ ∀ w ∈ W, Disjoint S (req w) := by
  induction W with
  | nil => simp
  | cons w W ih => simp [ih]

/-- **Greedy scan.** Starting from the set `used` of allocated goods, process the bidders of
the list in order: accept a bidder whose request is disjoint from `used`, adding its request
to `used`, and reject the others. The result lists the accepted bidders in scan order. -/
def scanFrom (req : ι → Finset G) : Finset G → List ι → List ι
  | _, [] => []
  | used, i :: is =>
    if Disjoint (req i) used then i :: scanFrom req (used ∪ req i) is
    else scanFrom req used is

variable (req : ι → Finset G)

@[simp] theorem scanFrom_nil (used : Finset G) : scanFrom req used [] = [] := rfl

theorem scanFrom_cons_of_disjoint {used : Finset G} {i : ι} (is : List ι)
    (h : Disjoint (req i) used) :
    scanFrom req used (i :: is) = i :: scanFrom req (used ∪ req i) is := by
  simp [scanFrom, h]

theorem scanFrom_cons_of_not_disjoint {used : Finset G} {i : ι} (is : List ι)
    (h : ¬Disjoint (req i) used) :
    scanFrom req used (i :: is) = scanFrom req used is := by
  simp [scanFrom, h]

/-- Scan `l₁` starting with `used`, then scan `l₂` with both `used` and the goods requested by
`l₁`'s winners already occupied. Concatenating the winner lists gives the scan of `l₁ ++ l₂`. -/
theorem scanFrom_append (used : Finset G) (l₁ l₂ : List ι) :
    scanFrom req used (l₁ ++ l₂) =
      scanFrom req used l₁ ++ scanFrom req (used ∪ goods req (scanFrom req used l₁)) l₂ := by
  induction l₁ generalizing used with
  | nil => simp
  | cons i is ih =>
    by_cases h : Disjoint (req i) used
    · rw [List.cons_append, scanFrom_cons_of_disjoint req _ h,
        scanFrom_cons_of_disjoint req _ h, ih, goods_cons, union_assoc, List.cons_append]
    · rw [List.cons_append, scanFrom_cons_of_not_disjoint req _ h,
        scanFrom_cons_of_not_disjoint req _ h, ih]

theorem scanFrom_sublist (used : Finset G) (l : List ι) : scanFrom req used l <+ l := by
  induction l generalizing used with
  | nil => simp
  | cons i is ih =>
    by_cases h : Disjoint (req i) used
    · rw [scanFrom_cons_of_disjoint req _ h]
      exact (ih _).cons_cons i
    · rw [scanFrom_cons_of_not_disjoint req _ h]
      exact (ih _).cons i

theorem mem_of_mem_scanFrom {used : Finset G} {l : List ι} {i : ι}
    (h : i ∈ scanFrom req used l) : i ∈ l :=
  (scanFrom_sublist req used l).subset h

/-- Every accepted request is disjoint from the goods used before the scan. -/
theorem disjoint_used_of_mem_scanFrom {used : Finset G} {l : List ι} {w : ι}
    (h : w ∈ scanFrom req used l) : Disjoint (req w) used := by
  induction l generalizing used with
  | nil => simp at h
  | cons i is ih =>
    by_cases hi : Disjoint (req i) used
    · rw [scanFrom_cons_of_disjoint req _ hi] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact hi
      · exact (ih h).mono_right subset_union_left
    · rw [scanFrom_cons_of_not_disjoint req _ hi] at h
      exact ih h

/-- **Feasibility of the scan.** Accepted requests are pairwise disjoint. -/
theorem scanFrom_pairwise_disjoint (used : Finset G) (l : List ι) :
    (scanFrom req used l).Pairwise fun a b => Disjoint (req a) (req b) := by
  induction l generalizing used with
  | nil => simp
  | cons i is ih =>
    by_cases hi : Disjoint (req i) used
    · rw [scanFrom_cons_of_disjoint req _ hi, List.pairwise_cons]
      refine ⟨fun w hw => ?_, ih _⟩
      exact ((disjoint_used_of_mem_scanFrom req hw).mono_right subset_union_right).symm
    · rw [scanFrom_cons_of_not_disjoint req _ hi]
      exact ih _

/-- **Prefix decisions.** If `i` occurs just once in `l₁ ++ i :: l₂`, it is accepted exactly
when its request is disjoint from both `used` and the goods of the winners of `l₁` scanned
starting from `used`. -/
theorem mem_scanFrom_append_cons_iff {used : Finset G} {l₁ l₂ : List ι} {i : ι}
    (h₁ : i ∉ l₁) (h₂ : i ∉ l₂) :
    i ∈ scanFrom req used (l₁ ++ i :: l₂) ↔
      Disjoint (req i) (used ∪ goods req (scanFrom req used l₁)) := by
  rw [scanFrom_append, List.mem_append]
  have n₁ : i ∉ scanFrom req used l₁ := fun h => h₁ (mem_of_mem_scanFrom req h)
  by_cases h : Disjoint (req i) (used ∪ goods req (scanFrom req used l₁))
  · simp [scanFrom_cons_of_disjoint req _ h, h]
  · rw [scanFrom_cons_of_not_disjoint req _ h]
    simp only [n₁, false_or, h, iff_false]
    exact fun hm => h₂ (mem_of_mem_scanFrom req hm)

/-- **Blocking winner.** When the scan starts with no occupied goods, every rejected bidder
shares a requested good with a winner scanned before its position. -/
theorem exists_blocker {l₁ l₂ : List ι} {i : ι}
    (h : i ∉ scanFrom req ∅ (l₁ ++ i :: l₂)) :
    ∃ w ∈ scanFrom req ∅ l₁, ¬Disjoint (req i) (req w) := by
  classical
  by_contra hcon
  push Not at hcon
  have hd : Disjoint (req i) (∅ ∪ goods req (scanFrom req ∅ l₁)) := by
    rw [empty_union, disjoint_goods_iff]
    exact hcon
  apply h
  rw [scanFrom_append, scanFrom_cons_of_disjoint req _ hd]
  simp

variable [DecidableEq ι]

/-- The bidders of `l` before the first occurrence of `i`. -/
def before (l : List ι) (i : ι) : List ι := l.takeWhile (· ≠ i)

theorem before_spec {l : List ι} {i : ι} (h : i ∈ l) :
    ∃ l₂, l = before l i ++ i :: l₂ ∧ i ∉ before l i := by
  induction l with
  | nil => simp at h
  | cons c t ih =>
    by_cases hc : c = i
    · subst hc
      exact ⟨t, by simp [before], by simp [before]⟩
    · have ht : i ∈ t := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hc
        · exact h
      obtain ⟨l₂, hl, hn⟩ := ih ht
      have hb : before (c :: t) i = c :: before t i := by
        simp [before, hc]
      refine ⟨l₂, ?_, ?_⟩
      · rw [hb, List.cons_append, ← hl]
      · rw [hb, List.mem_cons, not_or]
        exact ⟨fun e => hc e.symm, hn⟩

/-- **First blocking winner.** Among the winners of the scan of `before l i`, the bidders of `l`
before the first occurrence of `i`, the first whose request meets the request of `i`, if any. -/
def firstBlocker (l : List ι) (i : ι) : Option ι :=
  (scanFrom req ∅ (before l i)).find? fun w => !decide (Disjoint (req i) (req w))

/-- In a scan starting from the empty set, a rejected bidder has a first blocking winner: a winner
scanned before it whose request meets its own, such that every winner scanned before that
blocker requests goods disjoint from its own. -/
theorem firstBlocker_spec {l : List ι} {i : ι} (hi : i ∈ l) (hrej : i ∉ scanFrom req ∅ l) :
    ∃ w, firstBlocker req l i = some w ∧ w ∈ scanFrom req ∅ l ∧ [w, i] <+ l ∧
      ¬Disjoint (req i) (req w) ∧
      ∃ A B, scanFrom req ∅ (before l i) = A ++ w :: B ∧ ∀ v ∈ A, Disjoint (req i) (req v) := by
  obtain ⟨l₂, hl, hn⟩ := before_spec hi
  rw [hl] at hrej
  obtain ⟨w₀, hw₀, hb₀⟩ := exists_blocker req hrej
  have hsome : (firstBlocker req l i).isSome := by
    rw [firstBlocker, List.find?_isSome]
    exact ⟨w₀, hw₀, by simpa using hb₀⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
  have hfind := hw
  rw [firstBlocker, List.find?_eq_some_iff_append] at hfind
  obtain ⟨hpw, A, B, hAB, hA⟩ := hfind
  have hwmem : w ∈ scanFrom req ∅ (before l i) := by rw [hAB]; simp
  have hwin : w ∈ scanFrom req ∅ l := by
    rw [hl, scanFrom_append]
    exact List.mem_append_left _ hwmem
  refine ⟨w, hw, hwin, ?_, by simpa using hpw, A, B, hAB, fun v hv => by simpa using hA v hv⟩
  rw [hl]
  have hw' : w ∈ before l i := mem_of_mem_scanFrom req hwmem
  exact (List.singleton_sublist.mpr hw').append (List.singleton_sublist.mpr List.mem_cons_self)

/-! ### Winners, allocation and welfare -/

variable (bid : ι → K) (order : List ι)

/-- **Greedy winners.** The bidders accepted from `scanOrder` starting with no occupied goods,
listed in scan order. -/
def winners : List ι := scanFrom req ∅ (scanOrder req bid order)

/-! ### The scan as greedy set packing -/

section Packing

open Cslib.Algorithms.Lean.Approximation

omit [Field K] [LinearOrder K] [DecidableEq ι] in
/-- Folding `acceptStep` from accepted bids `acc` appends the scan of the remaining bids started
from the goods of `acc`. -/
theorem foldl_acceptStep_eq {n : ℕ} (S : Fin n → Finset G) (acc L : List (Fin n)) :
    L.foldl (GreedySetPacking.acceptStep S) acc = acc ++ scanFrom S (goods S acc) L := by
  induction L generalizing acc with
  | nil => simp
  | cons i L ih =>
    rw [List.foldl_cons]
    by_cases h : Disjoint (S i) (goods S acc)
    · have hall : (acc.all fun w => decide (Disjoint (S w) (S i))) = true := by
        rw [List.all_eq_true]
        exact fun w hw => decide_eq_true (disjoint_goods_iff.mp h w hw).symm
      simp only [GreedySetPacking.acceptStep, hall, ↓reduceIte]
      rw [ih, scanFrom_cons_of_disjoint _ _ h, goods_append, goods_cons, goods_nil, union_empty,
        List.append_assoc, List.singleton_append]
    · have hall : ¬(acc.all fun w => decide (Disjoint (S w) (S i))) = true := by
        rw [List.all_eq_true]
        refine fun hall => h (disjoint_goods_iff.mpr fun w hw => ?_)
        exact (of_decide_eq_true (hall w hw)).symm
      simp only [GreedySetPacking.acceptStep, Bool.not_eq_true] at hall ⊢
      simp only [hall, Bool.false_eq_true, ↓reduceIte]
      rw [ih, scanFrom_cons_of_not_disjoint _ _ h]

omit [Field K] [DecidableEq ι] in
/-- The accepted list of `greedyByList` is the scan of `greedyOrder` from no occupied goods. -/
theorem greedyByList_eq_scanFrom {n : ℕ} (S : Fin n → Finset G) (key : Fin n → K) :
    GreedySetPacking.greedyByList S key = scanFrom S ∅ (GreedySetPacking.greedyOrder key) := by
  rw [GreedySetPacking.greedyByList, foldl_acceptStep_eq, goods_nil, List.nil_append]

omit [DecidableEq G] in
/-- On `List.finRange n` the scan order is `greedyOrder (rankKey req bid)`. -/
theorem scanOrder_finRange {n : ℕ} (S : Fin n → Finset G) (b : Fin n → K) :
    scanOrder S b (List.finRange n) = GreedySetPacking.greedyOrder (rankKey S b) := by
  rw [scanOrder_eq_insertionSort, GreedySetPacking.greedyOrder]
  exact insertionSort_congr fun _ _ _ _ => Iff.rfl

/-- **Same winners.** On `List.finRange n` the winners are `greedyByList req (rankKey req bid)`,
in the same order. -/
theorem winners_finRange {n : ℕ} (S : Fin n → Finset G) (b : Fin n → K) :
    winners S b (List.finRange n) = GreedySetPacking.greedyByList S (rankKey S b) := by
  rw [winners, scanOrder_finRange, greedyByList_eq_scanFrom]

theorem winners_finRange_toFinset {n : ℕ} (S : Fin n → Finset G) (b : Fin n → K) :
    (winners S b (List.finRange n)).toFinset = GreedySetPacking.greedyBy S (rankKey S b) := by
  rw [winners_finRange]
  rfl

omit [DecidableEq G] in
/-- For nonnegative bids `rankKey` is the key `sqrtDensityKey` of `greedyPacking`. -/
theorem rankKey_eq_sqrtDensityKey [IsStrictOrderedRing K] {n : ℕ} (S : Fin n → Finset G)
    {b : Fin n → K} (hb : ∀ i, 0 ≤ b i) : rankKey S b = GreedySetPacking.sqrtDensityKey S b :=
  funext fun i => rankKey_of_nonneg (hb i)

/-- For nonnegative bids the winners on `List.finRange n` are `greedyPacking req bid`. -/
theorem winners_finRange_toFinset_eq_greedyPacking [IsStrictOrderedRing K] {n : ℕ}
    (S : Fin n → Finset G) {b : Fin n → K} (hb : ∀ i, 0 ≤ b i) :
    (winners S b (List.finRange n)).toFinset = GreedySetPacking.greedyPacking S b := by
  rw [winners_finRange_toFinset, rankKey_eq_sqrtDensityKey S hb]
  rfl

/-- **Signed bids.** `greedyByList` with the key `sqrtDensityKey` accepts the winners for the
absolute values of the bids. -/
theorem greedyByList_sqrtDensityKey_eq_winners_abs [IsStrictOrderedRing K] {n : ℕ}
    (S : Fin n → Finset G) (b : Fin n → K) :
    GreedySetPacking.greedyByList S (GreedySetPacking.sqrtDensityKey S b) =
      winners S (fun i => |b i|) (List.finRange n) := by
  rw [winners_finRange, rankKey_eq_sqrtDensityKey S fun i => abs_nonneg (b i)]
  congr 1
  funext i
  simp [GreedySetPacking.sqrtDensityKey]

/-! #### Relabelling the bidders -/

omit [DecidableEq G] [DecidableEq ι] in
theorem rankInsert_map {κ : Type*} (f : κ → ι) (a : κ) (L : List κ) :
    rankInsert req bid (f a) (L.map f) = (rankInsert (req ∘ f) (bid ∘ f) a L).map f := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    by_cases h : Outranks req bid (f a) (f c)
    · have h' : Outranks (req ∘ f) (bid ∘ f) a c := h
      simp [rankInsert, h, h']
    · have h' : ¬Outranks (req ∘ f) (bid ∘ f) a c := h
      simp [rankInsert, h, h', ih]

omit [DecidableEq G] [DecidableEq ι] in
/-- Sorting commutes with relabelling the bidders. -/
theorem scanOrder_map {κ : Type*} (f : κ → ι) (l : List κ) :
    scanOrder req bid (l.map f) = (scanOrder (req ∘ f) (bid ∘ f) l).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, scanOrder, ih, rankInsert_map]

omit [Field K] [LinearOrder K] [DecidableEq ι] in
/-- Scanning commutes with relabelling the bidders. -/
theorem scanFrom_map {κ : Type*} (f : κ → ι) (used : Finset G) (l : List κ) :
    scanFrom req used (l.map f) = (scanFrom (req ∘ f) used l).map f := by
  induction l generalizing used with
  | nil => rfl
  | cons a l ih =>
    by_cases h : Disjoint (req (f a)) used
    · rw [List.map_cons, scanFrom_cons_of_disjoint _ _ h,
        scanFrom_cons_of_disjoint (req ∘ f) _ (show Disjoint ((req ∘ f) a) used from h), ih]
      rfl
    · rw [List.map_cons, scanFrom_cons_of_not_disjoint _ _ h,
        scanFrom_cons_of_not_disjoint (req ∘ f) _ (show ¬Disjoint ((req ∘ f) a) used from h), ih]

omit [DecidableEq ι] in
theorem winners_map {κ : Type*} (f : κ → ι) (l : List κ) :
    winners req bid (l.map f) = (winners (req ∘ f) (bid ∘ f) l).map f := by
  rw [winners, scanOrder_map, scanFrom_map]
  rfl

omit [DecidableEq G] [DecidableEq ι] in
/-- For an arbitrary list of bidders, duplicates allowed, the scan order is `greedyOrder` of the
keys of the bids `order.get k`, mapped back by `order.get`. -/
theorem scanOrder_eq_map_greedyOrder :
    scanOrder req bid order =
      (GreedySetPacking.greedyOrder (rankKey req bid ∘ order.get)).map order.get := by
  conv_lhs => rw [← List.map_get_finRange order]
  rw [scanOrder_map, scanOrder_finRange]
  rfl

omit [DecidableEq ι] in
/-- **Reindexing.** For an arbitrary list of bidders, duplicates allowed and bids of any sign,
the winners are the `greedyByList` winners of the bids `order.get k`, mapped back by
`order.get`. -/
theorem winners_eq_map_greedyByList :
    winners req bid order =
      (GreedySetPacking.greedyByList (req ∘ order.get) (rankKey req bid ∘ order.get)).map
        order.get := by
  conv_lhs => rw [← List.map_get_finRange order]
  rw [winners_map, winners_finRange]
  rfl

end Packing

/-- The allocation of the greedy mechanism: each winner receives exactly its request, every
other bidder receives nothing. -/
def allocation (i : ι) : Finset G := if i ∈ winners req bid order then req i else ∅

/-- The welfare of a set of bidders under bids `bid`. -/
def welfare (S : Finset ι) : K := ∑ i ∈ S, bid i

omit [LinearOrder K] [DecidableEq ι] in
/-- **Welfare decomposition.** For quasilinear bidders and any payments `pay`, welfare is the sum
of the bidders' utilities plus the revenue. -/
theorem welfare_eq_sum_utility_add_revenue (pay : ι → K) (S : Finset ι) :
    welfare bid S = ∑ i ∈ S, (bid i - pay i) + ∑ i ∈ S, pay i := by
  rw [sum_sub_distrib, sub_add_cancel, welfare]

/-- The reported welfare of the greedy winners. -/
def greedyWelfare : K := welfare bid (winners req bid order).toFinset

/-- A set of bidders is **feasible** when their requests are pairwise disjoint. -/
def IsFeasible (S : Finset ι) : Prop := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (req i) (req j)

instance (S : Finset ι) : Decidable (IsFeasible req S) := by
  unfold IsFeasible; infer_instance

omit [DecidableEq G] [DecidableEq ι] in
theorem isFeasible_iff_pairwiseDisjoint (S : Finset ι) :
    IsFeasible req S ↔ (S : Set ι).PairwiseDisjoint req :=
  Iff.rfl

omit [DecidableEq G] [DecidableEq ι] in
/-- For bids indexed by `Fin n`, a feasible set is a `GreedySetPacking.IsPacking`. -/
theorem isFeasible_iff_isPacking {n : ℕ} (S : Fin n → Finset G) (T : Finset (Fin n)) :
    IsFeasible S T ↔ Cslib.Algorithms.Lean.Approximation.GreedySetPacking.IsPacking S T :=
  Iff.rfl

omit [DecidableEq ι] in
theorem winners_sublist : winners req bid order <+ scanOrder req bid order :=
  scanFrom_sublist req _ _

omit [DecidableEq ι] in
theorem mem_of_mem_winners {i : ι} (h : i ∈ winners req bid order) : i ∈ order :=
  mem_scanOrder.mp (mem_of_mem_scanFrom req h)

omit [DecidableEq ι] in
/-- The winners' requests are pairwise disjoint. -/
theorem winners_pairwise_disjoint :
    (winners req bid order).Pairwise fun a b => Disjoint (req a) (req b) := by
  open Cslib.Algorithms.Lean.Approximation in
  rw [winners_eq_map_greedyByList, List.pairwise_map]
  exact (GreedySetPacking.foldl_acceptStep (req ∘ order.get) (rankKey req bid ∘ order.get) []
    _ [] (GreedySetPacking.pairwise_greedyOrder _) (by simp) (by simp) List.Pairwise.nil).1

omit [DecidableEq ι] in
theorem winners_nodup (hne : ∀ i ∈ order, (req i).Nonempty) :
    (winners req bid order).Nodup := by
  refine (winners_pairwise_disjoint req bid order).imp_of_mem ?_
  rintro a b ha - hab rfl
  obtain ⟨g, hg⟩ := hne a (mem_of_mem_winners req bid order ha)
  exact disjoint_left.mp hab hg hg

/-- **Feasibility.** The greedy winners form a feasible set. -/
theorem isFeasible_winners : IsFeasible req (winners req bid order).toFinset := by
  intro a ha b hb hab
  rw [List.mem_toFinset] at ha hb
  have hp := winners_pairwise_disjoint req bid order
  rcases List.mem_iff_append.mp ha with ⟨s, t, hst⟩
  rw [hst] at hp hb
  rw [List.mem_append, List.mem_cons] at hb
  rw [List.pairwise_append, List.pairwise_cons] at hp
  rcases hb with hb | rfl | hb
  · exact (hp.2.2 b hb a List.mem_cons_self).symm
  · exact absurd rfl hab
  · exact hp.2.1.1 b hb

theorem allocation_eq_of_mem {i : ι} (h : i ∈ winners req bid order) :
    allocation req bid order i = req i := by
  simp [allocation, h]

theorem allocation_eq_empty {i : ι} (h : i ∉ winners req bid order) :
    allocation req bid order i = ∅ := by
  simp [allocation, h]

/-- Distinct bidders receive disjoint bundles. -/
theorem allocation_disjoint {i j : ι} (hij : i ≠ j) :
    Disjoint (allocation req bid order i) (allocation req bid order j) := by
  unfold allocation
  split_ifs with hi hj hj
  · exact isFeasible_winners req bid order i (List.mem_toFinset.mpr hi) j
      (List.mem_toFinset.mpr hj) hij
  all_goals simp

omit [DecidableEq ι] in
/-- A rejected bidder of `order` is blocked by a winner scanned before it, which outranks it. -/
theorem blocker_outranks {i : ι} (hi : i ∈ order) (hrej : i ∉ winners req bid order) :
    ∃ w ∈ winners req bid order, ¬Disjoint (req i) (req w) ∧ Outranks req bid w i ∧
      [w, i] <+ scanOrder req bid order := by
  open Cslib.Algorithms.Lean.Approximation in
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hi
  have hmem : ∀ {j}, j ∈ GreedySetPacking.greedyBy (req ∘ order.get)
      (rankKey req bid ∘ order.get) → order.get j ∈ winners req bid order := fun hj => by
    rw [winners_eq_map_greedyByList]
    exact List.mem_map_of_mem (GreedySetPacking.mem_greedyBy.mp hj)
  rcases GreedySetPacking.greedyBy_charge (req ∘ order.get) (rankKey req bid ∘ order.get) k with
    hk | ⟨w, hw, hd, hkey, hsub⟩
  · exact absurd (hmem hk) hrej
  refine ⟨order.get w, hmem hw, fun h => hd h.symm, hkey, ?_⟩
  rw [scanOrder_eq_map_greedyOrder]
  exact hsub.map order.get

/-! ### Dependence on reports -/

omit [DecidableEq ι] in
/-- For the same starting set `used` and the same list, the scan depends only on the requests
of bidders in that list. -/
theorem scanFrom_congr {req' : ι → Finset G} (used : Finset G) {l : List ι}
    (hreq : ∀ j ∈ l, req j = req' j) : scanFrom req used l = scanFrom req' used l := by
  induction l generalizing used with
  | nil => rfl
  | cons i is ih =>
    have hi := hreq i List.mem_cons_self
    have his : ∀ j ∈ is, req j = req' j := fun j hj => hreq j (List.mem_cons_of_mem _ hj)
    simp only [scanFrom, hi, ih _ his]

omit [DecidableEq ι] in
/-- The greedy winners depend only on the reports of the bidders in `order`. -/
theorem winners_congr {req' : ι → Finset G} {bid' : ι → K}
    (hreq : ∀ j ∈ order, req j = req' j) (hbid : ∀ j ∈ order, bid j = bid' j) :
    winners req bid order = winners req' bid' order := by
  unfold winners
  rw [scanOrder_congr req bid hreq hbid]
  exact scanFrom_congr req _ fun j hj => hreq j (mem_scanOrder.mp hj)

/-- For a list of distinct bidders, the run without bidder `i` does not depend on the report of
`i`. -/
theorem winners_erase_update {order : List ι} (hl : order.Nodup) (i : ι) (S : Finset G) (b : K) :
    winners (Function.update req i S) (Function.update bid i b) (order.erase i) =
      winners req bid (order.erase i) := by
  have hi : i ∉ order.erase i := hl.not_mem_erase
  have hne : ∀ j ∈ order.erase i, j ≠ i := fun j hj e => hi (e ▸ hj)
  refine (winners_congr req bid (order.erase i) ?_ ?_).symm <;> intro j hj <;>
    exact (Function.update_of_ne (hne j hj) _ _).symm

end Cslib.GameTheory.SingleMinded
