/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearChordDiagram
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Maximum-weight independent sets in a represented circle graph

Cut the given cyclic endpoint order at its start. Two chords cross if their ends
alternate; containment alone is not a conflict. Compress the used endpoint coordinates
to ranks so that gaps in their natural-number labels do not enlarge the interval table.
-/

@[expose] public section

namespace LinearChordDiagram.IndependentSet

open Finset MathlibExt.Combinatorics.RandomChordCrossings

variable (D : LinearChordDiagram)

/-- **Occupied positions in a chord representation.** These are the two ends of every
chord in the given diagram; unused labels on the line are not table positions.

Source: Bonsma and Breuer, [p. 3, Fig. 2](https://arxiv.org/pdf/0808.3881v2#page=3), for the
endpoint ordering of a chord model. -/
def ends : Finset ℕ := D.chords.biUnion fun c => {c.1,c.2}

/-- **Compressed endpoint rank.** Count the occupied positions strictly below `x`.
On occupied positions this preserves and reflects order, including strict alternation.

Source: Bonsma and Breuer, [p. 3](https://arxiv.org/pdf/0808.3881v2#page=3), for numbering chord
endpoints around the circle. -/
def rank (x : ℕ) : ℕ := ((ends D).filter (· < x)).card

private lemma left_mem (c : D.chords) : c.val.1 ∈ ends D :=
  mem_biUnion.mpr ⟨_,c.property,by simp⟩
private lemma right_mem (c : D.chords) : c.val.2 ∈ ends D :=
  mem_biUnion.mpr ⟨_,c.property,by simp⟩

private lemma rank_mono {x y : ℕ} (h : x ≤ y) : rank D x ≤ rank D y :=
  card_le_card (fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,((mem_filter.mp ha).2).trans_le h⟩)

private lemma rank_lt {x y : ℕ} (hx : x ∈ ends D) :
    rank D x < rank D y ↔ x < y := by
  refine ⟨fun h => lt_of_not_ge (fun le => h.not_ge (rank_mono D le)),?_⟩
  intro h; apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,((mem_filter.mp ha).2).trans h⟩,?_⟩
  intro eq; have a : x ∈ (ends D).filter (· < y) := mem_filter.mpr ⟨hx,h⟩
  rw [← eq] at a; exact (lt_irrefl _) (mem_filter.mp a).2

private abbrev L (c : D.chords) := rank D c.val.1
private abbrev R (c : D.chords) := rank D c.val.2

private lemma proper (c : D.chords) : L D c < R D c :=
  (rank_lt D (left_mem D _)).mpr (D.fst_lt_snd _ c.property)

private lemma distinct {c x : D.chords} (ne : c ≠ x) :
    L D c ≠ L D x ∧ R D c ≠ L D x ∧ R D c ≠ R D x := by
  have hn := D.endpoints_ne _ c.property _ x.property (fun h => ne (Subtype.ext h))
  have inj {a b} (ha : a ∈ ends D) (hb : b ∈ ends D) (h : a ≠ b) : rank D a ≠ rank D b := by
    rcases lt_or_gt_of_ne h with lt | gt
    · exact ((rank_lt D ha).mpr lt).ne
    · exact ((rank_lt D hb).mpr gt).ne'
  exact ⟨inj (left_mem D _) (left_mem D _) hn.1,inj (right_mem D _) (left_mem D _) hn.2.2.1,
    inj (right_mem D _) (right_mem D _) hn.2.2.2⟩

private lemma adj_iff (a b : D.chords) : (crossingGraph D.chord).Adj a b ↔
    (L D a < L D b ∧ L D b < R D a ∧ R D a < R D b) ∨
    (L D b < L D a ∧ L D a < R D b ∧ R D b < R D a) := by
  change Interleaved (D.chord a) (D.chord b) ↔ _
  simp only [Interleaved,LinearChordDiagram.chord,L,R,rank_lt D (left_mem D _),
    rank_lt D (right_mem D _)]

private lemma unique_right {x y : D.chords} (eq : R D x = R D y) : x = y := by
  by_contra ne; exact (distinct D ne).2.2 eq

/-- **The chord ending at a given rank.** A represented diagram has distinct endpoints,
so a right endpoint determines one chord. A left endpoint has no such chord.

Source: Bonsma and Breuer, [p. 3, Fig. 2(c)](https://arxiv.org/pdf/0808.3881v2#page=3), for
a simple chord representation with distinct ends. -/
def pivot (j : ℕ) : Option D.chords :=
  if h : ∃ c : D.chords, rank D c.val.2 = j then
    some (univ.choose (fun c : D.chords => rank D c.val.2 = j) (by
      obtain ⟨c,hc⟩ := h
      exact ⟨c,⟨mem_univ _,hc⟩,fun y hy => unique_right D (hy.2.trans hc.symm)⟩))
  else none

private lemma pivot_some {j} {c : D.chords} : pivot D j = some c ↔ R D c = j := by
  unfold pivot; split <;> rename_i h
  · have hs := (univ.choose_spec (fun c : D.chords => rank D c.val.2 = j) (by
      obtain ⟨x,hx⟩ := h
      exact ⟨x,⟨mem_univ _,hx⟩,fun y hy => unique_right D (hy.2.trans hx.symm)⟩)).2
    simp only [Option.some.injEq]
    exact ⟨fun eq => eq ▸ hs,fun eq => unique_right D (hs.trans eq.symm)⟩
  · simp only [reduceCtorEq,false_iff]; exact fun eq => h ⟨c,eq⟩

/-- **Feasible family inside an endpoint interval.** All chosen chords lie entirely
in the half-open interval of ranks `[lo,hi)`, and their actual crossing-graph vertices
form an independent set. Disjoint and strictly nested chords can both be used.

Source: Bonsma and Breuer, [§5, p. 9](https://arxiv.org/pdf/0808.3881v2#page=9), for weighted
planar matchings of an interval and their independent-set interpretation. -/
def Fits (lo hi : ℕ) (S : Finset D.chords) : Prop :=
  (∀ x ∈ S, lo ≤ rank D x.val.1 ∧ rank D x.val.2 < hi) ∧ (crossingGraph D.chord).IsIndepSet S

private lemma empty_fits (lo hi : ℕ) : Fits D lo hi ∅ :=
  ⟨by simp,by simp [SimpleGraph.isIndepSet_iff]⟩

private lemma contained {lo hi lo' hi' : ℕ} {S : Finset D.chords} (h : Fits D lo hi S)
    (hl : lo' ≤ lo) (hr : hi ≤ hi') : Fits D lo' hi' S :=
  ⟨fun x hx => ⟨hl.trans (h.1 x hx).1,lt_of_lt_of_le (h.1 x hx).2 hr⟩,h.2⟩

private lemma no_last {lo j : ℕ} {S : Finset D.chords} (h : Fits D lo (j + 1) S)
    (no : ∀ x ∈ S, R D x ≠ j) : Fits D lo j S :=
  ⟨fun x hx => ⟨(h.1 x hx).1,by have := (h.1 x hx).2; have := no x hx; unfold R at *; omega⟩,h.2⟩

-- If the final chord is selected, a different selected chord either ends before
-- its left endpoint or starts strictly inside it. The other alternation is impossible.
private lemma split_mem {lo j : ℕ} {c x : D.chords} {S : Finset D.chords}
    (h : Fits D lo (j + 1) S) (hc : c ∈ S) (endC : R D c = j) (hx : x ∈ S) (ne : x ≠ c) :
    R D x < L D c ∨ L D c < L D x := by
  have diff := distinct D ne; have valid := proper D x
  have stop := (h.1 x hx).2
  have no := h.2 (show x ∈ (S : Set D.chords) from hx) (show c ∈ (S : Set D.chords) from hc) ne
  change ¬ (crossingGraph D.chord).Adj x c at no
  rw [adj_iff] at no; change R D x < j + 1 at stop; omega

private lemma pairwise_join {A B : Finset D.chords} (ha : (crossingGraph D.chord).IsIndepSet A)
    (hb : (crossingGraph D.chord).IsIndepSet B)
    (ok : ∀ x ∈ A, ∀ y ∈ B, ¬(crossingGraph D.chord).Adj x y) :
    (crossingGraph D.chord).IsIndepSet (A ∪ B : Finset D.chords) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact ha hx hy ne
  · exact ok _ hx _ hy
  · exact fun e => ok _ hy _ hx e.symm
  · exact hb hx hy ne

private lemma join {lo j : ℕ} {c : D.chords} {A B : Finset D.chords}
    (left : lo ≤ L D c) (endC : R D c = j) (ha : Fits D lo (L D c) A)
    (hb : Fits D (L D c + 1) j B) : Fits D lo (j + 1) (insert c (A ∪ B)) ∧
    c ∉ A ∪ B ∧ Disjoint A B := by
  have cp := proper D c
  have pa {x} (hx : x ∈ A) : lo ≤ L D x ∧ R D x < L D c := ha.1 x hx
  have pb {x} (hx : x ∈ B) : L D c < L D x ∧ R D x < j := by
    have st := hb.1 x hx; exact ⟨st.1,st.2⟩
  have indep := pairwise_join D ha.2 hb.2 (fun x hx y hy => by
    rw [adj_iff]; have := pa hx; have := pb hy; have := proper D x; have := proper D y; omega)
  have cmp {x} (hx : x ∈ A ∪ B) : ¬(crossingGraph D.chord).Adj c x := by
    rw [adj_iff]; rcases mem_union.mp hx with hx | hx
    · have := pa hx; have := proper D x; omega
    · have := pb hx; omega
  constructor
  · constructor
    · intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact ⟨left,by unfold R at *; omega⟩
      · rcases mem_union.mp hx with hx | hx
        · have h := pa hx; exact ⟨h.1,by unfold L R at *; omega⟩
        · have h := pb hx; exact ⟨by unfold L R at *; omega,by unfold L R at *; omega⟩
    · intro x hx y hy ne
      rcases mem_insert.mp hx with eq | hx
      · subst x; rcases mem_insert.mp hy with eq | hy
        · exact (ne eq.symm).elim
        · exact cmp hy
      · rcases mem_insert.mp hy with eq | hy
        · subst y; exact fun e => cmp hx e.symm
        · exact indep hx hy ne
  · constructor
    · intro hc; rcases mem_union.mp hc with hc | hc
      · have := pa hc; omega
      · have := pb hc; omega
    · exact disjoint_left.mpr fun x hx hy => by
        have := pa hx; have := pb hy; have := proper D x; omega

private lemma decompose {lo j : ℕ} {c : D.chords} {S : Finset D.chords} (h : Fits D lo (j + 1) S)
    (hc : c ∈ S) (endC : R D c = j) :
    ∃ A B, Fits D lo (L D c) A ∧ Fits D (L D c + 1) j B ∧ S = insert c (A ∪ B) := by
  let A := S.filter (fun x => R D x < L D c)
  let B := S.filter (fun x => L D c < L D x)
  refine ⟨A,B,⟨?_,fun _ hx _ hy ne => h.2 (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne⟩,
    ⟨?_,fun _ hx _ hy ne => h.2 (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne⟩,?_⟩
  · intro x hx; obtain ⟨mem,lt⟩ := mem_filter.mp hx; exact ⟨(h.1 _ mem).1,lt⟩
  · intro x hx; obtain ⟨mem,lt⟩ := mem_filter.mp hx
    have hi := (h.1 x mem).2
    have ne : R D x ≠ R D c := fun eq => lt.ne (congrArg (L D) (unique_right D eq).symm)
    exact ⟨lt,by unfold R at *; omega⟩
  · ext x; constructor
    · intro hx; by_cases eq : x = c
      · exact mem_insert.mpr (Or.inl eq)
      · apply mem_insert_of_mem; rcases split_mem D h hc endC hx eq with ha | hb
        · exact mem_union_left _ (mem_filter.mpr ⟨hx,ha⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hx,hb⟩)
    · intro hx; rcases mem_insert.mp hx with rfl | hx
      · exact hc
      · rcases mem_union.mp hx with ha | hb
        · exact (mem_filter.mp ha).1
        · exact (mem_filter.mp hb).1

variable {W : Type*} [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]

/-- **Skip or take a supplied pivot.** To compute `[lo,j+1)`, the table supplies
`pivot D j` and optimal earlier cells. For a pivot starting at rank `k ≥ lo`, compare the
old `[lo,j)` cell with the chord plus the cells for `[lo,k)` and `[k+1,j)`. Ties keep the
skip witness. This helper does not check that its supplied chord ends at `j` or validate
the earlier cells.

Source: Bonsma and Breuer, [§5, pp. 9–10](https://arxiv.org/pdf/0808.3881v2#page=9), for weighted
interval optimization. This right-end version uses the unique chord at each endpoint. -/
def update (w : D.chords → W) (get : ℕ → ℕ → W × Finset D.chords)
    (p : Option D.chords) (lo j : ℕ) : W × Finset D.chords :=
  let skip := get lo j
  match p with
  | none => skip
  | some c =>
    let k := rank D c.val.1
    if lo ≤ k then
      let a := get lo k
      let b := get (k + 1) j
      let take := w c + (a.1 + b.1)
      if skip.1 < take then (take,insert c (a.2 ∪ b.2)) else skip
    else skip

private def Best (w : D.chords → W) (lo hi : ℕ) (z : W × Finset D.chords) : Prop :=
  Fits D lo hi z.2 ∧ z.1 = ∑ x ∈ z.2, w x ∧ ∀ S, Fits D lo hi S → ∑ x ∈ S, w x ≤ z.1

omit [IsOrderedAddMonoid W] in
private lemma blank_spec (w : D.chords → W) {lo hi : ℕ} (le : hi ≤ lo) :
    Best D w lo hi (0,∅) := by
  refine ⟨empty_fits D _ _,by simp,?_⟩
  intro S ok
  have eq : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
    have b := ok.1 x hx; have p := proper D x
    change lo ≤ L D x ∧ R D x < hi at b; omega
  simp [eq]

private lemma update_spec (w : D.chords → W) (get : ℕ → ℕ → W × Finset D.chords)
    (lo j : ℕ) (earlier : ∀ l h, h ≤ j → Best D w l h (get l h)) :
    Best D w lo (j + 1) (update D w get (pivot D j) lo j) := by
  let skip := get lo j
  have old : Best D w lo j skip := earlier _ _ le_rfl
  have skipOk := contained D old.1 le_rfl (Nat.le_succ _)
  have skipCase (none : ∀ x, R D x = j → lo ≤ L D x → False) : Best D w lo (j + 1) skip := by
    refine ⟨skipOk,old.2.1,fun S hs => old.2.2 _ (no_last D hs ?_)⟩
    intro x hx eq; exact none x eq (hs.1 x hx).1
  cases hp : pivot D j with
  | none =>
    exact skipCase (fun x eq _ => by have h := (pivot_some D).mpr eq; rw [hp] at h; contradiction)
  | some c =>
    have endC : R D c = j := (pivot_some D).mp hp
    let k := L D c
    by_cases left : lo ≤ k
    · have lt : k < j := endC ▸ proper D c
      let a := get lo k
      let b := get (k + 1) j
      have va : Best D w lo k a := earlier _ _ lt.le
      have vb : Best D w (k + 1) j b := earlier _ _ le_rfl
      obtain ⟨ok,out,disj⟩ := join D left endC va.1 vb.1
      let take := w c + (a.1 + b.1)
      have sum : (∑ x ∈ insert c (a.2 ∪ b.2), w x) = take := by
        rw [sum_insert out,sum_union disj,← va.2.1,← vb.2.1]
      have bound (S) (hs : Fits D lo (j + 1) S) : (∑ x ∈ S, w x) ≤ max skip.1 take := by
        by_cases hc : c ∈ S
        · obtain ⟨A,B,vA,vB,eq⟩ := decompose D hs hc endC
          obtain ⟨_,o,dd⟩ := join D left endC vA vB
          rw [eq,sum_insert o,sum_union dd]
          have both := add_le_add (va.2.2 _ vA) (vb.2.2 _ vB)
          exact (add_le_add_right both _).trans (le_max_right ..)
        · apply (old.2.2 S (no_last D hs ?_)).trans (le_max_left ..)
          intro x hx eq; exact hc (unique_right D (eq.trans endC.symm) ▸ hx)
      have good : lo ≤ rank D c.val.1 := left
      simp only [update,ite_eq_left good]
      change Best D w lo (j + 1) (if skip.1 < take then _ else skip)
      split <;> rename_i test
      · exact ⟨ok,sum.symm,fun S hs => (bound S hs).trans_eq (max_eq_right test.le)⟩
      · exact ⟨skipOk,old.2.1,fun S hs => (bound S hs).trans_eq (max_eq_left (le_of_not_gt test))⟩
    · have bad : ¬lo ≤ rank D c.val.1 := left
      have out := skipCase fun x eq loX => by
        obtain rfl : x = c := unique_right D (eq.trans endC.symm)
        exact left loX
      simpa only [update,ite_eq_right bad] using out

/-- **Read an interval table cell.** Columns are indexed by the exclusive upper end,
rows within a column by the lower end. A missing column or row returns zero and the empty
set. This is optimal when `hi ≤ lo`, but a missing column beyond the built horizon need not
give an optimum for a nonempty interval.

Source: Bonsma and Breuer, [§5, p. 9](https://arxiv.org/pdf/0808.3881v2#page=9), for the
interval table; this array layout and fallback are implementation conventions. -/
def readCell (t : Array (Array (W × Finset D.chords))) (lo hi : ℕ) : W × Finset D.chords :=
  (t[hi]?.getD #[])[lo]?.getD (0,∅)

/-- **Bottom-up witness table for the supplied chord diagram.** The column for upper
end `j + 1` computes all lower bounds from `0` to `j + 1`, reading only older columns. The
pivot is found once per column. We store an actual family, not just a numeric score.

Source: Bonsma and Breuer, [§5, pp. 9–10](https://arxiv.org/pdf/0808.3881v2#page=9), for a
bottom-up table of weighted planar matching values. -/
def table (w : D.chords → W) : ℕ → Array (Array (W × Finset D.chords))
  | 0 => #[#[(0,∅)]]
  | j + 1 =>
    let old := table w j
    let c := pivot D j
    old.push (Array.ofFn (fun lo : Fin (j + 2) => update D w (readCell D old) c lo j))

omit [IsOrderedAddMonoid W] in
private lemma table_size (w : D.chords → W) (j : ℕ) : (table D w j).size = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [table,Array.size_push,ih]

private lemma table_best (w : D.chords → W) (n : ℕ) : ∀ lo hi, hi ≤ n →
    Best D w lo hi (readCell D (table D w n) lo hi) := by
  induction n with
  | zero =>
    intro lo hi le; obtain rfl : hi = 0 := by omega
    cases lo with
    | zero => exact blank_spec D w le_rfl
    | succ l => simpa [readCell,table] using (blank_spec D w (lo := l + 1) (hi := 0) (by omega))
  | succ j ih =>
    intro lo hi le; by_cases before : hi < j + 1
    · have idx : hi < (table D w j).size := (table_size D w j) ▸ before
      simpa only [table,readCell,Array.getElem?_push,ite_eq_right idx.ne] using ih lo hi (by omega)
    · obtain rfl : hi = j + 1 := by omega
      let f (i : Fin (j + 2)) := update D w (readCell D (table D w j)) (pivot D j) i j
      rw [show readCell D (table D w (j + 1)) lo (j + 1) = ((Array.ofFn f)[lo]?).getD (0,∅) by
        simp only [f,table,readCell,Array.getElem?_push,table_size,ite_true,Option.getD_some]]
      by_cases hl : lo < j + 2
      · simpa only [Array.getElem?_ofFn,dite_eq_left hl,Option.getD_some] using
          update_spec D w (readCell D (table D w j)) lo j ih
      · simpa only [Array.getElem?_ofFn,dite_eq_right hl,Option.getD_none] using
          (blank_spec D w (lo := lo) (hi := j + 1) (by omega))

/-- **Two occupied positions per supplied chord.** No two chords of a linear diagram
share either endpoint, so rank compression makes the number of positions independent
of the numerical gaps between the original labels.

Source: Bonsma and Breuer, [p. 3, Fig. 2](https://arxiv.org/pdf/0808.3881v2#page=3), for the
simple chord model, and [p. 4](https://arxiv.org/pdf/0808.3881v2#page=4) for its two
positions per chord. Here the supplied endpoints are already distinct. -/
theorem card_ends : (ends D).card = 2 * D.chords.card := by
  unfold ends; rw [card_biUnion]
  · have two (c : ℕ × ℕ) (hc : c ∈ D.chords) : ({c.1,c.2} : Finset ℕ).card = 2 := by
      simp [(D.fst_lt_snd _ hc).ne]
    rw [sum_congr rfl two]; simp [Nat.mul_comm]
  · intro a ha b hb ne
    have diff := D.endpoints_ne a ha b hb ne
    apply disjoint_left.mpr; intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz hz'; grind

private lemma rank_bounded {x : ℕ} (hx : x ∈ ends D) : rank D x < (ends D).card := by
  apply card_lt_card; apply ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset ..,?_⟩; intro eq
  have mem : x ∈ (ends D).filter (· < x) := eq.symm ▸ hx
  exact (lt_irrefl _) (mem_filter.mp mem).2

/-- **Optimal family and value through the built horizon.** For `hi ≤ n`, the cell read
at `(lo,hi)` from the table built through `n` gives an independent family in `[lo,hi)` and
its exact weight. No feasible family in that interval has greater weight. This includes the
empty fallback for `lo > hi`; no optimum is asserted when `hi > n`.

Source: Bonsma and Breuer, [§5, pp. 9–10](https://arxiv.org/pdf/0808.3881v2#page=9), for weighted
interval optima. The witness is verified against the existing crossing graph. -/
theorem table_spec (w : D.chords → W) (n lo hi : ℕ) (h : hi ≤ n) :
    let z := readCell D (table D w n) lo hi
    Fits D lo hi z.2 ∧ z.1 = ∑ x ∈ z.2, w x ∧
      ∀ S, Fits D lo hi S → ∑ x ∈ S, w x ≤ z.1 := table_best D w n lo hi h

/-- **Maximum-weight noncrossing family of a represented circle graph.** Return a
weight and actual vertices of `crossingGraph D.chord`. Empty families are allowed,
so nonpositive weights do not force unwanted chords into a solution.

Source: Bonsma and Breuer, [§5, p. 9](https://arxiv.org/pdf/0808.3881v2#page=9), for maximum-weight
planar matchings in the chord model. -/
def solve (w : D.chords → W) : W × Finset D.chords :=
  let n := (ends D).card
  readCell D (table D w n) 0 n

/-- **Exact circle-graph independent-set optimum.** The solver returns independent
vertices, reports their sum of weights, and attains the greatest weight among all
independent vertex sets, not just among maximal ones. No acyclicity assumption is made.

Source: Bonsma and Breuer, [p. 3 and §5](https://arxiv.org/pdf/0808.3881v2#page=9), for the
circle-graph/planar-matching correspondence and weighted objective. -/
theorem solve_spec (w : D.chords → W) :
    let z := solve D w
    (crossingGraph D.chord).IsIndepSet z.2 ∧ z.1 = ∑ x ∈ z.2, w x ∧
      IsGreatest {v | ∃ S : Finset D.chords, (crossingGraph D.chord).IsIndepSet S ∧
        ∑ x ∈ S, w x = v} z.1 := by
  obtain ⟨fit,val,best⟩ := table_spec D w (ends D).card 0 (ends D).card le_rfl
  refine ⟨fit.2,val,⟨_,fit.2,val.symm⟩,?_⟩
  rintro _ ⟨S,ind,rfl⟩
  exact best S ⟨fun x _ => ⟨Nat.zero_le _,rank_bounded D (right_mem D x)⟩,ind⟩

/-- **Unit weights compute the Mathlib independence number.** The returned subfamily
is a maximum independent set in the crossing graph, and its cardinality and the cached
weight both equal `indepNum`.

Source: Bonsma and Breuer, [p. 3](https://arxiv.org/pdf/0808.3881v2#page=3), for independent sets
in a chord model. The unit specialization is proved here. -/
theorem unit_spec :
    let z := solve D (fun _ => (1 : ℕ))
    (crossingGraph D.chord).IsMaximumIndepSet z.2 ∧
      z.2.card = (crossingGraph D.chord).indepNum ∧ z.1 = (crossingGraph D.chord).indepNum := by
  let z := solve D (fun _ => (1 : ℕ))
  obtain ⟨ind,val,best⟩ := solve_spec D (fun _ => (1 : ℕ))
  have price : z.1 = z.2.card := by simpa using val
  have maximum : (crossingGraph D.chord).IsMaximumIndepSet z.2 := by
    refine ⟨ind,fun S hs => ?_⟩
    rw [← price]; exact best.2 ⟨S,hs,by simp⟩
  have eq := SimpleGraph.maximumIndepSet_card_eq_indepNum _ maximum
  exact ⟨maximum,eq,price.trans eq⟩

omit [IsOrderedAddMonoid W] in
/-- **Triangular size of the interval table.** Up to upper bound `n`, there are `n + 1`
columns; column `h` has `h + 1` entries for lower bounds `0,…,h`. The cell count is
`(n+1)(n+2)/2` for the supplied horizon `n`. The solver chooses `n` equal to twice the
number of chords. This counts cells, not the cost of rank lookup or witness set operations.

Source: Bonsma and Breuer, [§5, pp. 9–10](https://arxiv.org/pdf/0808.3881v2#page=9), for an
interval table over the ordered positions. -/
theorem table_shape (w : D.chords → W) (n : ℕ) : (table D w n).size = n + 1 ∧
    ∀ h ≤ n, (((table D w n)[h]?).getD #[]).size = h + 1 := by
  refine ⟨table_size D w n,?_⟩
  induction n with
  | zero =>
    intro h le; obtain rfl : h = 0 := by omega
    rfl
  | succ j ih =>
    intro h le; by_cases before : h ≤ j
    · have ne : h ≠ (table D w j).size := by rw [table_size]; omega
      simpa only [table,Array.getElem?_push,ite_eq_right ne] using ih h before
    · obtain rfl : h = j + 1 := by omega
      simp only [table,Array.getElem?_push,table_size,ite_true,Option.getD_some,Array.size_ofFn]

variable {ι : Type*} {G : SimpleGraph ι}

/-- **Solve on the labels of a supplied graph representation.** An isomorphism from
`G` to the crossing graph identifies its vertices with the supplied chords. Transfer
prices to those chords, solve, and return the selected vertices on the original labels.
The representation is input: this algorithm does not recognize circle graphs.

Source: Bonsma and Breuer, [p. 3](https://arxiv.org/pdf/0808.3881v2#page=3), for the chord model
of a circle graph. -/
def solveGraph (rep : G ≃g crossingGraph D.chord) (w : ι → W) : W × Finset ι :=
  let z := solve D (fun c => w (rep.symm c))
  (z.1,z.2.map rep.symm.toEquiv.toEmbedding)

private lemma map_independent {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) {S : Finset α} (ind : G.IsIndepSet S) :
    H.IsIndepSet (S.map e.toEquiv.toEmbedding) := by
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx; obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  exact fun adj => ind ha hb (fun eq => ne (congrArg e eq)) (e.map_adj_iff.mp adj)

/-- **Maximum-weight independent set on the original vertices.** For any supplied
circle-graph representation and arbitrary signed or nonnegative ordered weights, the
returned labeled set is independent, its actual price is the reported value, and it
dominates every independent competitor in the given graph.

Source: Bonsma and Breuer, [p. 3 and §5](https://arxiv.org/pdf/0808.3881v2#page=9), for the
independent-set interpretation of weighted planar matchings. -/
theorem solveGraph_spec (rep : G ≃g crossingGraph D.chord) (w : ι → W) :
    let z := solveGraph D rep w
    G.IsIndepSet z.2 ∧ z.1 = ∑ x ∈ z.2, w x ∧
      ∀ S : Finset ι, G.IsIndepSet S → ∑ x ∈ S, w x ≤ z.1 := by
  obtain ⟨ind,val,best⟩ := solve_spec D (fun c => w (rep.symm c))
  refine ⟨map_independent rep.symm ind,?_,?_⟩
  · change _ = ∑ x ∈ Finset.map rep.symm.toEquiv.toEmbedding _, w x
    rw [sum_map]; exact val
  · intro S hi
    exact best.2 ⟨S.map rep.toEquiv.toEmbedding,map_independent rep hi,by simp⟩

end LinearChordDiagram.IndependentSet
