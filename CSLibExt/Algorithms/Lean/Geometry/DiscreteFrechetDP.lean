/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.DiscreteFrechet
public import Mathlib.Order.MinMax

/-!
# The two-predecessor recurrence for discrete Fréchet distance

In a grid with a weight at each cell, a walk advances exactly one coordinate by one at each
step. Its bottleneck is the largest weight it visits, including both endpoints. The recurrence
for the least bottleneck only uses the two non-diagonal predecessors. At the first row or column
there is only one predecessor, and at the origin the value is the weight of that cell.

The recurrence itself is a specification, not a bound on the cost of recursive evaluation.

## References

* Sariel Har-Peled, *Geometric Approximation Algorithms*, revised Chapter 33,
  [Fréchet distance: How to walk your dog](https://sarielhp.org/book/chapters/frechet.pdf),
  §33.1.2.1 and Lemma 33.1.3.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.DiscreteFrechetDP

/-- A walk from `(0, 0)` to `(i, j)`, with only unit advances in one coordinate per step. -/
inductive Walk : ℕ → ℕ → Type
  | start : Walk 0 0
  | advanceFirst {i j : ℕ} : Walk i j → Walk (i + 1) j
  | advanceSecond {i j : ℕ} : Walk i j → Walk i (j + 1)

variable {α : Type*} [LinearOrder α]

/-- The maximum weight of the visited cells, including the weight at the origin. -/
def Walk.bottleneck (weight : ℕ → ℕ → α) : {i j : ℕ} → Walk i j → α
  | _, _, .start => weight 0 0
  | _, _, @Walk.advanceFirst i j p => max (weight (i + 1) j) (p.bottleneck weight)
  | _, _, @Walk.advanceSecond i j p => max (weight i (j + 1)) (p.bottleneck weight)

/-- The optimal bottleneck recurrence at zero-based coordinates. At an interior cell, take the
maximum of the cell's weight and the smaller of the two predecessor values. The origin has its
own weight, and a boundary cell uses its only predecessor. -/
def recurrence (weight : ℕ → ℕ → α) : (i j : ℕ) → α
  | 0, 0 => weight 0 0
  | i + 1, 0 => max (weight (i + 1) 0) (recurrence weight i 0)
  | 0, j + 1 => max (weight 0 (j + 1)) (recurrence weight 0 j)
  | i + 1, j + 1 =>
      max (weight (i + 1) (j + 1)) (min (recurrence weight i (j + 1)) (recurrence weight (i + 1) j))
termination_by i j => i + j

/-- The recurrence is a lower bound for the bottleneck of any valid walk to the cell. -/
theorem recurrence_le_bottleneck (weight : ℕ → ℕ → α) {i j : ℕ} (p : Walk i j) :
    recurrence weight i j ≤ p.bottleneck weight := by
  induction p with
  | start => simp [recurrence, Walk.bottleneck]
  | @advanceFirst i j p ih =>
      change recurrence weight (i + 1) j ≤ max (weight (i + 1) j) (p.bottleneck weight)
      cases j with
      | zero =>
          rw [recurrence]
          exact max_le_max le_rfl ih
      | succ j =>
          rw [recurrence]
          exact max_le_max le_rfl ((min_le_left _ _).trans ih)
  | @advanceSecond i j p ih =>
      change recurrence weight i (j + 1) ≤ max (weight i (j + 1)) (p.bottleneck weight)
      cases i with
      | zero =>
          rw [recurrence]
          exact max_le_max le_rfl ih
      | succ i =>
          rw [recurrence]
          exact max_le_max le_rfl ((min_le_right _ _).trans ih)

/-- Some valid walk attains the recurrence value. At an interior cell, extend a walk to a
predecessor of least value; ties may be broken either way. -/
theorem exists_optimal_walk (weight : ℕ → ℕ → α) :
    (i j : ℕ) → ∃ p : Walk i j, p.bottleneck weight = recurrence weight i j
  | 0, 0 => ⟨.start, by simp [Walk.bottleneck, recurrence]⟩
  | i + 1, 0 => by
      obtain ⟨p, hp⟩ := exists_optimal_walk weight i 0
      refine ⟨.advanceFirst p, ?_⟩
      rw [Walk.bottleneck, hp, recurrence]
  | 0, j + 1 => by
      obtain ⟨p, hp⟩ := exists_optimal_walk weight 0 j
      refine ⟨.advanceSecond p, ?_⟩
      rw [Walk.bottleneck, hp, recurrence]
  | i + 1, j + 1 => by
      rcases le_total (recurrence weight i (j + 1)) (recurrence weight (i + 1) j) with h | h
      · obtain ⟨p, hp⟩ := exists_optimal_walk weight i (j + 1)
        refine ⟨.advanceFirst p, ?_⟩
        rw [Walk.bottleneck, hp, recurrence, min_eq_left h]
      · obtain ⟨p, hp⟩ := exists_optimal_walk weight (i + 1) j
        refine ⟨.advanceSecond p, ?_⟩
        rw [Walk.bottleneck, hp, recurrence, min_eq_right h]
termination_by i j => i + j

/-- The preceding cell of an optimal walk, as recorded in the table. -/
inductive Predecessor where
  | origin
  | first
  | second
  deriving DecidableEq

/-- The bottleneck value and a predecessor attaining it at a grid cell. -/
structure Entry (α : Type*) where
  value : α
  predecessor : Predecessor
  deriving DecidableEq

/-- Look up a row-major cell, using the origin weight as a default for an unwritten cell. -/
def atCell (weight : ℕ → ℕ → α) (width : ℕ) (data : Array (Entry α))
    (i j : ℕ) : Entry α :=
  data[i * width + j]?.getD ⟨weight 0 0, .origin⟩

/-- Compute one cell from the already written predecessors. Prefer the first on a tie. -/
def nextEntry (weight : ℕ → ℕ → α) (width : ℕ) (data : Array (Entry α)) :
    ℕ → ℕ → Entry α
  | 0, 0 => ⟨weight 0 0, .origin⟩
  | i + 1, 0 => ⟨max (weight (i + 1) 0) (atCell weight width data i 0).value, .first⟩
  | 0, j + 1 => ⟨max (weight 0 (j + 1)) (atCell weight width data 0 j).value, .second⟩
  | i + 1, j + 1 =>
      let u := (atCell weight width data i (j + 1)).value
      let v := (atCell weight width data (i + 1) j).value
      if u ≤ v then ⟨max (weight (i + 1) (j + 1)) u, .first⟩
      else ⟨max (weight (i + 1) (j + 1)) v, .second⟩

/-- Append a prefix of row `i` to `before`, which holds the preceding full rows. -/
def fillRow (weight : ℕ → ℕ → α) (width i : ℕ) (before : Array (Entry α)) :
    ℕ → Array (Entry α)
  | 0 => before
  | j + 1 =>
      let data := fillRow weight width i before j
      data.push (nextEntry weight width data i j)

/-- The row-major bottleneck table for `height` rows and `width` columns. Each entry stores a
value and the direction of a predecessor. Each cell uses only entries already appended, with
first-coordinate predecessors preferred on ties. This definition does not run the recursive
`recurrence` at each cell. -/
def table (weight : ℕ → ℕ → α) (width : ℕ) : ℕ → Array (Entry α)
  | 0 => #[]
  | i + 1 => fillRow weight width i (table weight width i) width

private theorem fillRow_size (weight : ℕ → ℕ → α) (width i : ℕ) (before : Array (Entry α))
    (cols : ℕ) : (fillRow weight width i before cols).size = before.size + cols := by
  induction cols with
  | zero => simp [fillRow]
  | succ cols ih => simp [fillRow, ih, Nat.add_assoc]

/-- The table has exactly one entry per cell, including in empty rectangles. -/
theorem table_size (weight : ℕ → ℕ → α) (width height : ℕ) :
    (table weight width height).size = height * width := by
  induction height with
  | zero => simp [table]
  | succ height ih => simp [table, fillRow_size, ih, Nat.succ_mul]

/-- Read a cell of the row-major table, returning `none` outside the specified rectangle. -/
def tableEntry (weight : ℕ → ℕ → α) (height width i j : ℕ) : Option (Entry α) :=
  if i < height ∧ j < width then (table weight width height)[i * width + j]? else none

/-- Follow stored predecessor directions in an existing row-major table, taking the unique
valid step at either boundary. -/
def traceBack (weight : ℕ → ℕ → α) (width : ℕ) (data : Array (Entry α)) :
    (i j : ℕ) → Walk i j
  | 0, 0 => .start
  | i + 1, 0 => .advanceFirst (traceBack weight width data i 0)
  | 0, j + 1 => .advanceSecond (traceBack weight width data 0 j)
  | i + 1, j + 1 =>
      if (atCell weight width data (i + 1) (j + 1)).predecessor = .second then
        .advanceSecond (traceBack weight width data (i + 1) j)
      else .advanceFirst (traceBack weight width data i (j + 1))
termination_by i j => i + j

/-- Reconstruct a walk to `(i, j)` by following the predecessors from one table pass. -/
def reconstruct (weight : ℕ → ℕ → α) (i j : ℕ) : Walk i j :=
  traceBack weight (j + 1) (table weight (j + 1) (i + 1)) i j

private def referenceEntry (weight : ℕ → ℕ → α) : ℕ → ℕ → Entry α
  | 0, 0 => ⟨weight 0 0, .origin⟩
  | i + 1, 0 => ⟨max (weight (i + 1) 0) (recurrence weight i 0), .first⟩
  | 0, j + 1 => ⟨max (weight 0 (j + 1)) (recurrence weight 0 j), .second⟩
  | i + 1, j + 1 =>
      let u := recurrence weight i (j + 1)
      let v := recurrence weight (i + 1) j
      if u ≤ v then ⟨max (weight (i + 1) (j + 1)) u, .first⟩
      else ⟨max (weight (i + 1) (j + 1)) v, .second⟩

private theorem referenceEntry_value (weight : ℕ → ℕ → α) (i j : ℕ) :
    (referenceEntry weight i j).value = recurrence weight i j := by
  cases i with
  | zero => cases j <;> simp only [referenceEntry, recurrence]
  | succ i =>
      cases j with
      | zero => simp only [referenceEntry, recurrence]
      | succ j =>
          simp only [referenceEntry, recurrence]
          split
          · rename_i h; rw [min_eq_left h]
          · rename_i h; rw [min_eq_right (le_of_not_ge h)]

private def PrefixCorrect (weight : ℕ → ℕ → α) (width row cols : ℕ)
    (data : Array (Entry α)) : Prop :=
  data.size = row * width + cols ∧
    ∀ i j, j < width → (i < row ∨ i = row ∧ j < cols) →
      data[i * width + j]? = some (referenceEntry weight i j)

private theorem prefix_at_value {weight : ℕ → ℕ → α} {width row cols : ℕ}
    {data : Array (Entry α)} (h : PrefixCorrect weight width row cols data)
    {i j : ℕ} (hj : j < width) (hi : i < row ∨ i = row ∧ j < cols) :
    (atCell weight width data i j).value = recurrence weight i j := by
  rw [atCell, h.2 i j hj hi, Option.getD_some, referenceEntry_value]

private theorem nextEntry_eq_reference {weight : ℕ → ℕ → α} {width i j : ℕ}
    {data : Array (Entry α)} (h : PrefixCorrect weight width i j data) (hj : j < width) :
    nextEntry weight width data i j = referenceEntry weight i j := by
  cases i with
  | zero =>
      cases j with
      | zero => rfl
      | succ j =>
          simp only [nextEntry, referenceEntry]
          rw [prefix_at_value h (i := 0) (j := j) (by omega) (Or.inr ⟨rfl, by omega⟩)]
  | succ i =>
      cases j with
      | zero =>
          simp only [nextEntry, referenceEntry]
          rw [prefix_at_value h hj (Or.inl (Nat.lt_succ_self i))]
      | succ j =>
          simp only [nextEntry, referenceEntry]
          rw [prefix_at_value h hj (Or.inl (Nat.lt_succ_self i)),
            prefix_at_value h (i := i + 1) (j := j) (by omega) (Or.inr ⟨rfl, by omega⟩)]

private theorem prefix_push {weight : ℕ → ℕ → α} {width row cols : ℕ}
    {data : Array (Entry α)} (h : PrefixCorrect weight width row cols data) (hc : cols < width) :
    PrefixCorrect weight width row (cols + 1)
      (data.push (nextEntry weight width data row cols)) := by
  refine ⟨by simp [h.1, Nat.add_assoc], ?_⟩
  intro i j hj hpos
  by_cases he : i = row ∧ j = cols
  · obtain ⟨rfl, rfl⟩ := he
    rw [← h.1, Array.getElem?_push_size, nextEntry_eq_reference h hc]
  · have hb : i < row ∨ i = row ∧ j < cols := by omega
    have hlt : i * width + j < data.size := by
      rw [h.1]
      rcases hb with hb | ⟨rfl, hb⟩
      · have hmul := Nat.mul_le_mul_right width (show i + 1 ≤ row by omega)
        rw [Nat.succ_mul] at hmul
        omega
      · omega
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hlt)]
    exact h.2 i j hj hb

private theorem fillRow_correct {weight : ℕ → ℕ → α} {width row : ℕ}
    {before : Array (Entry α)} (h : PrefixCorrect weight width row 0 before)
    (cols : ℕ) (hc : cols ≤ width) :
    PrefixCorrect weight width row cols (fillRow weight width row before cols) := by
  induction cols with
  | zero => exact h
  | succ cols ih =>
      rw [fillRow]
      exact prefix_push (ih (by omega)) (by omega)

private theorem table_correct (weight : ℕ → ℕ → α) (width height : ℕ) :
    PrefixCorrect weight width height 0 (table weight width height) := by
  induction height with
  | zero =>
      refine ⟨by simp [table], ?_⟩
      intro i j _ h
      omega
  | succ height ih =>
      have h := fillRow_correct ih width le_rfl
      rw [table]
      refine ⟨by simpa only [Nat.succ_mul, Nat.add_zero] using h.1, ?_⟩
      intro i j hj hi
      exact h.2 i j hj (by omega)

/-- Every in-bounds table entry contains the optimum bottleneck recurrence value. -/
theorem tableEntry_value (weight : ℕ → ℕ → α) {height width i j : ℕ}
    (hi : i < height) (hj : j < width) :
    (tableEntry weight height width i j).map Entry.value = some (recurrence weight i j) := by
  have h := (table_correct weight width height).2 i j hj (Or.inl hi)
  simp [tableEntry, hi, hj, h, referenceEntry_value]

private theorem atCell_table (weight : ℕ → ℕ → α) {width height i j : ℕ}
    (hi : i < height) (hj : j < width) :
    atCell weight width (table weight width height) i j = referenceEntry weight i j := by
  rw [atCell, (table_correct weight width height).2 i j hj (Or.inl hi), Option.getD_some]

private theorem traceBack_bottleneck (weight : ℕ → ℕ → α) (width height : ℕ) :
    (i j : ℕ) → i < height → j < width →
      (traceBack weight width (table weight width height) i j).bottleneck weight =
        recurrence weight i j
  | 0, 0, _, _ => by rw [traceBack, Walk.bottleneck, recurrence]
  | i + 1, 0, hi, hj => by
      rw [traceBack, Walk.bottleneck, traceBack_bottleneck weight width height i 0 (by omega) hj,
        recurrence]
  | 0, j + 1, hi, hj => by
      rw [traceBack, Walk.bottleneck, traceBack_bottleneck weight width height 0 j hi (by omega),
        recurrence]
  | i + 1, j + 1, hi, hj => by
      rw [traceBack, atCell_table weight hi hj]
      by_cases h : recurrence weight i (j + 1) ≤ recurrence weight (i + 1) j
      · have hs : (referenceEntry weight (i + 1) (j + 1)).predecessor ≠ .second := by
          simp [referenceEntry, h]
        rw [ite_eq_right hs, Walk.bottleneck,
          traceBack_bottleneck weight width height i (j + 1) (by omega) hj,
          recurrence, min_eq_left h]
      · have hs : (referenceEntry weight (i + 1) (j + 1)).predecessor = .second := by
          simp [referenceEntry, h]
        rw [ite_eq_left hs, Walk.bottleneck,
          traceBack_bottleneck weight width height (i + 1) j hi (by omega),
          recurrence, min_eq_right (le_of_not_ge h)]
termination_by i j _ _ => i + j

/-- The reconstructed walk attains the recurrence value at its endpoint. -/
theorem reconstruct_bottleneck (weight : ℕ → ℕ → α) (i j : ℕ) :
    (reconstruct weight i j).bottleneck weight = recurrence weight i j :=
  traceBack_bottleneck weight (j + 1) (i + 1) i j (Nat.lt_succ_self i) (Nat.lt_succ_self j)

private def Walk.position : {i j : ℕ} → Walk i j → ℕ → ℕ × ℕ
  | _, _, .start, _ => (0, 0)
  | _, _, @Walk.advanceFirst i j p, k =>
      if k ≤ i + j then p.position k else (i + 1, j)
  | _, _, @Walk.advanceSecond i j p, k =>
      if k ≤ i + j then p.position k else (i, j + 1)

private theorem Walk.position_zero {i j : ℕ} (p : Walk i j) : p.position 0 = (0, 0) := by
  induction p with
  | start => rfl
  | advanceFirst _ ih => simp [position, ih]
  | advanceSecond _ ih => simp [position, ih]

private theorem Walk.position_end {i j : ℕ} (p : Walk i j) : p.position (i + j) = (i, j) := by
  cases p with
  | start => rfl
  | @advanceFirst i j p =>
      simp [position, show ¬ (i + 1 + j ≤ i + j) by omega]
  | @advanceSecond i j p =>
      simp [position, show ¬ (i + (j + 1) ≤ i + j) by omega]

private theorem Walk.position_bounds {i j : ℕ} (p : Walk i j) (k : ℕ) :
    (p.position k).1 ≤ i ∧ (p.position k).2 ≤ j := by
  induction p with
  | start => simp [position]
  | @advanceFirst i j p ih =>
      by_cases hk : k ≤ i + j
      · simpa only [position, ite_eq_left hk] using
          And.intro (ih.1.trans (Nat.le_succ i)) ih.2
      · simp [position, hk]
  | @advanceSecond i j p ih =>
      by_cases hk : k ≤ i + j
      · simpa only [position, ite_eq_left hk] using
          And.intro ih.1 (ih.2.trans (Nat.le_succ j))
      · simp [position, hk]

private theorem Walk.position_step {i j k : ℕ} (p : Walk i j) (hk : k < i + j) :
    ((p.position (k + 1)).1 = (p.position k).1 + 1 ∧
      (p.position (k + 1)).2 = (p.position k).2) ∨
    ((p.position (k + 1)).1 = (p.position k).1 ∧
      (p.position (k + 1)).2 = (p.position k).2 + 1) := by
  induction p with
  | start => omega
  | @advanceFirst i j p ih =>
      by_cases hb : k < i + j
      · simpa only [position, ite_eq_left hb.le, ite_eq_left (by omega : k + 1 ≤ i + j)]
          using ih hb
      · have he : k = i + j := by omega
        left
        simp [position, he, p.position_end, show ¬ (i + j + 1 ≤ i + j) by omega]
  | @advanceSecond i j p ih =>
      by_cases hb : k < i + j
      · simpa only [position, ite_eq_left hb.le, ite_eq_left (by omega : k + 1 ≤ i + j)]
          using ih hb
      · have he : k = i + j := by omega
        right
        simp [position, he, p.position_end, show ¬ (i + j + 1 ≤ i + j) by omega]

private theorem Walk.position_weight_le (weight : ℕ → ℕ → α) {i j : ℕ} (p : Walk i j)
    (k : ℕ) : weight (p.position k).1 (p.position k).2 ≤ p.bottleneck weight := by
  induction p with
  | start => rfl
  | @advanceFirst i j p ih =>
      by_cases hk : k ≤ i + j
      · simpa only [position, ite_eq_left hk, bottleneck] using
          ih.trans (le_max_right (weight (i + 1) j) (p.bottleneck weight))
      · simp only [position, ite_eq_right hk, bottleneck]
        exact le_max_left _ _
  | @advanceSecond i j p ih =>
      by_cases hk : k ≤ i + j
      · simpa only [position, ite_eq_left hk, bottleneck] using
          ih.trans (le_max_right (weight i (j + 1)) (p.bottleneck weight))
      · simp only [position, ite_eq_right hk, bottleneck]
        exact le_max_left _ _

private theorem recurrence_le_first (weight : ℕ → ℕ → α) (i j : ℕ) {b : α}
    (hw : weight (i + 1) j ≤ b) (hp : recurrence weight i j ≤ b) :
    recurrence weight (i + 1) j ≤ b := by
  cases j with
  | zero => rw [recurrence]; exact max_le hw hp
  | succ j => rw [recurrence]; exact max_le hw ((min_le_left _ _).trans hp)

private theorem recurrence_le_second (weight : ℕ → ℕ → α) (i j : ℕ) {b : α}
    (hw : weight i (j + 1) ≤ b) (hp : recurrence weight i j ≤ b) :
    recurrence weight i (j + 1) ≤ b := by
  cases i with
  | zero => rw [recurrence]; exact max_le hw hp
  | succ i => rw [recurrence]; exact max_le hw ((min_le_right _ _).trans hp)

private abbrev FinTrace (n m : ℕ) := Fin (n + m + 1) → Fin (n + 1) × Fin (m + 1)

private def ValidTrace {n m : ℕ} (w : FinTrace n m) : Prop :=
  w 0 = (0, 0) ∧ w (Fin.last (n + m)) = (Fin.last n, Fin.last m) ∧
    ∀ t : Fin (n + m),
      ((w t.succ).1.val = (w t.castSucc).1.val + 1 ∧ (w t.succ).2 = (w t.castSucc).2) ∨
      ((w t.succ).1 = (w t.castSucc).1 ∧ (w t.succ).2.val = (w t.castSucc).2.val + 1)

private def Walk.toFinTrace {n m : ℕ} (w : Walk n m) : FinTrace n m :=
  fun t => (⟨(w.position t).1, Nat.lt_succ_of_le (w.position_bounds t).1⟩,
    ⟨(w.position t).2, Nat.lt_succ_of_le (w.position_bounds t).2⟩)

private theorem Walk.toFinTrace_valid {n m : ℕ} (w : Walk n m) : ValidTrace w.toFinTrace := by
  refine ⟨Prod.ext (Fin.ext ?_) (Fin.ext ?_), Prod.ext (Fin.ext ?_) (Fin.ext ?_), ?_⟩
  · exact congrArg Prod.fst w.position_zero
  · exact congrArg Prod.snd w.position_zero
  · exact congrArg Prod.fst w.position_end
  · exact congrArg Prod.snd w.position_end
  · intro t
    rcases w.position_step t.isLt with h | h
    · exact Or.inl ⟨h.1, Fin.ext h.2⟩
    · exact Or.inr ⟨Fin.ext h.1, h.2⟩

private theorem recurrence_le_of_trace {n m : ℕ} (weight : ℕ → ℕ → α)
    {w : FinTrace n m} (hw : ValidTrace w) {b : α}
    (hb : ∀ t, weight (w t).1.val (w t).2.val ≤ b) : recurrence weight n m ≤ b := by
  have h : ∀ k (hk : k < n + m + 1),
      recurrence weight (w ⟨k, hk⟩).1.val (w ⟨k, hk⟩).2.val ≤ b := by
    intro k
    induction k with
    | zero =>
        intro hk
        change recurrence weight (w 0).1.val (w 0).2.val ≤ b
        have h0 := hb 0
        rw [hw.1] at h0 ⊢
        change recurrence weight 0 0 ≤ b
        rw [recurrence]
        exact h0
    | succ k ih =>
        intro hk
        let t : Fin (n + m) := ⟨k, by omega⟩
        have prev := ih (by omega)
        change recurrence weight (w t.castSucc).1.val (w t.castSucc).2.val ≤ b at prev
        have curr := hb t.succ
        change recurrence weight (w t.succ).1.val (w t.succ).2.val ≤ b
        rcases hw.2.2 t with hs | hs
        · rw [hs.1, hs.2] at curr ⊢
          exact recurrence_le_first weight _ _ curr prev
        · rw [hs.1, hs.2] at curr ⊢
          exact recurrence_le_second weight _ _ curr prev
  have hend := h (n + m) (Nat.lt_succ_self _)
  change recurrence weight (w (Fin.last (n + m))).1.val (w (Fin.last (n + m))).2.val ≤ b at hend
  rw [hw.2.1] at hend
  exact hend

/-- Distance weights for two finite sequences, extended outside their rectangle by clamping each
index to the corresponding last element. Valid table and walk indices never use that extension. -/
def curveWeight {X : Type*} [MetricSpace X] {n m : ℕ}
    (p : Fin (n + 1) → X) (q : Fin (m + 1) → X) (i j : ℕ) : ℝ :=
  dist (p ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩)
    (q ⟨min j m, Nat.lt_succ_of_le (min_le_right _ _)⟩)

private theorem curveWeight_fin {X : Type*} [MetricSpace X] {n m : ℕ}
    (p : Fin (n + 1) → X) (q : Fin (m + 1) → X) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    curveWeight p q i.val j.val = dist (p i) (q j) := by
  have hi : ⟨min i.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩ = i :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  have hj : ⟨min j.val m, Nat.lt_succ_of_le (min_le_right _ _)⟩ = j :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
  rw [curveWeight, hi, hj]

/-- The two-predecessor recurrence computes the existing discrete Fréchet distance. The walk
returned by the table supplies an attaining finite trace; conversely the recurrence is bounded
above by the bottleneck of every valid finite trace. -/
theorem recurrence_eq_discreteFrechet {X : Type*} [MetricSpace X] {n m : ℕ}
    (p : Fin (n + 1) → X) (q : Fin (m + 1) → X) :
    recurrence (curveWeight p q) n m = discreteFrechet p q := by
  classical
  let path := reconstruct (curveWeight p q) n m
  let z := path.toFinTrace
  let traces := (Finset.univ : Finset (FinTrace n m)).filter ValidTrace
  let leash (w : FinTrace n m) :=
    Finset.univ.sup' Finset.univ_nonempty fun t => dist (p (w t).1) (q (w t).2)
  have hz : z ∈ traces :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, path.toFinTrace_valid⟩
  have hne : traces.Nonempty := ⟨z, hz⟩
  have hdist : discreteFrechet p q = traces.inf' hne leash := by
    unfold discreteFrechet
    dsimp only
    apply Finset.inf'_congr
    · ext w
      simp [traces, ValidTrace]
    · intro w _
      rfl
  rw [hdist]
  apply le_antisymm
  · apply Finset.le_inf' hne leash
    intro w hw
    apply recurrence_le_of_trace (curveWeight p q) (Finset.mem_filter.mp hw).2
    intro t
    rw [curveWeight_fin]
    exact Finset.le_sup' (fun u : Fin (n + m + 1) => dist (p (w u).1) (q (w u).2))
      (Finset.mem_univ t)
  · refine (Finset.inf'_le leash hz).trans ?_
    rw [← reconstruct_bottleneck (curveWeight p q) n m]
    apply Finset.sup'_le Finset.univ_nonempty
    intro t _
    rw [← curveWeight_fin p q (z t).1 (z t).2]
    exact path.position_weight_le (curveWeight p q) t

/-- Compute the optimum value and an attaining walk to `(i, j)` from a single table pass. The
result reads the final entry and follows the predecessor directions in that same table. -/
def solve (weight : ℕ → ℕ → α) (i j : ℕ) : α × Walk i j :=
  let data := table weight (j + 1) (i + 1)
  ((atCell weight (j + 1) data i j).value, traceBack weight (j + 1) data i j)

/-- The reported value and the bottleneck of the reported walk both equal the optimum. -/
theorem solve_correct (weight : ℕ → ℕ → α) (i j : ℕ) :
    (solve weight i j).1 = recurrence weight i j ∧
      (solve weight i j).2.bottleneck weight = recurrence weight i j := by
  refine ⟨?_, reconstruct_bottleneck weight i j⟩
  change (atCell weight (j + 1) (table weight (j + 1) (i + 1)) i j).value = _
  rw [atCell_table weight (Nat.lt_succ_self i) (Nat.lt_succ_self j), referenceEntry_value]

/-- **Discrete Fréchet distance by dynamic programming.** For two nonempty sequences `p` and
`q` of lengths `n + 1` and `m + 1` in a metric space, give cell `(i, j)` the distance between
`p i` and `q j`. At the origin the bottleneck is the cell's weight. At every other cell it is
the maximum of that weight and the least value over the available first- and second-coordinate
predecessors, without a diagonal predecessor. The table stores these values and the direction
of a minimizing predecessor. `solve` reads the final value and follows those directions to
return a one-coordinate-at-a-time walk whose bottleneck equals the existing `discreteFrechet`
distance, as does the reported value.

Source: Sariel Har-Peled, *Fréchet distance: How to walk your dog*, §33.1.2.1 and Lemma 33.1.3. -/
theorem solve_discreteFrechet {X : Type*} [MetricSpace X] {n m : ℕ}
    (p : Fin (n + 1) → X) (q : Fin (m + 1) → X) :
    (solve (curveWeight p q) n m).1 = discreteFrechet p q ∧
      (solve (curveWeight p q) n m).2.bottleneck (curveWeight p q) = discreteFrechet p q := by
  rw [← recurrence_eq_discreteFrechet]
  exact solve_correct (curveWeight p q) n m

/-- Count the unit advances in a walk, excluding its start cell. -/
def Walk.steps : {i j : ℕ} → Walk i j → ℕ
  | _, _, .start => 0
  | _, _, .advanceFirst w => w.steps + 1
  | _, _, .advanceSecond w => w.steps + 1

/-- Each valid walk to `(i, j)` has exactly `i + j` steps. -/
theorem Walk.steps_eq {i j : ℕ} (w : Walk i j) : w.steps = i + j := by
  induction w with
  | start => rfl
  | advanceFirst _ ih => simp only [steps, ih]; omega
  | advanceSecond _ ih => simp only [steps, ih, Nat.add_assoc]

/-- Work in the unit-cell model: charge one transition per appended table cell and one hop per
reconstructed step. For two nonempty sequences of lengths `i + 1` and `j + 1`, their sum is at
most twice the number of cells. This does not count bit complexity or measure wall-clock time. -/
theorem solve_cell_steps_le (weight : ℕ → ℕ → α) (i j : ℕ) :
    (table weight (j + 1) (i + 1)).size + (solve weight i j).2.steps ≤
      2 * ((i + 1) * (j + 1)) := by
  rw [table_size, Walk.steps_eq]
  simp only [Nat.succ_mul, Nat.mul_succ]
  omega

end Cslib.Algorithms.Lean.Geometry.DiscreteFrechetDP
