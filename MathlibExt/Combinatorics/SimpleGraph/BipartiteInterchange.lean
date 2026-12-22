/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Combinatorics.GaleRyser
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sort

/-!
# Ryser interchanges between bipartite realizations

Row and column labels are fixed throughout. A row is represented by its set of occupied
columns: no parallel edges can be introduced. A legal script must use genuine checkerboards
on every intermediate board, not merely preserve its margins at the endpoints.

`connect_spec` constructs a bounded path through the canonical board for the common
margins. `graph_degree_iff` identifies the components with the labeled bipartite degree
fibers, and `gale_ryser_component` identifies which sorted margin classes are nonempty.
-/
namespace SimpleGraph.RyserInterchange
open Finset
variable {R C : Type*}

/-- **Labeled binary board.** Each row is the finite set of its occupied columns, or
equivalently its neighborhood on the opposite side of a bipartite graph.

Source: Brualdi, Kiernan, Meyer and Schroeder, [*On the t-Term Rank of a Matrix*, §1, pp. 2–3](https://arxiv.org/pdf/1011.5870v1#page=3), the fixed-margin class. -/
public abbrev Board (R C : Type*) := R → Finset C

/-- **Ordered rectangle of an interchange.** The first pair specifies two rows; the
second specifies the column to remove and the column to insert in the first row. The
second row performs the opposite exchange.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), the two checkerboards. -/
public abbrev Move (R C : Type*) := (R × R) × (C × C)

variable [DecidableEq R] [DecidableEq C]

/-- **Legal interchange.** The two occupied diagonal cells and the two empty
antidiagonal cells must have the stated pattern. In particular both rows and both columns
are distinct; reversing the column pair describes the reverse interchange.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), definition of an interchange. -/
@[expose] public def Legal (A : Board R C) (m : Move R C) : Prop :=
  m.2.1 ∈ A m.1.1 ∧ m.2.2 ∉ A m.1.1 ∧ m.2.2 ∈ A m.1.2 ∧ m.2.1 ∉ A m.1.2

/-- **Applying a rectangle.** Replace the two indicated memberships in each selected
row, retaining all other entries. Scripts check legality before using this operation.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6). -/
@[expose] public def turn (A : Board R C) (m : Move R C) (i : R) : Finset C :=
  if i = m.1.1 then insert m.2.2 ((A i).erase m.2.1)
  else if i = m.1.2 then insert m.2.1 ((A i).erase m.2.2) else A i

/-- **Undoing a rectangle.** Keep its row order and exchange the two named columns.

Source: Brualdi et al., [§2, pp. 6–7](https://arxiv.org/pdf/1011.5870v1#page=7), reversibility. -/
@[expose] public def undo (m : Move R C) : Move R C := (m.1, (m.2.2, m.2.1))

omit [DecidableEq R] [DecidableEq C] in
private lemma rect_ne {A : Board R C} {m} (h : Legal A m) : m.1.1 ≠ m.1.2 ∧ m.2.1 ≠ m.2.2 := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨fun eq => d (eq ▸ a), fun eq => b (eq ▸ a)⟩

private lemma undo_ok {A : Board R C} {m} (h : Legal A m) : Legal (turn A m) (undo m) := by
  obtain ⟨rs, xy⟩ := rect_ne h; obtain ⟨a, b, c, d⟩ := h
  simp [Legal, turn, undo, rs.symm, xy, xy.symm]
private lemma undo_turn {A : Board R C} {m} (h : Legal A m) : turn (turn A m) (undo m) = A := by
  obtain ⟨rs, xy⟩ := rect_ne h; obtain ⟨a, b, c, d⟩ := h; funext i; ext j
  by_cases r : i = m.1.1 <;> by_cases s : i = m.1.2 <;>
    by_cases x : j = m.2.1 <;> by_cases y : j = m.2.2 <;>
    simp_all [turn, undo]

/-- **Residual column degree.** Count the rows of an active set containing the specified
column. For the full row set these are precisely the labeled column sums.

Source: Brualdi et al., [§1, pp. 2–3](https://arxiv.org/pdf/1011.5870v1#page=2), row and column sums; the restriction to active rows is used for the construction here. -/
@[expose] public def column (A : Board R C) (U : Finset R) (j : C) :=
  (U.filter fun i => j ∈ A i).card

/-- **Equal labeled margins.** Equality is entry by entry in both degree vectors. It is
not enough for the sorted degree multisets to coincide.

Source: Brualdi et al., [§1, p. 3](https://arxiv.org/pdf/1011.5870v1#page=3), the class of binary matrices with prescribed row and column sums. -/
@[expose] public def SameMargins [Fintype R] (A B : Board R C) : Prop :=
  (∀ i, (A i).card = (B i).card) ∧ ∀ j, column A univ j = column B univ j

private lemma repl_card {D : Type*} [DecidableEq D] {L : Finset D} {a b : D}
    (yes : a ∈ L) (no : b ∉ L) :
    (insert b (L.erase a)).card = L.card := by
  rw [card_insert_of_notMem (fun m => no (mem_of_mem_erase m)), card_erase_add_one yes]

/-- **All row sizes survive a legal interchange.** The two changed rows each lose and
gain one occupied cell; the other rows are not edited.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), interchanges in a fixed-margin class. -/
public theorem turn_row {A : Board R C} {m} (h : Legal A m) (i : R) :
    (turn A m i).card = (A i).card := by
  unfold turn; split_ifs with r s
  · subst i; exact repl_card h.1 h.2.1
  · subst i; exact repl_card h.2.2.1 h.2.2.2
  · rfl

omit [DecidableEq R] in
private lemma col_eq_sum (A : Board R C) (U : Finset R) (j : C) :
    column A U j = ∑ i ∈ U, if j ∈ A i then 1 else 0 := by rw [← sum_filter]; simp [column]

/-- **Residual degrees are preserved on active rows.** If both rows of a legal interchange
belong to `U`, all column counts computed in `U` are unchanged. Earlier frozen rows need
not be included in the residual degree comparison.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6); the active-row variant is derived here. -/
public theorem turn_column {A : Board R C} {m} (h : Legal A m) {U : Finset R}
    (r : m.1.1 ∈ U) (s : m.1.2 ∈ U) (j : C) : column (turn A m) U j = column A U j := by
  obtain ⟨ne, xy⟩ := rect_ne h
  let K := (U.erase m.1.1).erase m.1.2
  have sum2 (f : R → ℕ) : ∑ i ∈ U, f i = (∑ i ∈ K, f i) + f m.1.2 + f m.1.1 := by
    rw [← sum_erase_add U f r, ← sum_erase_add (U.erase m.1.1) f (mem_erase.mpr ⟨ne.symm, s⟩)]
  rw [col_eq_sum, col_eq_sum, sum2, sum2 (fun i => if j ∈ A i then 1 else 0)]
  have rest : (∑ i ∈ K, if j ∈ turn A m i then 1 else 0) = ∑ i ∈ K, if j ∈ A i then 1 else 0 := by
    apply sum_congr rfl; intro i im
    have a := (mem_erase.mp (mem_erase.mp im).2).1; have b := (mem_erase.mp im).1
    simp [turn, a, b]
  rw [rest]; obtain ⟨a, b, c, d⟩ := h
  by_cases eq : j = m.2.1 <;> by_cases eq' : j = m.2.2 <;> simp_all [turn, Ne.symm ne]

/-- **Legal scripts.** Every intermediate board must show the required checkerboard.
The end board is compared on its original row and column labels.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), sequences of interchanges. -/
@[expose] public def Script (A : Board R C) : List (Move R C) → Board R C → Prop
  | [], B => A = B
  | m :: ms, B => Legal A m ∧ Script (turn A m) ms B

private lemma join {A B D : Board R C} {l k} (p : Script A l B) (q : Script B k D) :
    Script A (l ++ k) D := by
  induction l generalizing A with | nil => exact p ▸ q | cons m l ih => exact ⟨p.1, ih p.2⟩
private lemma reverse_script {A B : Board R C} {l} (p : Script A l B) :
    Script B (l.reverse.map undo) A := by
  induction l generalizing A with
  | nil => exact p.symm
  | cons m l ih =>
    have back : Script (turn A m) [undo m] A := ⟨undo_ok p.1, undo_turn p.1⟩
    simpa using join (ih p.2) back

/-- **Scripts preserve the bipartite degree vectors.** In particular, differing margins
certify that no sequence of legal checkerboard replacements connects the two boards.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), fixed-margin classes. -/
public theorem script_margins [Fintype R] {A B : Board R C} {l} (p : Script A l B) :
    SameMargins A B := by
  induction l generalizing A with
  | nil => exact ⟨fun i => p ▸ rfl, fun j => p ▸ rfl⟩
  | cons m l ih =>
    have rest := ih p.2; exact ⟨fun i => (turn_row p.1 i).symm.trans (rest.1 i), fun j =>
      (turn_column p.1 (mem_univ _) (mem_univ _) j).symm.trans (rest.2 j)⟩

/-- **Greedy target support of a row.** Take its required number of columns from the
largest residual column sums. The supplied column order fixes ties uniformly for both
input realizations; labels are never permuted in the board itself.

Source: Brualdi et al., [§1, pp. 2–3](https://arxiv.org/pdf/1011.5870v1#page=3), for prescribed margins; this normal-form construction is proved here. -/
@[expose] public def target (cols : List C) (k : ℕ) (c : C → ℕ) : Finset C :=
  ((List.insertionSort (fun x y => c y ≤ c x) cols).take k).toFinset

private lemma target_spec (cols : List C) (nd : cols.Nodup) (full : ∀ j, j ∈ cols)
    (k : ℕ) (le : k ≤ cols.length) (c : C → ℕ) : (target cols k c).card = k ∧
    ∀ x ∉ target cols k c, ∀ y ∈ target cols k c, c x ≤ c y := by
  let cmp (x y : C) := c y ≤ c x
  let _ : DecidableRel cmp := fun x y => inferInstanceAs (Decidable (c y ≤ c x))
  let _ : Std.Total cmp := ⟨fun x y => le_total (c y) (c x)⟩
  let _ : IsTrans C cmp := ⟨fun _ _ _ h j => j.trans h⟩
  let l := List.insertionSort cmp cols
  have perm : l.Perm cols := List.perm_insertionSort ..
  have sorted : l.Pairwise cmp := List.pairwise_insertionSort cmp cols
  change (l.take k).toFinset.card = _ ∧ _
  constructor
  · rw [List.toFinset_card_of_nodup ((perm.nodup_iff.mpr nd).sublist (List.take_sublist ..)),
      List.length_take, perm.length_eq, Nat.min_eq_left le]
  · intro x hx y hy; have ym : y ∈ l.take k := List.mem_toFinset.mp hy
    have xn : x ∉ l.take k := fun mx => hx (List.mem_toFinset.mpr mx)
    have xm := perm.mem_iff.mpr (full x); have append := List.take_append_drop k l
    rw [← append] at xm sorted
    exact (List.pairwise_append.mp sorted).2.2 y ym x ((List.mem_append.mp xm).resolve_left xn)

omit [DecidableEq R] in
private lemma partner (A : Board R C) (U : Finset R) {r : R} (rm : r ∈ U) {x y : C}
    (rx : x ∈ A r) (ry : y ∉ A r) (le : column A U x ≤ column A U y) :
    ∃ s ∈ U, y ∈ A s ∧ x ∉ A s := by
  by_contra! no
  have sub : U.filter (fun s => y ∈ A s) ⊆ U.filter (fun s => x ∈ A s) := by
    intro i m; obtain ⟨im, iy⟩ := mem_filter.mp m; exact mem_filter.mpr ⟨im, no i im iy⟩
  have strict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
    intro eq; have m := eq.symm ▸ (mem_filter.mpr ⟨rm, rx⟩ : r ∈ U.filter fun s => x ∈ A s)
    exact ry (mem_filter.mp m).2⟩)
  exact (Nat.not_lt_of_ge le) strict

private def choices (r : R) (rows : List R) (cols : List C) : List (Move R C) :=
  rows.flatMap fun s => cols.flatMap fun x => cols.map fun y => ((r, s), (x, y))
omit [DecidableEq R] [DecidableEq C] in
private lemma choice_iff (r : R) (rows : List R) (cols : List C) (m : Move R C) :
    m ∈ choices r rows cols ↔ m.1.1 = r ∧ m.1.2 ∈ rows ∧ m.2.1 ∈ cols ∧ m.2.2 ∈ cols := by
  rcases m with ⟨⟨a, b⟩, x, y⟩; simp [choices]; grind
private def good (A : Board R C) (T : Finset C) (m : Move R C) : Bool := decide
  (m.2.1 ∈ A m.1.1 ∧ m.2.2 ∉ A m.1.1 ∧ m.2.2 ∈ A m.1.2 ∧ m.2.1 ∉ A m.1.2 ∧ m.2.1 ∉ T ∧ m.2.2 ∈ T)
omit [DecidableEq R] in
private lemma good_iff (A : Board R C) (T : Finset C) (m : Move R C) :
    good A T m = true ↔ Legal A m ∧ m.2.1 ∉ T ∧ m.2.2 ∈ T := by simp [good, Legal, and_assoc]

private lemma progress (r : R) (rows : List R) (rm : r ∈ rows) (cols : List C)
    (full : ∀ j, j ∈ cols)
    (A : Board R C) (T : Finset C) (size : (A r).card = T.card) (ne : A r ≠ T)
    (priority : ∀ x ∉ T, ∀ y ∈ T, column A rows.toFinset x ≤ column A rows.toFinset y) :
    ∃ m ∈ choices r rows cols, good A T m = true := by
  have notSub : ¬ A r ⊆ T := fun h => ne (eq_of_subset_of_card_le h size.ge)
  have notSup : ¬ T ⊆ A r := fun h => ne (eq_of_subset_of_card_le h size.le).symm
  obtain ⟨x, rx, xout⟩ := not_subset.mp notSub; obtain ⟨y, yt, ry⟩ := not_subset.mp notSup
  obtain ⟨s, sm, sy, sx⟩ := partner A _ (List.mem_toFinset.mpr rm) rx ry (priority _ xout _ yt)
  exact ⟨((r, s), (x, y)), (choice_iff ..).mpr ⟨rfl, List.mem_toFinset.mp sm, full _, full _⟩,
    (good_iff ..).mpr ⟨⟨rx, ry, sy, sx⟩, xout, yt⟩⟩

private def fixRow (moves : List (Move R C)) (T : Finset C) (A : Board R C) :
    ℕ → List (Move R C) × Board R C
  | 0 => ([], A)
  | n + 1 => match moves.find? (good A T) with
    | none => ([], A)
    | some m => let next := fixRow moves T (turn A m) n; (m :: next.1, next.2)

private def Stage (U : Finset R) (A : Board R C) (l : List (Move R C)) (B : Board R C) :=
  Script A l B ∧ ∀ m ∈ l, m.1.1 ∈ U ∧ m.1.2 ∈ U
private lemma stage_col {U : Finset R} {A B : Board R C} {l} (h : Stage U A l B) (j : C) :
    column B U j = column A U j := by
  induction l generalizing A with
  | nil => exact h.1 ▸ rfl
  | cons m l ih =>
    have active := h.2 m (by simp)
    exact (ih ⟨h.1.2, fun z zm => h.2 z (by simp [zm])⟩).trans
      (turn_column h.1.1 active.1 active.2 j)
private lemma stage_outside {U : Finset R} {A B : Board R C} {l} (h : Stage U A l B) {i : R}
    (out : i ∉ U) : B i = A i := by
  induction l generalizing A with
  | nil => exact h.1 ▸ rfl
  | cons m l ih =>
    have active := h.2 m (by simp)
    rw [ih (A := turn A m) ⟨h.1.2, fun z zm => h.2 z (by simp [zm])⟩]
    have nr : i ≠ m.1.1 := fun e => out (e ▸ active.1)
    have ns : i ≠ m.1.2 := fun e => out (e ▸ active.2)
    simp [turn, nr, ns]

private lemma fix_spec (r : R) (rows : List R) (rm : r ∈ rows) (cols : List C)
    (full : ∀ j, j ∈ cols)
    (T : Finset C) (A : Board R C) (size : (A r).card = T.card)
    (priority : ∀ x ∉ T, ∀ y ∈ T, column A rows.toFinset x ≤ column A rows.toFinset y)
    (n : ℕ) (fuel : (A r \ T).card ≤ n) :
    let v := fixRow (choices r rows cols) T A n
    Stage rows.toFinset A v.1 v.2 ∧ v.2 r = T ∧ v.1.length ≤ (A r \ T).card := by
  induction n generalizing A with
  | zero =>
    have z : (A r \ T).card = 0 := by omega
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp z)
    exact ⟨⟨rfl, by simp [fixRow]⟩, eq_of_subset_of_card_le sub size.ge, Nat.zero_le _⟩
  | succ n ih =>
    cases eq : (choices r rows cols).find? (good A T) with
    | none =>
      simp only [fixRow, eq]
      refine ⟨⟨rfl, by simp⟩, ?_, Nat.zero_le _⟩; by_contra ne
      obtain ⟨m, hm, ok⟩ := progress r rows rm cols full A T size ne priority
      exact List.find?_eq_none.mp eq m hm ok
    | some m =>
      have chosen := (choice_iff ..).mp (List.mem_of_find?_eq_some eq)
      obtain ⟨leg, xout, yt⟩ := (good_iff ..).mp (List.find?_some eq)
      have r0 : m.1.1 ∈ rows.toFinset := List.mem_toFinset.mpr (chosen.1 ▸ rm)
      have s0 := List.mem_toFinset.mpr chosen.2.1
      have same (j) := turn_column leg r0 s0 j
      have rx : m.2.1 ∈ A r := chosen.1 ▸ leg.1
      have diff : (turn A m r \ T) = (A r \ T).erase m.2.1 := by
        ext j; simp [turn, chosen.1]; grind
      have drops := card_erase_add_one (mem_sdiff.mpr ⟨rx, xout⟩ : m.2.1 ∈ A r \ T)
      have smaller : (turn A m r \ T).card ≤ n := by rw [diff]; omega
      have next := ih (turn A m) ((turn_row leg r).trans size)
        (fun x xo y yi => by rw [same, same]; exact priority _ xo _ yi) smaller
      simp only [fixRow, eq]; refine ⟨⟨⟨leg, next.1.1⟩, ?_⟩, next.2.1, ?_⟩
      · intro z zm; rcases List.mem_cons.mp zm with rfl | rest; · exact ⟨r0, s0⟩
        exact next.1.2 z rest
      · have le := next.2.2; rw [diff] at le; simp only [List.length_cons]; omega

/-- **Canonical board for given labeled margins and processing orders.** Select the
highest-capacity columns for the current row, subtract those incidences and continue.
On realizable inputs and full duplicate-free orders this construction gives a realization
without changing the names of any vertices.

Source: Brualdi et al., [§1, pp. 2–3](https://arxiv.org/pdf/1011.5870v1#page=3), for prescribed margins; the deterministic common representative here is derived from residual degrees. -/
@[expose] public def canonical (cols : List C) (d : R → ℕ) (c : C → ℕ) : List R → Board R C
  | [] => fun _ => ∅
  | r :: rs =>
    let T := target cols (d r) c
    let rest := canonical cols d (fun j => c j - if j ∈ T then 1 else 0) rs
    fun i => if i = r then T else rest i

private def normalize (cols : List C) (d : R → ℕ) (c : C → ℕ) (A : Board R C) :
    List R → List (Move R C) × Board R C
  | [] => ([], A)
  | r :: rs =>
    let T := target cols (d r) c
    let fix := fixRow (choices r (r :: rs) cols) T A (d r)
    let tail := normalize cols d (fun j => c j - if j ∈ T then 1 else 0) fix.2 rs
    (fix.1 ++ tail.1, tail.2)

private lemma norm_spec [Finite R] (cols : List C) (ndc : cols.Nodup) (full : ∀ j, j ∈ cols)
    (d : R → ℕ) (rows : List R) (nd : rows.Nodup) (c : C → ℕ) (A : Board R C)
    (hr : ∀ i, (A i).card = d i) (hc : ∀ j, column A rows.toFinset j = c j) :
    let v := normalize cols d c A rows
    Stage rows.toFinset A v.1 v.2 ∧ (∀ i ∈ rows, v.2 i = canonical cols d c rows i) ∧
      v.1.length ≤ (rows.map d).sum := by
  let _ := Fintype.ofFinite R
  induction rows generalizing c A with
  | nil => exact ⟨⟨rfl, by simp [normalize]⟩, by simp, le_rfl⟩
  | cons r rs ih =>
    let U := (r :: rs).toFinset; let T := target cols (d r) c
    let fix := fixRow (choices r (r :: rs) cols) T A (d r)
    let c' (j : C) := c j - if j ∈ T then 1 else 0
    let tail := normalize cols d c' fix.2 rs
    have rOut := (List.nodup_cons.mp nd).1
    have cap : d r ≤ cols.length := by
      rw [← hr, ← List.toFinset_card_of_nodup ndc]
      exact card_le_card (fun j _ => List.mem_toFinset.mpr (full j))
    obtain ⟨sz, prio⟩ := target_spec cols ndc full (d r) cap c
    have fixOk : Stage U A fix.1 fix.2 ∧ fix.2 r = T ∧ fix.1.length ≤ (A r \ T).card :=
      fix_spec r (r :: rs) (by simp) cols full T A ((hr r).trans sz.symm)
        (fun x hx y hy => by rw [hc, hc]; exact prio _ hx _ hy) _
        ((card_le_card (sdiff_subset ..)).trans_eq (hr r))
    have rc (i) := ((script_margins fixOk.1.1).1 i).symm.trans (hr i)
    have cc (j) : column fix.2 rs.toFinset j = c' j := by
      have eq := (stage_col fixOk.1 j).trans (hc j)
      have m : r ∉ rs.toFinset := by simpa using rOut
      change column fix.2 (r :: rs).toFinset j = c j at eq
      rw [col_eq_sum, List.toFinset_cons, sum_insert m, fixOk.2.1, ← col_eq_sum] at eq
      dsimp [c']; omega
    have tailOk : Stage rs.toFinset fix.2 tail.1 tail.2 ∧
        (∀ i ∈ rs, tail.2 i = canonical cols d c' rs i) ∧ tail.1.length ≤ (rs.map d).sum :=
      ih (List.nodup_cons.mp nd).2 c' fix.2 rc cc
    change Stage U A (fix.1 ++ tail.1) tail.2 ∧ _ ∧ _
    refine ⟨⟨join fixOk.1.1 tailOk.1.1, ?_⟩, ?_, ?_⟩
    · intro m mm; rcases List.mem_append.mp mm with first | last
      · exact fixOk.1.2 _ first
      · obtain ⟨a, b⟩ := tailOk.1.2 _ last
        change _ ∈ (r :: rs).toFinset ∧ _ ∈ (r :: rs).toFinset
        rw [List.toFinset_cons]; exact ⟨mem_insert_of_mem a, mem_insert_of_mem b⟩
    · intro i mem; change tail.2 i = if i = r then T else canonical cols d c' rs i
      rcases List.mem_cons.mp mem with eq | rest
      · subst i; rw [ite_eq_left rfl, stage_outside tailOk.1 (by simpa using rOut), fixOk.2.1]
      · rw [ite_eq_right (show i ≠ r from fun e => rOut (e ▸ rest))]; exact tailOk.2.1 i rest
    · change (fix.1 ++ tail.1).length ≤ (List.map d (r :: rs)).sum
      have h := fixOk.2.2.trans ((card_le_card (sdiff_subset ..)).trans_eq (hr r))
      simpa using Nat.add_le_add h tailOk.2.2

/-- **Normalize a realization by legal interchanges.** The returned list is a script
obtained by processing the supplied row list with the supplied column tie order. For full,
duplicate-free lists it reaches the canonical realization of the input margins (`normal_spec`).

Source: H. J. Ryser, *Combinatorial properties of matrices of zeros and ones* (1957; not read; unverified); Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), for interchange connectivity. The row-fixing algorithm is derived here. -/
public def toNormal [Fintype R] (rows : List R) (cols : List C) (A : Board R C) : List (Move R C) :=
  (normalize cols (fun r => (A r).card) (column A univ) A rows).1

/-- **Correctness and length bound for the normalizing script.** The same canonical
representative works for every board with these labeled margins when the row and column lists
each contain every label exactly once. The script length is at most the number of ones.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), for the connectivity statement; the normal form and bound quantify the construction here. -/
public theorem normal_spec [Fintype R] (rows : List R) (cols : List C)
    (ndr : rows.Nodup) (ndc : cols.Nodup)
    (allR : ∀ r, r ∈ rows) (allC : ∀ c, c ∈ cols) (A : Board R C) :
    Script A (toNormal rows cols A) (canonical cols (fun i => (A i).card) (column A univ) rows) ∧
      (toNormal rows cols A).length ≤ (rows.map fun i => (A i).card).sum := by
  have U : rows.toFinset = univ := eq_univ_of_forall fun i => List.mem_toFinset.mpr (allR i)
  obtain ⟨stage, good, len⟩ := norm_spec cols ndc allC (fun i => (A i).card) rows ndr
    (column A univ) A
    (fun _ => rfl) (fun j => by rw [U])
  exact ⟨(funext (fun i => good i (allR i))) ▸ stage.1, len⟩

/-- **Construct a script between two labeled realizations.** Normalize both boards,
then undo the second script in reverse chronological order. A caller can independently
replay the resulting rectangles; connectivity is proved for equal labeled margins.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), the interchange theorem. -/
@[expose] public def connect [Fintype R] (rows : List R) (cols : List C) (A B : Board R C) :=
  toNormal rows cols A ++ (toNormal rows cols B).reverse.map undo

/-- **Constructive Ryser interchange theorem.** Equal labeled margins suffice for the
explicit script to connect the two binary matrices when the row and column lists each contain
every label exactly once. The script needs at most twice the common number of ones. This is
an upper bound, not an assertion of shortest switch distance.

Source: H. J. Ryser, *Combinatorial properties of matrices of zeros and ones* (1957; not read; unverified); Brualdi, Kiernan, Meyer and Schroeder, [*On the t-Term Rank of a Matrix*, §2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), fixed-margin interchange connectivity. -/
public theorem connect_spec [Fintype R] (rows : List R) (cols : List C)
    (ndr : rows.Nodup) (ndc : cols.Nodup)
    (allR : ∀ i, i ∈ rows) (allC : ∀ j, j ∈ cols) {A B : Board R C} (h : SameMargins A B) :
    Script A (connect rows cols A B) B
      ∧ (connect rows cols A B).length ≤ 2 * (rows.map fun i => (A i).card).sum := by
  obtain ⟨p, pl⟩ := normal_spec rows cols ndr ndc allR allC A
  obtain ⟨q, ql⟩ := normal_spec rows cols ndr ndc allR allC B
  have rd : (fun i => (A i).card) = fun i => (B i).card := funext h.1
  have cd : column A univ = column B univ := funext h.2
  rw [rd, cd] at p; rw [← rd] at ql
  refine ⟨join p (reverse_script q), ?_⟩
  simp only [connect, List.length_append, List.length_map, List.length_reverse]; omega

/-- **Switch classes are exactly the nonempty margin classes.** No sorting of degree
vectors or relabeling is allowed. The result applies to arbitrary finite labeled sides,
including empty sides, and arbitrary degrees, not only perfect matchings.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), interchanges connect any two members of a fixed-margin class. -/
public theorem reachable_iff [Fintype R] [Finite C] (A B : Board R C) :
    (∃ l, Script A l B) ↔ SameMargins A B := by
  let _ := Fintype.ofFinite C
  constructor; · rintro ⟨l, p⟩; exact script_margins p
  intro h; let rs := (univ : Finset R).toList; let cs := (univ : Finset C).toList
  have ok := connect_spec rs cs (nodup_toList _) (nodup_toList _) (by simp [rs]) (by simp [cs]) h
  exact ⟨_, ok.1⟩

/-- **Graph of checkerboard switches.** Its vertices are labeled binary boards. Edges
are single legal interchanges, not arbitrary changes of four entries and not relabelings.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6); the simple-graph formulation of interchange connectivity is derived here. -/
@[expose] public def switchGraph : SimpleGraph (Board R C) :=
  fromRel fun A B => ∃ m, Legal A m ∧ turn A m = B

private lemma one_adj {A B : Board R C} {m} (h : Legal A m) (eq : turn A m = B) :
    (switchGraph (R := R) (C := C)).Adj A B := by
  subst B; rw [switchGraph, fromRel_adj]; refine ⟨?_, Or.inl ⟨m, h, rfl⟩⟩; intro same
  have no := h.2.1; have yes : m.2.2 ∈ turn A m m.1.1 := by simp [turn]
  exact no (same.symm ▸ yes)

private lemma adj_one {A B : Board R C} (e : switchGraph.Adj A B) :
    ∃ m, Legal A m ∧ turn A m = B := by
  rw [switchGraph, fromRel_adj] at e; rcases e.2 with yes | ⟨m, h, eq⟩; · exact yes
  subst A; exact ⟨undo m, undo_ok h, undo_turn h⟩

/-- **Components of the interchange graph.** Two boards belong to the same connected
component exactly when all their labeled margins agree. This assertion is about legal
walks inside a bipartition; it is not a statement of stationarity or a mixing bound.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), the fixed-margin interchange theorem. -/
public theorem component_iff [Fintype R] [Finite C] (A B : Board R C) :
    switchGraph.connectedComponentMk A = switchGraph.connectedComponentMk B ↔ SameMargins A B := by
  rw [ConnectedComponent.eq, ← reachable_iff]; constructor
  · rintro ⟨p⟩; induction p with
    | nil => exact ⟨[], rfl⟩
    | cons e _ ih =>
      obtain ⟨m, h, eq⟩ := adj_one e; obtain ⟨l, ok⟩ := ih; exact ⟨m :: l, h, eq.symm ▸ ok⟩
  · rintro ⟨l, ok⟩; induction l generalizing A with
    | nil => exact ok ▸ .refl _
    | cons m l ih => exact (one_adj ok.1 rfl).reachable.trans (ih _ ok.2)

/-- **Bipartite graph decoded from a board.** Rows and columns live in disjoint tagged
vertex types; there are no edges on either side and cross-edges are precisely occupied cells.

Source: Brualdi et al., [§1, pp. 2–3](https://arxiv.org/pdf/1011.5870v1#page=2), for the binary matrix margin class; the tagged graph interpretation is derived here. -/
@[expose] public def realization (A : Board R C) : SimpleGraph (R ⊕ C) where
  Adj
    | .inl r, .inr c | .inr c, .inl r => c ∈ A r
    | _, _ => False
  symm := ⟨by rintro (_|_) (_|_) h <;> exact h⟩
  loopless := ⟨by rintro (_|_) <;> exact id⟩

/-- **Extract the labeled left neighborhoods.** This encodes a bipartite graph without
losing its labels. On an arbitrary graph it ignores edges within the two sides.

Source: Brualdi et al., [§1, pp. 2–3](https://arxiv.org/pdf/1011.5870v1#page=2); the conversion to a labeled board is derived here. -/
@[expose] public def boardOf [Fintype C] (G : SimpleGraph (R ⊕ C)) [DecidableRel G.Adj] :
    Board R C :=
  fun r => univ.filter fun c => G.Adj (Sum.inl r) (Sum.inr c)

omit [DecidableEq R] [DecidableEq C] in
/-- **Decoding preserves an existing fixed bipartition.** If all edges cross the given
parts, extracting and decoding the board gives the original graph, not just an isomorphic
graph after a change of labels.

Source: Brualdi et al., [§1, pp. 2–3](https://arxiv.org/pdf/1011.5870v1#page=2); this fixed-partition bridge is derived here. -/
public theorem decode_board [Fintype C] (G : SimpleGraph (R ⊕ C)) [DecidableRel G.Adj]
    (left : ∀ a b, ¬G.Adj (.inl a) (.inl b)) (right : ∀ a b, ¬G.Adj (.inr a) (.inr b)) :
    realization (boardOf G) = G := by
  ext x y; cases x <;> cases y <;> simp [realization, boardOf, left, right, G.adj_comm]

/-- **Feasible Gale–Ryser margins form a switch class.** For nonincreasing row and
column margins, the Gale–Ryser inequalities and equal total are equivalent to existence
of a board whose connected component consists exactly of the labeled realizations of those
margins. No enumeration of all boards or additional feasibility assumption is required.

Source: Brualdi et al., [§1, pp. 2–3 and §2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=3); this combines the library Gale–Ryser feasibility theorem with interchange connectivity. -/
public theorem gale_ryser_component {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hr : Antitone r) (hc : Antitone c) :
    (∑ i, r i = ∑ j, c j) ∧ (∀ k ≤ m,
      MathlibExt.Combinatorics.GaleRyserWanted.prefixSum r k ≤ ∑ j, min k (c j)) ↔
    ∃ A : Board (Fin m) (Fin n), ∀ B : Board (Fin m) (Fin n),
      switchGraph.Reachable A B ↔ ((∀ i, (B i).card = r i) ∧ ∀ j, column B univ j = c j) := by
  rw [← MathlibExt.Combinatorics.GaleRyserWanted.gale_ryser r c hr hc]
  have par (A B : Board (Fin m) (Fin n)) :=
    (ConnectedComponent.eq (G := switchGraph) (v := A) (w := B)).symm.trans (component_iff A B)
  constructor
  · rintro ⟨F, rows, cols⟩
    let A (i : Fin m) := univ.filter fun j => F i j = 1
    have bit (i : Fin m) (j : Fin n) : (if F i j = 1 then 1 else 0) = (F i j).val := by
      have := (F i j).isLt; split_ifs with h
      · rw [h]; rfl
      · have : (F i j).val ≠ 1 := fun e => h (Fin.ext e); omega
    have ar (i) : (A i).card = r i := by
      rw [←rows, ← Finset.sum_congr rfl (fun j _ => bit i j), ← sum_filter]; simp [A]
    have ac (j) : column A univ j = c j := by
      rw [col_eq_sum, ← cols]; simp only [A, mem_filter, mem_univ, true_and, bit]
    exact ⟨A, fun B => by rw [par]; simp only [SameMargins, ar, ac]; grind⟩
  · rintro ⟨A, h⟩; obtain ⟨a, b⟩ := (h A).mp (.refl _)
    let F (i : Fin m) (j : Fin n) : Fin 2 := if j ∈ A i then 1 else 0
    have bit (i j) : (F i j).val = if j ∈ A i then 1 else 0 := by unfold F; split_ifs <;> rfl
    refine ⟨F, fun i => ?_, fun j => ?_⟩
    · simp_rw [bit]; rw [← sum_filter]; simpa using a i
    · simp_rw [bit]; rw [← col_eq_sum]; exact b j

/-- **Independent script replay.** Reject an illegal rectangle rather than silently
holding in place. A successful result contains the board after executing every switch.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6); this verifier is derived here. -/
@[expose] public def replay (A : Board R C) : List (Move R C) → Option (Board R C)
  | [] => some A
  | m :: l =>
    if m.2.1 ∈ A m.1.1 ∧ m.2.2 ∉ A m.1.1 ∧ m.2.2 ∈ A m.1.2 ∧ m.2.1 ∉ A m.1.2 then
      replay (turn A m) l
    else none

/-- **Replay semantics.** The validator returns the specified endpoint exactly for legal
chronological scripts, including the empty script from any board to itself.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6); this certificate equivalence is derived here. -/
public theorem replay_spec (A B : Board R C) (l) : replay A l = some B ↔ Script A l B := by
  induction l generalizing A with
  | nil => simp [replay, Script]
  | cons m l ih =>
    simp only [replay, Script, Legal]; split_ifs with yes <;> simp [ih, yes]

/-- **Decidable adjacency of a labeled realization.** Testing a cross-edge is a lookup
in the row support, while either within-side edge is rejected.

Source: Brualdi et al., [§1, pp. 2–3](https://arxiv.org/pdf/1011.5870v1#page=2), for the binary incidence table. -/
public instance realizationDecidable (A : Board R C) : DecidableRel (realization A).Adj := by
  rintro (r|c) (s|j) <;> dsimp [realization] <;> infer_instance

omit [DecidableEq R] in
/-- **Degrees on the row side.** The degree of a left vertex in the tagged graph is its
actual row sum; labels and isolated rows are retained.

Source: Brualdi et al., [§1, p. 2](https://arxiv.org/pdf/1011.5870v1#page=2), row sums. -/
public theorem degree_left [Fintype R] [Fintype C] (A : Board R C) (r : R) :
    (realization A).degree (.inl r) = (A r).card := by
  have eq : (realization A).neighborFinset (.inl r) = (A r).map
      (Function.Embedding.inr (α := R)) := by
    ext x; rw [(realization A).mem_neighborFinset]; cases x <;> simp [realization]
  rw [← card_neighborFinset_eq_degree, eq, card_map]

omit [DecidableEq R] in
/-- **Degrees on the column side.** The degree of a right vertex is its labeled column
sum across all rows of the realization.

Source: Brualdi et al., [§1, p. 2](https://arxiv.org/pdf/1011.5870v1#page=2), column sums. -/
public theorem degree_right [Fintype R] [Fintype C] (A : Board R C) (j : C) :
    (realization A).degree (.inr j) = column A univ j := by
  have eq : (realization A).neighborFinset (.inr j) =
      (univ.filter (fun i => j ∈ A i)).map (Function.Embedding.inl (β := C)) := by
    ext x; rw [(realization A).mem_neighborFinset]; cases x <;> simp [realization]
  rw [← card_neighborFinset_eq_degree, eq, card_map]; rfl

/-- **Interchange connectivity of the bipartite degree fiber.** Two labeled bipartite
realizations are connected by switches respecting their fixed sides exactly when all
degrees agree on the tagged vertex type. This allows arbitrary degrees on both sides.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6), interchange connectivity of the corresponding binary matrices. -/
public theorem graph_degree_iff [Fintype R] [Fintype C] (A B : Board R C) :
    switchGraph.Reachable A B ↔ ∀ v, (realization A).degree v = (realization B).degree v := by
  rw [← ConnectedComponent.eq, component_iff]; constructor
  · intro h v; cases v with
    | inl i => simpa only [degree_left] using h.1 i
    | inr j => simpa only [degree_right] using h.2 j
  · intro h; exact ⟨fun i => by simpa only [degree_left] using h (.inl i),
      fun j => by simpa only [degree_right] using h (.inr j)⟩

/-- **Checked constructor for a connecting script.** On full duplicate-free orderings,
equal margins return a legal bounded script; unequal margins return `none`. The orderings
do not relabel the inputs, and no graph-search or mixing assumption enters the algorithm.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6); this finite solver is derived here. -/
@[expose] public def solve [Fintype R] [Fintype C] (rows : List R) (cols : List C)
    (A B : Board R C) :
    Option (List (Move R C)) :=
  if (∀ i, (A i).card = (B i).card) ∧ ∀ j, column A univ j = column B univ j then
    some (connect rows cols A B)
  else none

/-- **Exact rejection semantics.** A failure of the margin test is a certificate of
non-reachability: there is no legal interchange path between the two boards.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6); the rejection test uses margin invariance. -/
public theorem solve_none [Fintype R] [Fintype C] (rows : List R) (cols : List C)
    (A B : Board R C) :
    solve rows cols A B = none ↔ ¬switchGraph.Reachable A B := by
  rw [← ConnectedComponent.eq, component_iff]; simp [solve, SameMargins]

/-- **End-to-end script certificate.** Every script returned for proper enumerations
replays successfully to the desired labeled board. The exposed upper bound concerns the
number of checkerboard replacements, not the number of candidate rectangles examined.

Source: Brualdi et al., [§2, p. 6](https://arxiv.org/pdf/1011.5870v1#page=6); verification of the computed script and its bound is derived here. -/
public theorem solve_some [Fintype R] [Fintype C] (rows : List R) (cols : List C)
    (ndr : rows.Nodup) (ndc : cols.Nodup) (allR : ∀ i, i ∈ rows) (allC : ∀ j, j ∈ cols)
    {A B : Board R C} {l} (hit : solve rows cols A B = some l) :
    replay A l = some B ∧ l.length ≤ 2 * (rows.map fun i => (A i).card).sum := by
  unfold solve at hit; split_ifs at hit with h
  · obtain rfl := Option.some.inj hit
    obtain ⟨valid, len⟩ := connect_spec rows cols ndr ndc allR allC h
    exact ⟨(replay_spec ..).mpr valid, len⟩

end SimpleGraph.RyserInterchange
