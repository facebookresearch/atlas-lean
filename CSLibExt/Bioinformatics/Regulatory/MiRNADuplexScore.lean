/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.GotohTable
public import CSLibExt.Bioinformatics.Alignment.SmithWaterman

/-!
# Position-weighted complementarity of a microRNA duplex

Both input strands are written 5′ to 3′. Reverse the target for antiparallel pairing, but do
not complement it: the substitution matrix itself scores complementarity. Number the *whole*
microRNA from one before taking any local alignment. Only paired residues are weighted;
opening or extending a gap is independent of the position.

We compute the exact affine-gap optimum. This is the mathematical score, not a reproduction of
miRanda 1.0's shortcut for gap extension. The reporting stage takes measured or calculated energy
and aligned orthologous-site observations as inputs; it does not predict either from the score.

Source: B. John, A. J. Enright, A. Aravin, T. Tuschl, C. Sander and D. S. Marks,
“Human MicroRNA Targets”, PLoS Biology 2(11) (2004), e363, Materials and Methods,
“miRNA target prediction”. https://doi.org/10.1371/journal.pbio.0020363
-/

@[expose] public section

namespace CSLibExt.Bioinformatics.Regulatory.MiRNADuplexScore

open Cslib.Algorithms.Lean
open Cslib.Bioinformatics.Alignment

/-- The four RNA bases. -/
inductive Base where
  | A | C | G | U
  deriving DecidableEq, Repr

/-- Watson–Crick pairs score five, G:U wobble pairs two, and all other pairs minus three. -/
def pairScore : Base → Base → ℤ
  | .A, .U | .U, .A | .C, .G | .G, .C => 5
  | .G, .U | .U, .G => 2
  | _, _ => -3

/-- Weight two at one-based positions one through eleven; weight one elsewhere.
Position zero is unused by the strand indexing. -/
def positionWeight (p : ℕ) : ℤ := if 1 ≤ p ∧ p ≤ 11 then 2 else 1

/-- Position-dependent score. Only the microRNA coordinate (first argument) is consulted. -/
def weightedPair (w : ℕ → ℤ) (a b : Base × ℕ) : ℤ := w a.2 * pairScore a.1 b.1

/-- For a Watson–Crick pair, moving its contribution from a distal to a proximal position
strictly increases it. This compares contributions, not necessarily reoptimized site scores. -/
theorem proximal_match_gt_distal {a b : Base} (hab : pairScore a b = 5)
    {p q : ℕ} (hp : 1 ≤ p ∧ p ≤ 11) (hq : 11 < q) :
    weightedPair positionWeight (a, q) (b, 0) < weightedPair positionWeight (a, p) (b, 0) := by
  simp [weightedPair, positionWeight, hp, not_le.mpr hq, hab]

/-- Local affine dynamic program on annotated strands: run the three-state Gotoh recurrence on
pairs of contiguous intervals, then maximize. This compositional table reuses the verified
per-interval recurrence; it does not claim a single quadratic pass over all intervals. -/
def localTable {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) : ℤ :=
  listMax ((infixPairs xs ys).map fun p => Gotoh.gotohTab σ o e p.1 p.2)

/-- A local alignment consists of valid columns spelling one contiguous interval on each strand. -/
def IsLocalAlignment {α : Type*} (A : Alignment α) (xs ys : List α) : Prop :=
  ∃ u v, u <:+: xs ∧ v <:+: ys ∧ IsAlignment A u v

private theorem mem_intervals {α : Type*} {u v xs ys : List α} :
    (u, v) ∈ infixPairs xs ys ↔ u <:+: xs ∧ v <:+: ys := by
  rw [mem_infixPairs]
  constructor
  · rintro ⟨x, y, hx, hy, hu, hv⟩
    exact ⟨hu.isInfix.trans hx.isInfix, hv.isInfix.trans hy.isInfix⟩
  · rintro ⟨⟨l, r, rfl⟩, ⟨l', r', rfl⟩⟩
    exact ⟨l ++ u, l' ++ v, ⟨r, by simp⟩, ⟨r', by simp⟩, ⟨l, rfl⟩, ⟨l', rfl⟩⟩

-- The corresponding bound in SequenceAlignment is private; keep this proof local rather than
-- changing that prerequisite's public API just to expose its fold lemma.
private theorem le_listMax_of_member {x : ℤ} {l : List ℤ} (h : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

/-- Exact local optimality: the table value is attained by valid columns on actual intervals,
and every such alignment has score at most that value. -/
theorem localTable_isGreatest {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) :
    IsGreatest {s | ∃ A, IsLocalAlignment A xs ys ∧ affineScore σ o e A = s}
      (localTable σ o e xs ys) := by
  constructor
  · have hm := listMax_mem (xs := (infixPairs xs ys).map fun p => Gotoh.gotohTab σ o e p.1 p.2)
    rcases List.mem_cons.mp hm with h | h
    · exact ⟨[], ⟨[], [], List.nil_infix, List.nil_infix, by simp [IsAlignment]⟩, h.symm⟩
    · obtain ⟨⟨u,v⟩, huv, hs⟩ := List.mem_map.mp h
      obtain ⟨A, hA, hscore⟩ := Gotoh.exists_affineScore_eq_gotohTab σ o e u v
      exact ⟨A, ⟨u, v, (mem_intervals.mp huv).1, (mem_intervals.mp huv).2, hA⟩, hscore.trans hs⟩
  · rintro s ⟨A, ⟨u, v, hu, hv, hA⟩, rfl⟩
    refine (Gotoh.affineScore_le_gotohTab σ o e A u v hA).trans (le_listMax_of_member ?_)
    exact List.mem_map.mpr ⟨(u, v), mem_intervals.mpr ⟨hu, hv⟩, rfl⟩

private theorem gotohAux_map {α β : Type*} (f : α → β) (σ : β → β → ℤ) (o e : ℤ)
    (n : ℕ) (xs ys : List α) (s : GapState) :
    gotohAux (fun a b => σ (f a) (f b)) o e n xs ys s =
      gotohAux σ o e n (xs.map f) (ys.map f) s := by
  induction n generalizing xs ys s with
  | zero => rfl
  | succ n ih => cases xs <;> cases ys <;> simp [gotohAux, ih]

private theorem gotohTab_map {α β : Type*} (f : α → β) (σ : β → β → ℤ) (o e : ℤ)
    (xs ys : List α) :
    Gotoh.gotohTab (fun a b => σ (f a) (f b)) o e xs ys =
      Gotoh.gotohTab σ o e (xs.map f) (ys.map f) := by
  simp only [Gotoh.gotohTab_eq_gotohScore, gotohScore, gotohContNone, List.length_map]
  exact gotohAux_map f σ o e _ _ _ _

private theorem localTable_map {α β : Type*} (f : α → β) (σ : β → β → ℤ) (o e : ℤ)
    (xs ys : List α) : localTable (fun a b => σ (f a) (f b)) o e xs ys =
      localTable σ o e (xs.map f) (ys.map f) := by
  simp [localTable, infixPairs, prefixPairs, List.product, List.map_inits, List.map_tails,
    List.map_flatMap, List.flatMap_assoc, List.flatMap_map, Function.comp_def, gotohTab_map]

private theorem affine_uniform_aux {α : Type*} (σ : α → α → ℤ) (k o e : ℤ)
    (A : Alignment α) (s : GapState) :
    affineScoreAux (fun a b => k * σ a b) o e A s =
      k * affineScoreAux σ 0 0 A s + affineScoreAux (fun _ _ => 0) o e A s := by
  induction A generalizing s with
  | nil => simp [affineScoreAux]
  | cons col A ih =>
    obtain ⟨a, b⟩ := col
    cases a <;> cases b <;> simp [affineScoreAux, ih, gapCost, mul_add] <;> ring

/-- With fixed affine penalties, a uniform weight multiplies exactly the paired contribution;
the gap contribution is added once. For a gapless alignment this is ordinary linear scaling. -/
theorem affineScore_uniform (k o e : ℤ) (A : Alignment (Base × ℕ)) :
    affineScore (weightedPair (fun _ => k)) o e A =
      k * affineScore (fun a b => pairScore a.1 b.1) 0 0 A +
        affineScore (fun _ _ => 0) o e A :=
  affine_uniform_aux _ _ _ _ _ _

private theorem gotohAux_scale {α : Type*} (σ : α → α → ℤ) (o e k : ℤ) (hk : 0 ≤ k)
    (n : ℕ) (xs ys : List α) (s : GapState) :
    gotohAux (fun a b => k * σ a b) (k * o) (k * e) n xs ys s = k * gotohAux σ o e n xs ys s := by
  have hg (p q : GapState) : gapCost (k * o) (k * e) p q = k * gapCost o e p q := by
    by_cases h : p = q <;> simp [gapCost, h]
  induction n generalizing xs ys s with
  | zero => simp [gotohAux]
  | succ n ih =>
    cases xs <;> cases ys <;> simp [gotohAux, ih, hg, mul_add, mul_max_of_nonneg _ _ hk]

private theorem listMax_scale (k : ℤ) (hk : 0 ≤ k) (l : List ℤ) :
    listMax (l.map (k * ·)) = k * listMax l := by
  induction l with
  | nil => simp [listMax]
  | cons a l ih => exact (congrArg (max (k * a)) ih).trans (mul_max_of_nonneg _ _ hk).symm

private theorem replace_pair_aux {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (a b c : α)
    (pre post : Alignment α) (s : GapState) :
    affineScoreAux σ o e (pre ++ (some a, some b) :: post) s -
      affineScoreAux σ o e (pre ++ (some a, some c) :: post) s = σ a b - σ a c := by
  induction pre generalizing s with
  | nil => simp [affineScoreAux]
  | cons col pre ih =>
    obtain ⟨x, y⟩ := col
    cases x <;> cases y <;> simp [affineScoreAux, ih]

/-- Improving a paired column in an otherwise fixed duplex trace changes the whole affine score
by precisely its one-based weight times the unweighted improvement. The gap runs do not change. -/
theorem replace_pair_delta (w : ℕ → ℤ) (o e : ℤ) (a b c : Base × ℕ)
    (pre post : Alignment (Base × ℕ)) :
    affineScore (weightedPair w) o e (pre ++ (some a, some b) :: post) -
      affineScore (weightedPair w) o e (pre ++ (some a, some c) :: post) =
        w a.2 * (pairScore a.1 b.1 - pairScore a.1 c.1) := by
  rw [affineScore, affineScore, replace_pair_aux]
  exact (mul_sub ..).symm

/-- A continuation value is attainable when valid columns consume prefixes of both remaining
strands. Stopping immediately is allowed in every previous gap state. -/
private def PrefixScores {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (p : GapState)
    (xs ys : List α) : Set ℤ :=
  {z | ∃ A : Alignment α, ∃ u v, u <+: xs ∧ v <+: ys ∧ IsAlignment A u v ∧
    affineScoreAux σ o e A p = z}

private theorem prefix_zero {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (p : GapState)
    (xs ys : List α) : 0 ∈ PrefixScores σ o e p xs ys :=
  ⟨[], [], [], List.nil_prefix, List.nil_prefix, by simp [IsAlignment], rfl⟩

/-- A continuation cell has one entry for each previous gap state, in Gotoh's order. -/
abbrev Cell := ℤ × ℤ × ℤ

private def val (t : Cell) : GapState → ℤ
  | .none => t.1
  | .gapX => t.2.1
  | .gapY => t.2.2

/-- Admit an immediate stop in each of the three continuation states. -/
def allowStop (t : Cell) : Cell := (max 0 t.1, max 0 t.2.1, max 0 t.2.2)

/-- Local boundary row. Only gaps in the first strand, or an immediate stop, are possible. -/
def firstCells {α : Type*} (o e : ℤ) : List α → List Cell
  | [] => [0]
  | _ :: ys =>
    let row := firstCells o e ys
    let y := (row.headD 0).2.2
    allowStop (y + o, y + o, y + e) :: row

/-- One row of local continuation scores. Each cell reuses the three-neighbor affine Gotoh
step and admits the additional choice of stopping without consuming another residue. -/
def nextCells {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (a : α) :
    List α → List Cell → List Cell
  | [], prev => [allowStop (Gotoh.stepX o e (prev.headD 0))]
  | b :: ys, prev =>
    let right := nextCells σ o e a ys prev.tail
    allowStop (Gotoh.step σ o e a b (prev.tail.headD 0) (prev.headD 0) (right.headD 0)) :: right

/-- Three-state local affine table, over pairs of suffixes (longest first). A component is the
best score obtainable starting here given the state of the previous column, with a zero-valued
stop at every cell. Taking the maximum of the no-open-gap component permits any local start. -/
def scoreRows {α : Type*} (σ : α → α → ℤ) (o e : ℤ) : List α → List α → List (List Cell)
  | [], ys => [firstCells o e ys]
  | a :: xs, ys =>
    let rows := scoreRows σ o e xs ys
    nextCells σ o e a ys (rows.headD []) :: rows

private inductive Path {α : Type*} (σ : α → α → ℤ) (o e : ℤ) :
    List α → List α → GapState → ℤ → Prop where
  | stop {xs ys p} : Path σ o e xs ys p 0
  | pair {a b xs ys p t} : Path σ o e xs ys .none t →
      Path σ o e (a :: xs) (b :: ys) p (t + σ a b)
  | left {a xs ys p t} : Path σ o e xs ys .gapX t →
      Path σ o e (a :: xs) ys p (t + gapCost o e p .gapX)
  | right {b xs ys p t} : Path σ o e xs ys .gapY t →
      Path σ o e xs (b :: ys) p (t + gapCost o e p .gapY)

private theorem path_sound {α : Type*} {σ : α → α → ℤ} {o e t : ℤ} {xs ys : List α} {p : GapState}
    (h : Path σ o e xs ys p t) : t ∈ PrefixScores σ o e p xs ys := by
  induction h with
  | stop => exact prefix_zero ..
  | pair h ih =>
    obtain ⟨A, u, v, hu, hv, ha, rfl⟩ := ih
    exact ⟨_ :: A, _ :: u, _ :: v, List.cons_prefix_cons.mpr ⟨rfl, hu⟩,
      List.cons_prefix_cons.mpr ⟨rfl, hv⟩, isAlignment_cons_match ha, add_comm ..⟩
  | left h ih =>
    obtain ⟨A, u, v, hu, hv, ha, rfl⟩ := ih
    exact ⟨_ :: A, _ :: u, v, List.cons_prefix_cons.mpr ⟨rfl, hu⟩, hv,
      isAlignment_cons_gapX ha, add_comm ..⟩
  | right h ih =>
    obtain ⟨A, u, v, hu, hv, ha, rfl⟩ := ih
    exact ⟨_ :: A, u, _ :: v, hu, List.cons_prefix_cons.mpr ⟨rfl, hv⟩,
      isAlignment_cons_gapY ha, add_comm ..⟩

private theorem path_complete {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (A : Alignment α)
    (p : GapState) (xs ys : List α) (hx : A.filterMap Prod.fst <+: xs)
    (hy : A.filterMap Prod.snd <+: ys) (hv : ∀ c ∈ A, c ≠ (none, none)) :
    Path σ o e xs ys p (affineScoreAux σ o e A p) := by
  induction A generalizing xs ys p with
  | nil => exact .stop
  | cons col A ih =>
    have ht (c) (hc : c ∈ A) := hv c (List.mem_cons_of_mem col hc)
    obtain ⟨a, b⟩ := col
    cases a with
    | none =>
      cases b with
      | none => exact (hv _ List.mem_cons_self rfl).elim
      | some b =>
        obtain ⟨ys', rfl⟩ := hy
        simpa [affineScoreAux, add_comm] using (Path.right (p := p) (b := b)
          (ih .gapY xs (A.filterMap Prod.snd ++ ys') hx ⟨ys', rfl⟩ ht))
    | some a =>
      obtain ⟨xs', rfl⟩ := hx
      cases b with
      | none =>
        simpa [affineScoreAux, add_comm] using (Path.left (p := p) (a := a)
          (ih .gapX (A.filterMap Prod.fst ++ xs') ys ⟨xs', rfl⟩ hy ht))
      | some b =>
        obtain ⟨ys', rfl⟩ := hy
        simpa [affineScoreAux, add_comm] using (Path.pair (p := p) (a := a) (b := b)
          (ih .none _ _ ⟨xs', rfl⟩ ⟨ys', rfl⟩ ht))

private def optimum {α : Type*} (σ : α → α → ℤ) (o e : ℤ) : List α → List α → Cell
  | [], [] => 0
  | [], _ :: ys =>
    let y := (optimum σ o e [] ys).2.2
    allowStop (y + o, y + o, y + e)
  | _ :: xs, [] => allowStop (Gotoh.stepX o e (optimum σ o e xs []))
  | a :: xs, b :: ys => allowStop (Gotoh.step σ o e a b (optimum σ o e xs ys)
      (optimum σ o e xs (b :: ys)) (optimum σ o e (a :: xs) ys))
termination_by xs ys => xs.length + ys.length

private theorem opt_both {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (a b : α) (xs ys : List α)
    (p : GapState) : val (optimum σ o e (a :: xs) (b :: ys)) p =
      max 0 (max (val (optimum σ o e xs ys) .none + σ a b)
        (max (val (optimum σ o e xs (b :: ys)) .gapX + gapCost o e p .gapX)
          (val (optimum σ o e (a :: xs) ys) .gapY + gapCost o e p .gapY))) := by
  rw [optimum]
  cases p <;> rfl

private theorem opt_x {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (a : α) (xs : List α)
    (p : GapState) : val (optimum σ o e (a :: xs) []) p =
      max 0 (val (optimum σ o e xs []) .gapX + gapCost o e p .gapX) := by
  rw [optimum]
  cases p <;> rfl

private theorem opt_y {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (b : α) (ys : List α)
    (p : GapState) : val (optimum σ o e [] (b :: ys)) p =
      max 0 (val (optimum σ o e [] ys) .gapY + gapCost o e p .gapY) := by
  rw [optimum]
  cases p <;> rfl

private theorem path_le {α : Type*} {σ : α → α → ℤ} {o e t : ℤ} {xs ys : List α} {p : GapState}
    (h : Path σ o e xs ys p t) : t ≤ val (optimum σ o e xs ys) p := by
  induction h with
  | @stop xs ys p =>
    cases xs <;> cases ys
    · rw [optimum]
      cases p <;> rfl
    · rw [opt_y]; exact le_max_left ..
    · rw [opt_x]; exact le_max_left ..
    · rw [opt_both]; exact le_max_left ..
  | pair h ih => rw [opt_both]; omega
  | @left a xs ys p t h ih => cases ys <;> first | (rw [opt_x]; omega) | (rw [opt_both]; omega)
  | @right b xs ys p t h ih => cases xs <;> first | (rw [opt_y]; omega) | (rw [opt_both]; omega)

private theorem max_closed {a b : ℤ} {P : ℤ → Prop} (ha : P a) (hb : P b) : P (max a b) := by
  rcases le_total a b with h | h
  · simpa only [max_eq_right h] using hb
  · simpa only [max_eq_left h] using ha

private theorem opt_path {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) (p : GapState) :
    Path σ o e xs ys p (val (optimum σ o e xs ys) p) := by
  cases xs with
  | nil =>
    cases ys with
    | nil => rw [optimum]; cases p <;> exact .stop
    | cons b ys =>
      rw [opt_y]
      exact max_closed .stop (.right (opt_path σ o e [] ys .gapY))
  | cons a xs =>
    cases ys with
    | nil => rw [opt_x]; exact max_closed .stop (.left (opt_path σ o e xs [] .gapX))
    | cons b ys =>
      rw [opt_both]
      exact max_closed .stop (max_closed (.pair (opt_path σ o e xs ys .none))
        (max_closed (.left (opt_path σ o e xs (b :: ys) .gapX))
          (.right (opt_path σ o e (a :: xs) ys .gapY))))
termination_by xs.length + ys.length

private theorem tails_head {α β : Type*} (f : List α → β) (ys : List α) (d : β) :
    (ys.tails.map f).headD d = f ys := by cases ys <;> rfl

private theorem firstCells_spec {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (ys : List α) :
    firstCells o e ys = ys.tails.map (optimum σ o e []) := by
  induction ys with
  | nil => simp [firstCells, optimum]
  | cons b ys ih =>
    rw [firstCells, ih, tails_head, List.tails_cons, List.map_cons, optimum]

private theorem nextCells_spec {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (a : α) (xs ys : List α) :
    nextCells σ o e a ys (ys.tails.map (optimum σ o e xs)) =
      ys.tails.map (optimum σ o e (a :: xs)) := by
  induction ys with
  | nil => simp [nextCells, optimum]
  | cons b ys ih =>
    rw [List.tails_cons, List.map_cons, nextCells, List.tail_cons, ih, tails_head, tails_head,
      List.headD_cons, List.map_cons, optimum]

private theorem scoreRows_spec {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) :
    scoreRows σ o e xs ys = xs.tails.map fun u => ys.tails.map (optimum σ o e u) := by
  induction xs with
  | nil => simp [scoreRows, firstCells_spec σ]
  | cons a xs ih => rw [scoreRows, ih, tails_head, nextCells_spec, List.tails_cons, List.map_cons]

/-- The largest no-open-gap entry in the shared local table. Each pair of suffixes uses one
constant-size Gotoh step. The table has `(xs.length + 1) * (ys.length + 1)` entries. -/
def tableMax {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) : ℤ :=
  listMax ((scoreRows σ o e xs ys).flatMap fun row => row.map Prod.fst)

private theorem mem_cells {α : Type*} {σ : α → α → ℤ} {o e z : ℤ} {xs ys : List α} :
    z ∈ ((scoreRows σ o e xs ys).flatMap fun row => row.map Prod.fst) ↔
      ∃ u v, u <:+ xs ∧ v <:+ ys ∧ val (optimum σ o e u v) .none = z := by
  rw [scoreRows_spec]
  simp [List.flatMap_map, List.map_map, Function.comp_def, List.mem_tails, val]

/-- The local recurrence is both sound and complete: a feasible alignment attains its maximum,
and no local alignment between the two original strands exceeds it. -/
theorem tableMax_isGreatest {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) :
    IsGreatest {z | ∃ A, IsLocalAlignment A xs ys ∧ affineScore σ o e A = z}
      (tableMax σ o e xs ys) := by
  constructor
  · have hm := listMax_mem (xs := (scoreRows σ o e xs ys).flatMap fun row => row.map Prod.fst)
    rcases List.mem_cons.mp hm with h | h
    · exact ⟨[], ⟨[], [], List.nil_infix, List.nil_infix, by simp [IsAlignment]⟩, h.symm⟩
    · obtain ⟨u, v, hu, hv, hz⟩ := mem_cells.mp h
      obtain ⟨A, x, y, hx, hy, hA, hscore⟩ := path_sound (opt_path σ o e u v .none)
      exact ⟨A, ⟨x, y, List.infix_iff_prefix_suffix.mpr ⟨u, hx, hu⟩,
        List.infix_iff_prefix_suffix.mpr ⟨v, hy, hv⟩, hA⟩, hscore.trans hz⟩
  · rintro z ⟨A, ⟨x, y, hx, hy, hA⟩, rfl⟩
    obtain ⟨u, hxu, hu⟩ := List.infix_iff_prefix_suffix.mp hx
    obtain ⟨v, hyv, hv⟩ := List.infix_iff_prefix_suffix.mp hy
    obtain ⟨hvalid, rfl, rfl⟩ := hA
    refine (path_le (path_complete σ o e A .none u v hxu hyv hvalid)).trans ?_
    exact le_listMax_of_member (mem_cells.mpr ⟨u, v, hu, hv, rfl⟩)

/-- The single local recurrence and maximization over ordinary affine interval tables agree. -/
theorem tableMax_eq_localTable {α : Type*} (σ : α → α → ℤ) (o e : ℤ) (xs ys : List α) :
    tableMax σ o e xs ys = localTable σ o e xs ys :=
  (tableMax_isGreatest ..).unique (localTable_isGreatest ..)

/-- Optimal complementarity for two strands written 5′ to 3′. Annotation precedes slicing,
so neither an internal start nor a gap restarts the position count. -/
def siteScore (w : ℕ → ℤ) (o e : ℤ) (m target : List Base) : ℤ :=
  tableMax (weightedPair w) o e (m.zipIdx 1) (target.reverse.zipIdx 1)

/-- The exact local score with the first-eleven profile and the published fixed gap costs. -/
def duplexScore : List Base → List Base → ℤ := siteScore positionWeight (-8) (-2)

/-- Unit weights erase the position labels: the local score is the maximum of ordinary
unweighted Gotoh table values over intervals on the antiparallel strands. -/
theorem siteScore_one (o e : ℤ) (m target : List Base) :
    siteScore (fun _ => 1) o e m target = localTable pairScore o e m target.reverse := by
  have h : weightedPair (fun _ => 1) = fun a b => pairScore a.1 b.1 := by
    funext a b
    simp [weightedPair]
  simpa [siteScore, tableMax_eq_localTable, h, List.zipIdx_map_fst] using
    localTable_map Prod.fst pairScore o e (m.zipIdx 1) (target.reverse.zipIdx 1)

/-- With unit weights and equal nonpositive gap costs this is the Smith–Waterman table on
unannotated bases. Without equal gap costs the appropriate specialization is affine Gotoh. -/
theorem siteScore_one_linear (g : ℤ) (hg : g ≤ 0) (m target : List Base) :
    siteScore (fun _ => 1) g g m target = SmithWaterman.swTab pairScore g m target.reverse := by
  rw [siteScore_one, SmithWaterman.swTab_eq_localScore _ _ hg]
  simp only [localTable, localScore, Gotoh.gotohTab_eq_nwScore _ _ _ g rfl rfl]

/-- Uniform rescaling of the entire score, including both gap costs, commutes with local
optimization for a nonnegative factor (also for zero). -/
theorem siteScore_scale (w : ℕ → ℤ) (k o e : ℤ) (hk : 0 ≤ k) (m target : List Base) :
    siteScore (fun p => k * w p) (k * o) (k * e) m target = k * siteScore w o e m target := by
  have h : weightedPair (fun p => k * w p) = fun a b => k * weightedPair w a b := by
    funext a b
    exact mul_assoc ..
  simp only [siteScore, tableMax_eq_localTable, localTable]
  rw [← listMax_scale _ hk]
  simp only [h, List.map_map, Function.comp_def, Gotoh.gotohTab_eq_gotohScore, gotohScore,
    gotohContNone, gotohAux_scale _ _ _ _ hk]

/-- A better pair at any positively weighted position strictly improves a fixed trace, even in
the presence of gap runs on either side. It need not improve an optimum attained elsewhere. -/
theorem replace_pair_strict (w : ℕ → ℤ) (o e : ℤ) (a b c : Base × ℕ)
    (hw : 0 < w a.2) (hbc : pairScore a.1 c.1 < pairScore a.1 b.1)
    (pre post : Alignment (Base × ℕ)) :
    affineScore (weightedPair w) o e (pre ++ (some a, some c) :: post) <
      affineScore (weightedPair w) o e (pre ++ (some a, some b) :: post) := by
  apply sub_pos.mp
  rw [replace_pair_delta]
  exact mul_pos hw (sub_pos.mpr hbc)

/-- With fixed physical inputs, the site score is achieved, and upper-bounds every affine trace
on an infix of the numbered microRNA and an infix of the antiparallel target. -/
theorem siteScore_isGreatest (w : ℕ → ℤ) (o e : ℤ) (m target : List Base) :
    IsGreatest {z | ∃ A, IsLocalAlignment A (m.zipIdx 1) (target.reverse.zipIdx 1) ∧
      affineScore (weightedPair w) o e A = z} (siteScore w o e m target) :=
  tableMax_isGreatest ..

/-! ## Filtering and reporting scored sites -/

/-- The species pairs for which John et al. give identity thresholds. -/
inductive Comparison where
  | humanMouse | humanRat | zebrafishFugu
  deriving DecidableEq, Repr

/-- Evidence for a counterpart of this same miRNA site. The two positions refer to columns in
aligned UTRs (not the transcript positions used for reporting). Counts use the supplied site
alignment; `orthologousUTRs` records whether the UTRs belong to orthologous genes. -/
structure SiteComparison where
  /-- The reference and counterpart species being compared. -/
  species : Comparison
  /-- Whether the two aligned UTRs belong to orthologous genes. -/
  orthologousUTRs : Bool
  /-- Position of the reference hit in the aligned UTR coordinates. -/
  referenceColumn : ℕ
  /-- Position of the counterpart hit in the same aligned coordinate system. -/
  counterpartColumn : ℕ
  /-- Number of identical residues in the site comparison. -/
  identical : ℕ
  /-- Number of residues compared, the denominator of the sequence identity. -/
  compared : ℕ
  /-- Complementarity score of the match in the counterpart genome. -/
  counterpartScore : ℤ
  /-- Formation energy of that same counterpart duplex, in kcal/mol. -/
  counterpartEnergy : ℚ
  deriving DecidableEq, Repr

/-- The raw site-score and formation-energy gates, before conservation. Energy is supplied in
kcal/mol as an exact rational; both published inequalities are strict. -/
def candidateSite (score : ℤ) (energy : ℚ) : Bool := decide (90 < score ∧ energy < -17)

/-- Only a site that passes the candidate thresholds in the counterpart genome can witness
conservation. It must be orthologous, within ten aligned residues, and meet the inclusive
identity threshold: 90 percent for human–mouse or human–rat, 70 percent for zebrafish–fugu.
Empty or inconsistent identity counts do not witness conservation. -/
def conserved (v : SiteComparison) : Bool :=
  let pct := match v.species with
    | .humanMouse | .humanRat => 90
    | .zebrafishFugu => 70
  candidateSite v.counterpartScore v.counterpartEnergy && v.orthologousUTRs &&
    decide (v.referenceColumn ≤ v.counterpartColumn + 10 ∧
      v.counterpartColumn ≤ v.referenceColumn + 10 ∧ 0 < v.compared ∧ v.identical ≤ v.compared ∧
      pct * v.compared ≤ 100 * v.identical)

/-- One scored reference-transcript hit with its formation energy and counterpart observations.
`position` is a nucleotide coordinate on `transcript`; unlike `referenceColumn`, it is local to
that transcript rather than to a cross-species alignment. -/
structure Hit (Transcript MiRNA : Type*) where
  /-- The reference transcript on which this hit occurs. -/
  transcript : Transcript
  /-- The microRNA paired at this site. -/
  mirna : MiRNA
  /-- Nucleotide position of the site on the reference transcript. -/
  position : ℕ
  /-- Complementarity score for the site, for example `duplexScore` on its duplex. -/
  score : ℤ
  /-- Free energy of formation of the aligned duplex, in kcal/mol. -/
  energy : ℚ
  /-- Site observations for the same or homologous miRNA in the comparison species. -/
  counterparts : List SiteComparison
  deriving DecidableEq, Repr

variable {T M : Type*}

/-- A predicted hit passes both candidate thresholds and has at least one conserved counterpart.
In particular, human–mouse and human–rat evidence are alternatives, not joint requirements. -/
def retained (h : Hit T M) : Bool := candidateSite h.score h.energy && h.counterparts.any conserved

/-- The complete filter, with no ranking or suppression yet. -/
theorem retained_iff (h : Hit T M) : retained h = true ↔
    90 < h.score ∧ h.energy < -17 ∧ ∃ v ∈ h.counterparts, conserved v = true := by
  simp [retained, candidateSite, List.any_eq_true, and_assoc]

/-- Rank by decreasing score, then increasing energy. Equal score and energy give equal rank. -/
def ranksBefore (a b : Hit T M) : Bool :=
  decide (b.score < a.score ∨ (a.score = b.score ∧ a.energy ≤ b.energy))

private theorem ranks_trans (a b c : Hit T M) : ranksBefore a b → ranksBefore b c →
    ranksBefore a c := by
  simp only [ranksBefore, decide_eq_true_eq]
  rintro (h | ⟨h, he⟩) (k | ⟨k, ke⟩)
  · exact Or.inl (k.trans h)
  · exact Or.inl (k ▸ h)
  · exact Or.inl (h ▸ k)
  · exact Or.inr ⟨h.trans k, he.trans ke⟩

private theorem ranks_total (a b : Hit T M) : (ranksBefore a b || ranksBefore b a) = true := by
  simp only [ranksBefore, Bool.or_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy a.score b.score with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases le_total a.energy b.energy with he | he
    · exact Or.inl (Or.inr ⟨h, he⟩)
    · exact Or.inr (Or.inr ⟨h.symm, he⟩)
  · exact Or.inl (Or.inl h)

/-- Retained hits in descending score order, using lower energy to break score ties. -/
def rankedHits (hits : List (Hit T M)) : List (Hit T M) :=
  (hits.filter retained).mergeSort ranksBefore

/-- Ranking orders the retained hits by both keys. -/
theorem rankedHits_ordered (hits : List (Hit T M)) : (rankedHits hits).Pairwise
    (fun a b => ranksBefore a b = true) := List.pairwise_mergeSort ranks_trans ranks_total _

/-- No hit is introduced or lost at the ranking stage except those rejected by the filter. -/
theorem mem_rankedHits {h : Hit T M} {hits : List (Hit T M)} :
    h ∈ rankedHits hits ↔ h ∈ hits ∧ retained h = true := by
  rw [rankedHits, List.mem_mergeSort, List.mem_filter]

/-- Competing hits come from different miRNAs on the same transcript at the same position or
within 25 nucleotides, inclusive. This is a distance between sites, not an interval overlap. -/
def competes [DecidableEq T] [DecidableEq M] (a b : Hit T M) : Bool :=
  decide (a.transcript = b.transcript ∧ a.mirna ≠ b.mirna ∧
    a.position ≤ b.position + 25 ∧ b.position ≤ a.position + 25)

variable [DecidableEq T] [DecidableEq M]

/-- Scan a ranked list. Keep its first hit, remove the hits competing with it, and repeat on the
remaining list. Thus suppression is by a reported hit, not by a transitive proximity cluster. -/
def suppressNearby : List (Hit T M) → List (Hit T M)
  | [] => []
  | h :: hs => h :: suppressNearby (hs.filter fun t => !competes h t)
termination_by hs => hs.length
decreasing_by
  apply Nat.lt_succ_of_le
  simpa using List.length_filter_le (fun t : {t // t ∈ hs} => !competes h t.val) hs.attach

private theorem suppress_sublist (l : List (Hit T M)) : (suppressNearby l).Sublist l := by
  cases l with
  | nil => rw [suppressNearby]
  | cons h hs =>
    rw [suppressNearby]
    exact ((suppress_sublist _).trans List.filter_sublist).cons_cons h
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem suppress_separated (l : List (Hit T M)) :
    (suppressNearby l).Pairwise (fun a b => competes a b = false) := by
  cases l with
  | nil => rw [suppressNearby]; exact .nil
  | cons h hs =>
    rw [suppressNearby, List.pairwise_cons]
    refine ⟨fun x hx => ?_, suppress_separated _⟩
    have hm := (suppress_sublist _).subset hx
    simpa using (List.mem_filter.mp hm).2
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem suppress_covers {h : Hit T M} (l : List (Hit T M))
    (hl : l.Pairwise (fun a b => ranksBefore a b = true)) (hh : h ∈ l) :
    h ∈ suppressNearby l ∨
    ∃ w ∈ suppressNearby l, competes w h = true ∧ ranksBefore w h = true := by
  cases heq : l with
  | nil => simp [heq] at hh
  | cons x xs =>
    rw [heq] at hh hl
    rw [suppressNearby]
    rcases List.mem_cons.mp hh with rfl | hm
    · exact Or.inl List.mem_cons_self
    · obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
      by_cases hc : competes x h = true
      · exact Or.inr ⟨x, List.mem_cons_self, hc, hx h hm⟩
      · have hmem : h ∈ xs.filter (fun t => !competes x t) := by simp [hm, hc]
        rcases suppress_covers _ (hxs.sublist List.filter_sublist) hmem with hp | ⟨w, hw, hc', hr⟩
        · exact Or.inl (List.mem_cons_of_mem _ hp)
        · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hc', hr⟩
termination_by l.length
decreasing_by rw [heq]; exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Report retained sites in rank order, suppressing competing hits within 25 nucleotides of
an already reported hit. The paper does not specify what to do with equal ranks or overlapping
neighborhoods; here ties keep input order and only retained winners suppress other hits. -/
def reportHits (hits : List (Hit T M)) : List (Hit T M) := suppressNearby (rankedHits hits)

/-- Every reported hit is retained, and reporting preserves the two-key ranking. -/
theorem reportHits_sublist (hits : List (Hit T M)) : (reportHits hits).Sublist (rankedHits hits) :=
  suppress_sublist _

/-- Two reported hits cannot compete. -/
theorem reportHits_separated (hits : List (Hit T M)) :
    (reportHits hits).Pairwise (fun a b => competes a b = false) := suppress_separated _

/-- Every retained input hit is reported or directly suppressed by a reported, at-least-as-good
competitor. A rejected hit or a hit that was itself suppressed cannot suppress another. -/
theorem reportHits_covers {h : Hit T M} {hits : List (Hit T M)} (hm : h ∈ hits)
    (hr : retained h = true) : h ∈ reportHits hits ∨
    ∃ w ∈ reportHits hits, competes w h = true ∧ ranksBefore w h = true :=
  suppress_covers _ (rankedHits_ordered _) (mem_rankedHits.mpr ⟨hm, hr⟩)

end CSLibExt.Bioinformatics.Regulatory.MiRNADuplexScore
