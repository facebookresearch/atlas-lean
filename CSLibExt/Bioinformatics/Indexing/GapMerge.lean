/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.SuffixArrayBWT
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Dense Gap refinement of collection Burrows–Wheeler transforms

In the dense Gap pass, each occurrence of a source
identifier consumes the next character of that source's transform. The pass distributes the
identifiers, not the suffix positions, stably into character buckets. We distinguish the
ordered end markers and retain the local row order even for ties at a truncated context.
The executable functions accept raw lists. The ordering, BWT, LCP and completion guarantees
are for genuine subcollection transforms (`sourceBWTs`), not arbitrary symbol streams.

Holt and McMillan introduced the multi-string BWT merge (*Merging of multi-string BWTs with
applications*, Bioinformatics 30(24), 3524–3531, 2014,
<https://doi.org/10.1093/bioinformatics/btu584>).
Egidi and Manzini extended it to LCP merging in *Lightweight BWT and LCP Merging via the Gap
Algorithm* (SPIRE 2017, LNCS 10508, 176–190, <https://doi.org/10.1007/978-3-319-67428-5_15>).
The specification here follows equations (1)–(3), Property 1 and Phase 2 of Egidi, Louza,
Manzini and Telles, *External memory BWT and LCP computation for sequence collections with
applications*, Algorithms for Molecular Biology 14:6, 2019,
<https://doi.org/10.1186/s13015-019-0140-0>. No external-memory or time bound is asserted.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Indexing.GapMerge

open Cslib.Algorithms.Lean.SuffixArray

variable {m σ k : Nat}

/-- A row records a string and a suffix start, including the position of its terminator. -/
abbrev Row (w : Fin m → List (Fin σ)) := (i : Fin m) × Fin ((w i).length + 1)

/-- Encode a word’s end marker by its global word index, below all ordinary letters. -/
def marker (i : Fin m) : Fin (m + σ) := ⟨i.val, by omega⟩

/-- Embed an ordinary alphabet symbol above the collection’s `m` distinct end markers. -/
def letter (a : Fin σ) : Fin (m + σ) := ⟨m + a.val, by omega⟩

/-- The suffix stops at its own end marker; markers are strictly below every ordinary symbol. -/
def context (w : Fin m → List (Fin σ)) (r : Row w) : List (Fin (m + σ)) :=
  ((w r.1).drop r.2.val).map letter ++ [marker r.1]

/-- The preceding character wraps within the string, never into a different string. -/
def preceding (w : Fin m → List (Fin σ)) (r : Row w) : Fin (m + σ) :=
  if h : r.2.val = 0 then marker r.1 else letter ((w r.1)[r.2.val - 1]'(by have := r.2.isLt; omega))

/-- Enumerate every tagged suffix start, including each word’s terminator, in input order. -/
def rows (w : Fin m → List (Fin σ)) : List (Row w) :=
  (List.finRange m).flatMap fun i => (List.finRange ((w i).length + 1)).map (Sigma.mk i)

/-- Stably sort a list by its key, using the linear order on keys. -/
def ordered {α β : Type*} [LinearOrder β] (key : α → β) (xs : List α) : List α :=
  xs.mergeSort fun a b => decide (key a ≤ key b)

/-- Actual source transforms. Each subcollection is sorted independently and retains global
marker numbers; no global suffix ranks are passed to the merge. -/
def sourceBWTs (w : Fin m → List (Fin σ)) (source : Fin m → Fin k) (s : Fin k) :
    List (Fin (m + σ)) :=
  (ordered (context w) ((rows w).filter fun r => source r.1 == s)).map (preceding w)

/-- Keep the elements with the requested source ID, in their original order. -/
def slice {α : Type*} (src : α → Fin k) (s : Fin k) (xs : List α) :=
  xs.filter fun x => src x == s

/-- Raw interleaving representation: concatenation gives the source requests in order.
On genuine input, `levels` groups the requests into nonempty equal-prefix blocks.
The type itself also admits empty blocks and arbitrary request counts. -/
abbrev Blocks (k : Nat) := List (List (Fin k))

/-- Consume requests in order, returning successful (source, item) pairs and remaining
streams. Skip requests to exhausted streams. -/
def scan {α : Type*} (q : Fin k → List α) : List (Fin k) →
    List (Fin k × α) × (Fin k → List α)
  | [] => ([], q)
  | s :: z =>
    match q s with
    | [] => scan q z
    | c :: t =>
      let (rest, q') := scan (fun u => if u = s then t else q u) z
      ((s, c) :: rest, q')

private def scanBlocks {α : Type*} (q : Fin k → List α) : Blocks k → List (List (Fin k × α))
  | [] => []
  | b :: bs =>
    let (items, q') := scan q b
    items :: scanBlocks q' bs

private def buckets {α : Type*} {d : Nat} (key : α → Fin d) (bs : List (List α)) : List (List α) :=
  (List.finRange d).flatMap fun c => (bs.map (slice key c)).filter (!·.isEmpty)

private def scatter {d : Nat} (q : Fin k → List (Fin d))
    (acc : Fin d → List (Fin k)) : List (Fin k) → (Fin d → List (Fin k)) × (Fin k → List (Fin d))
  | [] => (acc, q)
  | s :: z =>
    match q s with
    | [] => scatter q acc z
    | c :: cs => scatter (fun u => if u = s then cs else q u)
        (fun key => if key = c then s :: acc c else acc key) z

private def distribute {d : Nat} (q : Fin k → List (Fin d)) : Blocks k → Fin d → Blocks k
  | [] => fun _ => []
  | b :: bs =>
    let (bucket, q') := scatter q (fun _ => []) b
    let tails := distribute q' bs
    fun c => match bucket c with
      | [] => tails c
      | x :: xs => (x :: xs).reverse :: tails c

/-- Read the next symbol for each source request and put its ID in that symbol's bucket.
Skip requests to exhausted sources; empty old blocks contribute no segment. Each nonempty
segment keeps encounter order. On genuine streams and their previous `levels` state, the
segments in character order are the next prefix blocks. -/
@[no_expose] def pass {d : Nat} (q : Fin k → List (Fin d)) (z : Blocks k) : Blocks k :=
  (List.finRange d).flatMap (distribute q z)

private theorem scatter_spec {d : Nat} (q : Fin k → List (Fin d)) (acc : Fin d → List (Fin k))
    (z : List (Fin k)) :
    scatter q acc z = (fun c => (((slice Prod.snd c (scan q z).1).map Prod.fst).reverse ++ acc c),
      (scan q z).2) := by
  induction z generalizing q acc with
  | nil => simp [scatter, scan, slice]
  | cons s z ih =>
    cases eq : q s with
    | nil => simpa [scatter, scan, eq] using ih q acc
    | cons c cs =>
      simp only [scatter, scan, eq, ih, Prod.mk.injEq, and_true]
      funext ch
      by_cases h : ch = c <;> simp [slice, h, Ne.symm, List.reverse_cons, List.append_assoc]

private theorem distribute_spec {d : Nat} (q : Fin k → List (Fin d)) (z : Blocks k) (c : Fin d) :
    distribute q z c = (((scanBlocks q z).map (slice Prod.snd c)).filter (!·.isEmpty)).map
      (List.map Prod.fst) := by
  induction z generalizing q with
  | nil => rfl
  | cons b bs ih =>
    simp only [distribute, scatter_spec, List.append_nil, scanBlocks, List.map_cons,
      List.filter_cons]
    generalize slice Prod.snd c (scan q b).1 = l
    cases l with
    | nil => simp [ih]
    | cons p ps =>
      have hn : ((p.1 :: ps.map Prod.fst).reverse) ≠ [] := by simp
      split <;> rename_i eq
      · exact (hn eq).elim
      · rw [← eq, List.reverse_reverse]
        simp [ih]

private theorem pass_eq {d : Nat} (q : Fin k → List (Fin d)) (z : Blocks k) :
    pass q z = (buckets Prod.snd (scanBlocks q z)).map (List.map Prod.fst) := by
  simp only [pass, buckets, List.map_flatMap]
  exact List.flatMap_congr fun c _ => distribute_spec q z c

private def seed {α : Type*} (q : Fin k → List α) : Blocks k :=
  let ids := (List.finRange k).flatMap fun s => (q s).map fun _ => s
  [ids].filter (!·.isEmpty)

/-- Run exactly `h` dense passes, starting with one request per input symbol in source order.
For genuine subcollection BWTs the result is the depth-`h` prefix partition. -/
@[no_expose] def levels {d : Nat} (q : Fin k → List (Fin d)) : Nat → Blocks k
  | 0 => seed q
  | h + 1 => pass q (levels q h)

/-- Depth zero requests every symbol once in consecutive source runs. A nonempty input has
one initial block; an empty family of symbols has no blocks. -/
theorem levels_zero {d : Nat} (q : Fin k → List (Fin d)) :
    levels q 0 = [((List.finRange k).flatMap fun s => (q s).map fun _ => s)].filter
      (!·.isEmpty) := by
  rw [levels, seed]

/-- Applying one dense pass to the state at depth `h` yields the state at depth `h + 1`.
This transition also holds for raw streams without asserting that they are BWTs. -/
theorem pass_levels {d : Nat} (q : Fin k → List (Fin d)) (h : Nat) :
    pass q (levels q h) = levels q (h + 1) := by rw [levels]

private theorem scan_spec {α β : Type*} (src : α → Fin k) (val : α → β)
    (xs : List α) (tail : Fin k → List β) :
    scan (fun s => (slice src s xs).map val ++ tail s) (xs.map src) =
      (xs.map (fun x => (src x, val x)), tail) := by
  induction xs with
  | nil => simp [slice, scan]
  | cons x xs ih =>
    set q := fun s => (slice src s (x :: xs)).map val ++ tail s with hq
    have head : q (src x) = val x :: ((slice src (src x) xs).map val ++ tail (src x)) := by
      simp [hq, slice]
    simp only [List.map_cons, scan, head]
    have h : (fun u => if u = src x then (slice src (src x) xs).map val ++ tail (src x)
        else q u) = (fun u => (slice src u xs).map val ++ tail u) := by
      funext u
      by_cases e : u = src x <;> simp [e, hq, slice, Ne.symm]
    rw [h, ih]

private theorem scanBlocks_spec {α β : Type*} (src : α → Fin k) (val : α → β)
    (bs : List (List α)) :
    scanBlocks (fun s => (slice src s bs.flatten).map val) (bs.map (List.map src)) =
      bs.map (List.map fun x => (src x, val x)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, scanBlocks]
    have step := scan_spec src val b (fun s => (slice src s bs.flatten).map val)
    simp only [slice, List.filter_append, List.map_append] at step ih ⊢
    rw [step, ih]

private def leftRow (w : Fin m → List (Fin σ)) (r : Row w) : Row w :=
  ⟨r.1, r.2 - 1⟩

private theorem context_left (w : Fin m → List (Fin σ)) (r : Row w) :
    context w (leftRow w r) = preceding w r :: (if r.2.val = 0 then [] else context w r) := by
  obtain ⟨i, j⟩ := r
  by_cases hj : j = 0
  · subst j
    simp [context, leftRow, preceding]
  · have hpos : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hb : j.val - 1 < (w i).length := by have := j.isLt; omega
    have he := List.drop_eq_getElem_cons hb
    rw [show j.val - 1 + 1 = j.val by omega] at he
    simp [context, leftRow, preceding, hpos, Fin.val_sub_one_of_ne_zero hj, he]

private theorem context_inj (w : Fin m → List (Fin σ)) : Function.Injective (context w) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ eq
  have e' : i = j := Fin.ext (by simpa [context, marker] using congrArg List.getLast? eq)
  subst j
  have l := congrArg List.length eq
  simp [context] at l
  have := p.isLt
  have := q.isLt
  have : p = q := Fin.ext (by omega)
  subst q
  rfl

private theorem left_perm (w : Fin m → List (Fin σ)) :
    ((rows w).map (leftRow w)).Perm (rows w) := by
  simp only [rows, List.map_flatMap, List.map_map]
  apply List.Perm.flatMap_left
  intro i _
  let e : Equiv.Perm (Fin ((w i).length + 1)) :=
    ⟨(· - 1), (· + 1), fun _ => sub_add_cancel .., fun _ => add_sub_cancel_right ..⟩
  simpa [Function.comp_def, leftRow, e] using
    (e.map_finRange_perm.map (fun j => (⟨i, j⟩ : Row w)))

private theorem take_mono {α : Type*} [LinearOrder α] (h : Nat) :
    Monotone (List.take (α := α) h) := by
  intro u v huv
  obtain hl | rfl := huv.lt_or_eq
  · clear huv
    change List.Lex (· < ·) u v at hl
    induction hl generalizing h with
    | nil => cases h with
      | zero => simp
      | succ _ => exact le_of_lt List.Lex.nil
    | rel hab => cases h with
      | zero => simp
      | succ _ => exact le_of_lt (List.Lex.rel hab)
    | cons _ ih => cases h with
      | zero => simp
      | succ n => exact List.cons_le_cons _ (ih n)
  · rfl

private theorem same_char {w : Fin m → List (Fin σ)} {a b : Row w}
    (hc : preceding w a = preceding w b) (hne : a ≠ b) : a.2.val ≠ 0 ∧ b.2.val ≠ 0 := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  by_cases hp : p.val = 0 <;> by_cases hq : q.val = 0
  · have hij : i = j := Fin.ext (by simpa [preceding, hp, hq, marker] using hc)
    subst j
    exact (hne (by congr 1; exact Fin.ext (hp.trans hq.symm))).elim
  · have h := congrArg Fin.val hc
    simp only [preceding, hp, hq, dite_true, dite_false, marker, letter] at h
    have := i.isLt
    omega
  · have h := congrArg Fin.val hc
    simp only [preceding, hp, hq, dite_true, dite_false, marker, letter] at h
    have := j.isLt
    omega
  · exact ⟨hp, hq⟩

private def Within {α : Type*} (R : α → α → Prop) (bs : List (List α)) :=
  ∀ b ∈ bs, b.Pairwise R

private def Between {α : Type*} (R : α → α → Prop) (bs : List (List α)) :=
  bs.Pairwise (fun b c => ∀ a ∈ b, ∀ d ∈ c, R a d)

private theorem fin_asc (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  simp

private theorem buck_within {α : Type*} {d : Nat} (key : α → Fin d) {R T : α → α → Prop}
    {bs : List (List α)} (hr : Within R bs) (step : ∀ a b, key a = key b → R a b → T a b) :
    Within T (buckets key bs) := by
  intro l hl
  obtain ⟨c, _, h⟩ := List.mem_flatMap.mp hl
  obtain ⟨old, ho, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  apply ((hr _ ho).filter _).imp_of_mem
  intro a b ha hb hab
  exact step a b ((beq_iff_eq.mp (List.mem_filter.mp ha).2).trans
    (beq_iff_eq.mp (List.mem_filter.mp hb).2).symm) hab

private theorem buck_between {α : Type*} {d : Nat} (key : α → Fin d) {R T : α → α → Prop}
    {bs : List (List α)} (hr : Between R bs)
    (diff : ∀ a b, key a < key b → T a b) (same : ∀ a b, key a = key b → R a b → T a b) :
    Between T (buckets key bs) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro c _
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    apply hr.imp
    intro a b hab x hx y hy
    have h := List.mem_filter.mp hx
    have g := List.mem_filter.mp hy
    exact same x y ((beq_iff_eq.mp h.2).trans (beq_iff_eq.mp g.2).symm) (hab x h.1 y g.1)
  · apply (fin_asc d).imp
    intro c c' h l hl l' hl' x hx y hy
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hl).1
    obtain ⟨old', _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hl').1
    apply diff
    rw [show key x = c from beq_iff_eq.mp (List.mem_filter.mp hx).2,
      show key y = c' from beq_iff_eq.mp (List.mem_filter.mp hy).2]
    exact h

private theorem slice_perm {α : Type*} (key : α → Fin k) (xs : List α) :
    ((List.finRange k).flatMap (fun c => slice key c xs)).Perm xs := by
  classical
  apply List.perm_iff_count.mpr
  intro a
  have aux (cs : List (Fin k)) :
      (cs.flatMap (fun c => slice key c xs)).count a = cs.count (key a) * xs.count a := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.count_append, ih, List.count_cons]
      by_cases e : key a = c
      · subst c
        simp [slice, List.count_filter, Nat.add_mul, Nat.add_comm]
      · have hnot : a ∉ slice key c xs := by simp [slice, e]
        simp [List.count_eq_zero.mpr hnot, Ne.symm e]
  rw [aux, List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _), Nat.one_mul]

private theorem buckets_flat {α : Type*} (key : α → Fin k) (bs : List (List α)) :
    (buckets key bs).flatten = (List.finRange k).flatMap (fun c => slice key c bs.flatten) := by
  unfold buckets
  generalize List.finRange k = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.flatten_filter_not_isEmpty, ih,
      slice, List.filter_flatten]
    rfl

private theorem sort_pw {α β : Type*} [LinearOrder β] (key : α → β) (xs : List α) :
    (ordered key xs).Pairwise (fun a b => key a ≤ key b) := by
  simpa [ordered] using List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
    (fun _ _ _ h g => by simpa using le_trans (of_decide_eq_true h) (of_decide_eq_true g))
    (fun x y => by simpa using le_total (key x) (key y)) xs

private theorem sort_perm {α β : Type*} [LinearOrder β] (key : α → β) (xs : List α) :
    (ordered key xs).Perm xs := List.mergeSort_perm ..

/-- Read a tagged suffix row’s source subcollection from its word’s assignment. -/
def wordSrc {w : Fin m → List (Fin σ)} (g : Fin m → Fin k) (a : Row w) := g a.1

/-- Fully sorted tagged rows of one specified input subcollection. -/
def localRows (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (s : Fin k) :=
  ordered (context w) (slice (wordSrc g) s (rows w))

private def groups (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) : Nat → List (List (Row w))
  | 0 => [((List.finRange k).flatMap (localRows w g))].filter (!·.isEmpty)
  | h + 1 => (buckets (preceding w) (groups w g h)).map (List.map (leftRow w))

private theorem groups_perm (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) :
    (groups w g h).flatten.Perm (rows w) := by
  induction h with
  | zero =>
    simp only [groups, List.flatten_filter_not_isEmpty, List.flatten_singleton]
    exact (List.Perm.flatMap_left _ (fun c _ => sort_perm _ _)).trans (slice_perm (wordSrc g) _)
  | succ h ih =>
    simp only [groups, ← List.map_flatten, buckets_flat]
    exact (((slice_perm _ _).trans ih).map _).trans (left_perm w)

private def short (w : Fin m → List (Fin σ)) (h : Nat) (a : Row w) := (context w a).take h

private def tie (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (a : Row w) :=
  toLex (g a.1, context w a)

private theorem left_tie {w : Fin m → List (Fin σ)} {g : Fin m → Fin k} {a b : Row w}
    (hc : preceding w a = preceding w b) (ht : tie w g a ≤ tie w g b) :
    tie w g (leftRow w a) ≤ tie w g (leftRow w b) := by
  by_cases he : a = b
  · simp [he]
  have hp := same_char hc he
  simp only [tie, Prod.Lex.toLex_le_toLex] at ht ⊢
  rcases ht with h | ⟨h, ht⟩
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    simpa only [context_left, hp.1, hp.2, ite_false, hc] using List.cons_le_cons (preceding w b) ht

private theorem groups_order (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) :
    Within (fun a b => short w h a = short w h b ∧ tie w g a ≤ tie w g b) (groups w g h) ∧
    Between (fun a b => short w h a < short w h b) (groups w g h) := by
  induction h with
  | zero =>
    constructor
    · intro b hb
      have e := (List.mem_singleton.mp (List.mem_filter.mp hb).1)
      subst b
      simp only [short, List.take_zero, true_and]
      apply List.pairwise_flatMap.mpr
      constructor
      · intro s _
        apply (sort_pw (context w) (slice (wordSrc g) s (rows w))).imp_of_mem
        intro a b ha hb h
        have hs (r : Row w) (hr : r ∈ localRows w g s) : g r.1 = s :=
          beq_iff_eq.mp (List.mem_filter.mp ((sort_perm _ _).mem_iff.mp hr)).2
        exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨(hs a ha).trans (hs b hb).symm, h⟩)
      · apply (fin_asc k).imp
        intro s t h a ha b hb
        have es : g a.1 = s := beq_iff_eq.mp (List.mem_filter.mp ((sort_perm _ _).mem_iff.mp ha)).2
        have et : g b.1 = t := beq_iff_eq.mp (List.mem_filter.mp ((sort_perm _ _).mem_iff.mp hb)).2
        exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (es ▸ et ▸ h))
    · apply List.Pairwise.filter
      simp
  | succ h ih =>
    constructor
    · intro l hl
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
      rw [List.pairwise_map]
      apply buck_within (preceding w) ih.1 _ b hb
      intro a b hc ⟨he, ht⟩
      refine ⟨?_, left_tie hc ht⟩
      by_cases e : a = b
      · simp [e]
      have hp := same_char hc e
      simpa only [short, context_left, hp.1, hp.2, ite_false, List.take_succ_cons, hc,
        List.cons.injEq, true_and] using he
    · unfold Between
      simp only [groups, List.pairwise_map, List.forall_mem_map]
      apply buck_between (preceding w) ih.2
      · intro a b hc
        simp only [short, context_left, List.take_succ_cons]
        exact List.Lex.rel hc
      · intro a b hc ht
        have hp := same_char hc (fun e => (ne_of_lt ht) (e ▸ rfl))
        simp only [short, context_left, hp.1, hp.2, ite_false, List.take_succ_cons, hc]
        exact List.Lex.cons ht

private theorem projected_blocks {α β : Type*} (f : α → β) (key : β → Fin k)
    (bs : List (List α)) : buckets key (bs.map (List.map f)) =
      (buckets (key ∘ f) bs).map (List.map f) := by
  simp only [buckets, List.map_flatMap]
  apply List.flatMap_congr
  intro c _
  have comm (ls : List (List α)) : (ls.map (List.map f)).filter (!·.isEmpty) =
      (ls.filter (!·.isEmpty)).map (List.map f) := by
    rw [List.filter_map]
    simp only [List.isEmpty_map, Function.comp_def]
  rw [← comm, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  simp [slice, List.filter_map, Function.comp_def]

private theorem ordered_groups (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) :
    (groups w g h).flatten.Pairwise (fun a b =>
      short w h a < short w h b ∨ short w h a = short w h b ∧ tie w g a ≤ tie w g b) := by
  have H := groups_order w g h
  exact List.pairwise_flatten.mpr ⟨fun b hb => (H.1 b hb).imp Or.inr,
    H.2.imp (fun hab x hx y hy => Or.inl (hab x hx y hy))⟩

private theorem local_slice (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) (s : Fin k) :
    slice (wordSrc g) s (groups w g h).flatten = localRows w g s := by
  refine List.Perm.eq_of_pairwise (le := fun a b => context w a ≤ context w b)
    (fun _ _ _ _ ha hb => context_inj w (le_antisymm ha hb)) ?_ (sort_pw _ _) ?_
  · apply ((ordered_groups w g h).filter _).imp_of_mem
    intro a b ha hb hab
    have ea : g a.1 = s := beq_iff_eq.mp (List.mem_filter.mp ha).2
    have eb : g b.1 = s := beq_iff_eq.mp (List.mem_filter.mp hb).2
    rcases hab with hlt | ⟨_, ht⟩
    · exact le_of_not_gt fun hba => (not_le_of_gt hlt) (take_mono h hba.le)
    · simpa [tie, Prod.Lex.toLex_le_toLex, ea, eb] using ht
  · exact ((groups_perm w g h).filter _).trans (sort_perm _ _).symm

/-- Each source transform is the `preceding` image of that source's slice of the depth-`h`
groups, flattened in order. -/
private theorem sourceBWTs_eq_slices (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) :
    sourceBWTs w g = fun s => (slice (wordSrc g) s (groups w g h).flatten).map (preceding w) := by
  funext s
  exact congrArg (List.map (preceding w)) (local_slice w g h s).symm

private theorem levels_groups (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) :
    levels (sourceBWTs w g) h = (groups w g h).map (List.map (wordSrc g)) := by
  induction h with
  | zero =>
    simp only [levels, seed, groups]
    have e : (List.finRange k).flatMap (fun s => (sourceBWTs w g s).map fun _ => s) =
        (((List.finRange k).flatMap (localRows w g)).map (wordSrc g)) := by
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro s _
      change ((localRows w g s).map (preceding w)).map _ = _
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      exact (beq_iff_eq.mp (List.mem_filter.mp ((sort_perm _ _).mem_iff.mp ha)).2).symm
    rw [e]
    cases (List.finRange k).flatMap (localRows w g) <;> rfl
  | succ h ih =>
    rw [levels, ih, pass_eq, sourceBWTs_eq_slices w g h, scanBlocks_spec, projected_blocks]
    simp [groups, List.map_map, Function.comp_def, wordSrc, leftRow]

/-- Mark the first entry of each nonempty raw block and no other entry. Empty blocks
contribute no cells. -/
def cells {α : Type*} (bs : List (List α)) : List Bool :=
  bs.flatMap fun b => match b with | [] => [] | _ :: t => true :: t.map (fun _ => false)

private theorem cells_cons {α : Type*} (b : List α) (bs : List (List α)) :
    cells (b :: bs) = (match b with | [] => [] | _ :: t => true :: t.map (fun _ => false)) ++
      cells bs := rfl

private def startFlags {β : Type*} [DecidableEq β] : Option β → List β → List Bool
  | _, [] => []
  | prev, x :: xs => decide (prev ≠ some x) :: startFlags (some x) xs

private theorem flags_append {β : Type*} [DecidableEq β] (p : Option β) (xs ys : List β) :
    startFlags p (xs ++ ys) = startFlags p xs ++ startFlags (xs.getLast?.or p) ys := by
  induction xs generalizing p with
  | nil => simp [startFlags]
  | cons x xs ih =>
    simp only [List.cons_append, startFlags, ih (some x)]
    cases xs with
    | nil => rfl
    | cons a l =>
      cases e : (a :: l).getLast? with
      | none => simp_all
      | some v => simp [e]

private theorem flags_const {β : Type*} [DecidableEq β] (c : β) (xs : List β)
    (eq : ∀ x ∈ xs, x = c) : startFlags (some c) xs = xs.map (fun _ => false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain rfl := eq x List.mem_cons_self
    simp [startFlags, ih (fun a ha => eq a (List.mem_cons_of_mem _ ha))]

private theorem block_flags {β : Type*} [LinearOrder β] [DecidableEq β] (ls : List (List β))
    (within : Within (· = ·) ls) (between : Between (· < ·) ls) (p : Option β)
    (prev : ∀ v ∈ p, ∀ x ∈ ls.flatten, v < x) :
    startFlags p ls.flatten = cells ls := by
  induction ls generalizing p with
  | nil => rfl
  | cons b bs ih =>
    have wb := within b List.mem_cons_self
    have wtail : Within (· = ·) bs := fun l hl => within l (List.mem_cons_of_mem _ hl)
    obtain ⟨rel, ord⟩ := List.pairwise_cons.mp between
    rw [List.flatten_cons, flags_append, cells_cons]
    cases b with
    | nil =>
      simp only [List.getLast?_nil, Option.none_or, startFlags, List.nil_append]
      exact ih wtail ord p (by simpa using prev)
    | cons x xs =>
      have eq := (List.pairwise_cons.mp wb).1
      have hpx : p ≠ some x := by
        rintro rfl
        exact (lt_irrefl x) (prev x (by simp) x (by simp))
      have e : (x :: xs).getLast? = some x := by
        rw [List.getLast?_eq_some_getLast (by simp)]
        have mem := List.getLast_mem (l := x :: xs) (by simp)
        rcases List.mem_cons.mp mem with h | h
        · rw [h]
        · rw [← eq _ h]
      rw [e, Option.some_or, ih wtail ord (some x) (by
        intro v hv y hy
        have hv' : v = x := by simpa [eq_comm] using hv
        obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp hy
        exact hv' ▸ rel l hl x List.mem_cons_self y hyl)]
      simp [startFlags, hpx, flags_const x xs (fun a ha => (eq a ha).symm)]

private theorem cells_map {α β : Type*} (f : α → β) (bs : List (List α)) :
    cells (bs.map (List.map f)) = cells bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [cells_cons, ih]

/-- The independently sorted tagged suffix rows of the whole collection. -/
def fullRows (w : Fin m → List (Fin σ)) := ordered (context w) (rows w)

private theorem short_agrees (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) :
    ((groups w g h).flatten.map (short w h)) = (fullRows w).map (short w h) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
  · apply List.pairwise_map.mpr
    exact (ordered_groups w g h).imp fun hab => hab.elim le_of_lt (fun e => e.1.le)
  · apply List.pairwise_map.mpr
    exact (sort_pw (context w) (rows w)).imp fun hab => take_mono h hab
  · exact (((groups_perm w g h).trans (sort_perm _ _).symm).map _)

private theorem flags_final (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) :
    cells (levels (sourceBWTs w g) h) = startFlags none ((fullRows w).map (short w h)) := by
  let bs := groups w g h
  have H := groups_order w g h
  rw [levels_groups, cells_map, ← short_agrees w g, List.map_flatten]
  rw [← cells_map (short w h) (groups w g h)]
  symm
  apply block_flags
  · intro b hb
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hb
    exact List.pairwise_map.mpr ((H.1 old hOld).imp fun hab => hab.1)
  · simpa only [Between, List.pairwise_map, List.forall_mem_map] using H.2
  · simp

private theorem rows_nodup (w : Fin m → List (Fin σ)) : (rows w).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply (List.nodup_finRange _).map
    intro p q eq
    exact eq_of_heq (Sigma.mk.inj eq).2
  · apply (List.nodup_finRange m).imp
    intro i j h r hi hj
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨q, _, eq⟩ := List.mem_map.mp hj
    exact h (congrArg Sigma.fst eq).symm

private theorem short_eq_iff (w : Fin m → List (Fin σ)) {a b : Row w} (ne : a ≠ b) (h : Nat) :
    short w h a = short w h b ↔ h ≤ lcp (context w a) (context w b) := by
  rw [le_lcp_iff]
  refine ⟨fun e => ⟨?_, e⟩, And.right⟩
  by_contra! hn
  have eqLen := congrArg List.length e
  simp only [short, List.length_take] at eqLen
  have ha : (context w a).length ≤ h := by omega
  have hb : (context w b).length ≤ h := by omega
  unfold short at e
  rw [List.take_of_length_le ha, List.take_of_length_le hb] at e
  exact ne (context_inj w e)

/-- Apply `f` to consecutive pairs in order; lists of length zero or one give no entries. -/
def adjacent {α β : Type*} (f : α → α → β) : List α → List β
  | x :: y :: xs => f x y :: adjacent f (y :: xs)
  | _ => []

/-- The independent LCP specification contains only interior entries, in final suffix order. -/
def interiorLCP (w : Fin m → List (Fin σ)) :=
  adjacent (fun a b => lcp (context w a) (context w b)) (fullRows w)

/-- Mark the first entry of each nonempty raw block, then omit the first entry overall.
Empty blocks contribute no bits. -/
def interiorBits (z : Blocks k) := (cells z).tail

private theorem flags_adj (w : Fin m → List (Fin σ)) (h : Nat) (l : List (Row w)) (nd : l.Nodup) :
    (startFlags none (l.map (short w h))).tail =
      (adjacent (fun a b => lcp (context w a) (context w b)) l).map (fun n => decide (n < h)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b xs =>
      have hn : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (e ▸ List.mem_cons_self)
      have tail := ih (List.nodup_cons.mp nd).2
      change startFlags (some (short w h a)) (short w h b :: _) = _
      simp only [startFlags, adjacent, List.map_cons]
      congr 1
      simp [short_eq_iff w hn]

/-- On genuine subcollection BWTs, an interior bit is set after pass `h` exactly when the
adjacent final LCP is smaller than `h`. The first pass to discover an LCP of `n` is `n + 1`,
regardless of which rows occupied those positions in earlier passes. -/
theorem interiorBits_levels (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) :
    interiorBits (levels (sourceBWTs w g) h) = (interiorLCP w).map (fun n => decide (n < h)) := by
  rw [interiorBits, flags_final]
  exact flags_adj w h _ ((sort_perm _ _).nodup_iff.mpr (rows_nodup w))

/-- Read the next available item of each requested source in flattened block order.
A request after that source is exhausted produces no item; unrequested items are not returned. -/
def decode {α : Type*} (q : Fin k → List α) (z : Blocks k) :=
  ((scan q z.flatten).1).map Prod.snd

private theorem decode_groups {α β : Type*} (src : α → Fin k) (val : α → β)
    (xs : List α) (z : Blocks k) (hz : z.flatten = xs.map src) :
    decode (fun s => (slice src s xs).map val) z = xs.map val := by
  rw [decode, hz]
  have H := scan_spec src val xs (fun _ => [])
  simpa only [List.append_nil, List.map_map, Function.comp_def] using
    congrArg (fun p => p.1.map Prod.snd) H

private theorem decodedRows (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) :
    decode (localRows w g) (levels (sourceBWTs w g) h) = (groups w g h).flatten := by
  have inp : localRows w g = fun s => (slice (wordSrc g) s (groups w g h).flatten).map id := by
    funext s
    simp [local_slice]
  rw [inp, decode_groups (wordSrc g) id _ _ (by rw [levels_groups, List.map_flatten])]
  simp

/-- Decode the depth-`h` interleaving of genuine subcollection BWTs by local row rank.
The resulting rows permute all suffix starts, ordered by truncated context, then source,
then full context within the source. The last tie break applies even at depth zero. -/
theorem levels_order (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) :
    let l := decode (localRows w g) (levels (sourceBWTs w g) h)
    l.Perm (fullRows w) ∧ l.Pairwise (fun a b =>
      (context w a).take h < (context w b).take h ∨
      (context w a).take h = (context w b).take h ∧
        (g a.1 < g b.1 ∨ g a.1 = g b.1 ∧ context w a ≤ context w b)) := by
  change (decode (localRows w g) _).Perm _ ∧ (decode (localRows w g) _).Pairwise _
  rw [decodedRows]
  refine ⟨(groups_perm w g h).trans (sort_perm _ _).symm, ?_⟩
  simpa only [tie, Prod.Lex.toLex_le_toLex, short] using ordered_groups w g h

private def need : List Nat → Nat
  | [] => 0
  | n :: ns => max (n + 1) (need ns)

private theorem done_iff (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat) :
    (interiorBits (levels (sourceBWTs w g) h)).all id = true ↔ need (interiorLCP w) ≤ h := by
  rw [interiorBits_levels]
  generalize interiorLCP w = ns
  induction ns with
  | nil => simp [need]
  | cons n ns ih => simpa [need, max_le_iff, Nat.succ_le_iff] using and_congr Iff.rfl ih

private theorem cells_all {α : Type*} {bs : List (List α)} (ha : (cells bs).tail.all id) :
    ∀ b ∈ bs, b.length ≤ 1 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases b with
    | nil => simpa [cells_cons] using ih (by simpa [cells_cons] using ha)
    | cons x xs =>
      cases xs with
      | cons y ys => simp [cells_cons] at ha
      | nil =>
        have hall : (cells bs).all id := by simpa [cells_cons] using ha
        simp only [List.forall_mem_cons, List.length_singleton, le_refl, true_and]
        apply ih
        exact List.all_eq_true.mpr fun z hz => List.all_eq_true.mp hall z (List.mem_of_mem_tail hz)

private theorem finish_rows (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat)
    (done : (interiorBits (levels (sourceBWTs w g) h)).all id) :
    (groups w g h).flatten = fullRows w := by
  rw [interiorBits, levels_groups, cells_map] at done
  apply List.Perm.eq_of_pairwise (le := fun a b => context w a ≤ context w b)
    (fun _ _ _ _ ha hb => context_inj w (le_antisymm ha hb)) _ (sort_pw _ _)
  · exact (groups_perm w g h).trans (sort_perm _ _).symm
  · apply List.pairwise_flatten.mpr
    constructor
    · intro b hb
      have len := cells_all done b hb
      rw [List.pairwise_iff_getElem]
      intro i j _ _ _
      omega
    · exact (groups_order w g h).2.imp fun rel a ha b hb => le_of_not_gt fun hba =>
        (not_le_of_gt (rel a ha b hb)) (take_mono h hba.le)

private theorem decode_final (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (h : Nat)
    (done : (interiorBits (levels (sourceBWTs w g) h)).all id) :
    decode (sourceBWTs w g) (levels (sourceBWTs w g) h) = (fullRows w).map (preceding w) := by
  conv_lhs => arg 1; rw [sourceBWTs_eq_slices w g h]
  rw [decode_groups (wordSrc g) (preceding w) (groups w g h).flatten
    (levels (sourceBWTs w g) h) (by rw [levels_groups, List.map_flatten]),
    finish_rows w g h done]

/-- Output at the stopping depth: the block state, its decoded symbols, and the accumulated
interior counters. On genuine subcollection BWTs these give the merged BWT and adjacent LCPs.
On arbitrary streams fuel may expire with a block unsplit; there is no separate failure flag. -/
structure Result (k d : Nat) where
  depth : Nat
  blocks : Blocks k
  bwt : List (Fin d)
  lcps : List Nat

private def loop {d : Nat} (q : Fin k → List (Fin d)) : Nat → Nat → Blocks k → List Nat → Result k d
  | fuel, h, z, ns =>
    let result := Result.mk h z (decode q z) ns
    if (interiorBits z).all id then result else
    match fuel with
    | 0 => result
    | f + 1 =>
      let z' := pass q z
      let ns' := List.zipWith (fun n b => if b then n else n + 1) ns (interiorBits z')
      loop q f (h + 1) z' ns'

private def size {α : Type*} (q : Fin k → List α) := ((List.finRange k).flatMap q).length

/-- Run until all interior bits are set or the total number of input symbols has been used
as pass fuel. Each bit still unset after a pass increments its counter. For genuine inputs
`sourceBWTs w g`, `merge_correct` proves that this fuel suffices and the output is the merged
BWT and adjacent LCPs. Other streams may return an unfinished state without a failure flag. -/
@[no_expose] def merge {d : Nat} (q : Fin k → List (Fin d)) : Result k d :=
  let z := seed q
  loop q (size q) 0 z ((interiorBits z).map fun _ => 0)

private theorem size_eq (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) :
    size (sourceBWTs w g) = (rows w).length := by
  have perm := (groups_perm w g 0).length_eq
  simp only [groups, List.flatten_filter_not_isEmpty, List.flatten_singleton] at perm
  rw [← perm]
  simp only [size, List.length_flatMap, sourceBWTs, List.length_map, localRows, slice, wordSrc]

private theorem context_bound (w : Fin m → List (Fin σ)) (a : Row w) :
    (context w a).length ≤ (rows w).length := by
  have aux (xs : List (Fin m)) (i : Fin m) (hi : i ∈ xs) :
      (w i).length + 1 ≤ (xs.map (fun t => (w t).length + 1)).sum := by
    induction xs with
    | nil => simp at hi
    | cons z xs ih =>
      simp only [List.map_cons, List.sum_cons]
      obtain rfl | his := List.mem_cons.mp hi
      · omega
      · have := ih his; omega
  have n := aux _ a.1 (List.mem_finRange _)
  simp [context, rows, List.length_flatMap]
  omega

private theorem need_spec (ns : List Nat) (h : Nat) : need ns ≤ h ↔ ∀ n ∈ ns, n < h := by
  induction ns <;> simp [need, *, Nat.succ_le_iff]

private theorem need_max (ns : List Nat) : need ns = ns.max?.elim 0 (· + 1) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases he : ns.max? <;> simp [need, ih, List.max?_cons, he]

private theorem need_bound (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) :
    need (interiorLCP w) ≤ size (sourceBWTs w g) := by
  rw [size_eq, need_spec]
  have nd := (sort_perm (context w) (rows w)).nodup_iff.mpr (rows_nodup w)
  change (fullRows w).Nodup at nd
  unfold interiorLCP
  generalize fullRows w = rs at *
  induction rs with
  | nil => simp [adjacent]
  | cons a rs ih =>
    cases rs with
    | nil => simp [adjacent]
    | cons b xs =>
      simp only [adjacent, List.forall_mem_cons]
      refine ⟨?_, ih (List.nodup_cons.mp nd).2⟩
      have ne : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (e ▸ List.mem_cons_self)
      apply Nat.lt_of_not_ge
      intro le
      have eq := (short_eq_iff w ne _).2 le
      unfold short at eq
      rw [List.take_of_length_le (context_bound w a),
        List.take_of_length_le (context_bound w b)] at eq
      exact ne (context_inj w eq)

private theorem updated (ns : List Nat) (h : Nat) :
    List.zipWith (fun n b => if b = true then n else n + 1) (ns.map (min h))
      (ns.map (fun n => decide (n < h + 1))) = ns.map (min (h + 1)) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih, List.cons.injEq, and_true,
      decide_eq_true_eq]
    split <;> omega

private theorem run_correct (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) (fuel h : Nat)
    (early : h ≤ need (interiorLCP w)) (enough : need (interiorLCP w) ≤ h + fuel) :
    let q := sourceBWTs w g
    let n := need (interiorLCP w)
    loop q fuel h (levels q h) ((interiorLCP w).map (min h)) =
      ⟨n, levels q n, (fullRows w).map (preceding w), interiorLCP w⟩ := by
  dsimp only
  induction fuel generalizing h with
  | zero =>
    have en : h = need (interiorLCP w) := by omega
    subst h
    have done := (done_iff w g _).2 le_rfl
    have ex : (interiorLCP w).map (min (need (interiorLCP w))) = interiorLCP w := by
      conv_rhs => rw [← List.map_id (interiorLCP w)]
      exact List.map_congr_left fun n hn => min_eq_right ((need_spec _ _).1 le_rfl n hn).le
    simp [loop, done, decode_final w g _ done, ex]
  | succ fuel ih =>
    by_cases dh : need (interiorLCP w) ≤ h
    · have en := le_antisymm early dh
      subst h
      have done := (done_iff w g _).2 le_rfl
      have ex : (interiorLCP w).map (min (need (interiorLCP w))) = interiorLCP w := by
        conv_rhs => rw [← List.map_id (interiorLCP w)]
        exact List.map_congr_left fun n hn => min_eq_right ((need_spec _ _).1 le_rfl n hn).le
      simp [loop, done, decode_final w g _ done, ex]
    · have notDone := mt (done_iff w g h).1 dh
      simp only [loop, notDone]
      rw [← levels, interiorBits_levels, updated]
      exact ih _ (by omega) (by omega)

/-- The dense merge of genuine subcollection BWT streams emits the BWT and adjacent LCPs of
the independently sorted full suffix rows. With interior entries its first completed depth is
one plus their maximum; with zero or one row the merge skips all refinements. -/
theorem merge_correct (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) :
    let q := sourceBWTs w g
    let h := (interiorLCP w).max?.elim 0 (· + 1)
    merge q = ⟨h, levels q h, (fullRows w).map (preceding w), interiorLCP w⟩ := by
  dsimp only
  rw [← need_max, merge]
  have r := run_correct w g (size (sourceBWTs w g)) 0 (Nat.zero_le _)
    (by simpa using need_bound w g)
  change loop _ _ 0 (levels _ 0) ((interiorBits (levels _ 0)).map _) = _
  have zero : min 0 = (fun _ : Nat => 0) := funext Nat.zero_min
  simpa only [interiorBits_levels, List.map_map, Function.comp_def, zero] using r

open BWT

/-- On one text, encode the ordinary BWT alphabet by putting its sentinel first. -/
def singleCode (v : WithBot (Fin σ)) : Fin (1 + σ) :=
  match v with
  | none => marker (0 : Fin 1)
  | some a => letter a

private theorem single_strict : StrictMono (singleCode (σ := σ)) := by
  intro a b lt
  cases a <;> cases b
  · exact (lt_irrefl _ lt).elim
  · change 0 < 1 + _
    omega
  · exact (not_lt_of_ge bot_le lt).elim
  · rename_i x y
    have e : x < y := WithBot.coe_lt_coe.mp lt
    exact Nat.add_lt_add_left (Fin.mk_lt_mk.mp e) 1

private theorem map_lt {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : StrictMono f) {a b : List α} : a.map f < b.map f ↔ a < b := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x xs ih => cases b with
    | nil => simp
    | cons y ys => simp [List.cons_lt_cons_iff, ih, hf.lt_iff_lt, hf.injective.eq_iff]

private def index (t : List (Fin σ)) (r : Row (fun _ : Fin 1 => t)) := r.2.val

private theorem singleton_ctx (t : List (Fin σ)) (a : Row (fun _ : Fin 1 => t)) :
    context (fun _ : Fin 1 => t) a = (suffix (withSentinel t) (index t a)).map singleCode := by
  rcases a with ⟨i, p⟩
  obtain rfl := Fin.eq_zero i
  have hp : p.val ≤ (t.map WithBot.some).length := by simpa using Nat.le_of_lt_succ p.isLt
  simp [context, suffix, index, withSentinel, List.drop_append_of_le_length hp, ← List.map_drop,
    List.map_map, singleCode, Function.comp_def]

private theorem singleton_sa (t : List (Fin σ)) :
    (fullRows (fun _ : Fin 1 => t)).map (index t) = suffixArray (withSentinel t) := by
  apply List.Perm.eq_of_pairwise (le := fun i j => suffix (withSentinel t) i ≤
    suffix (withSentinel t) j)
  · intro i j hi hj hij hji
    have e := congrArg List.length (le_antisymm hij hji)
    have hb := mem_suffixArray_iff.mp hj
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hi
    have hr := r.2.isLt
    simp only [index, suffix_length, withSentinel, List.length_append, List.length_map,
      List.length_singleton] at e hb ⊢
    omega
  · rw [List.pairwise_map]
    apply (sort_pw _ _).imp
    intro a b ht
    exact le_of_not_gt fun gt => (not_lt_of_ge ht) (by
      rw [singleton_ctx, singleton_ctx]
      exact (map_lt single_strict).2 gt)
  · exact List.pairwise_map.mp (pairwise_suffix_suffixArray _)
  · refine ((sort_perm _ _).map _).trans ?_
    have E : (rows (fun _ : Fin 1 => t)).map (index t) = List.range (withSentinel t).length := by
      simp only [rows, show List.finRange 1 = [0] from rfl, List.flatMap_singleton,
        List.map_map, withSentinel, List.length_append, List.length_map, List.length_singleton]
      apply List.ext_getElem <;> simp [index]
    rw [E]
    exact (suffixArray_perm _).symm

private theorem singleton_prev (t : List (Fin σ)) (a : Row (fun _ : Fin 1 => t)) :
    preceding (fun _ : Fin 1 => t) a = singleCode ((withSentinel t).getD
      ((index t a + t.length) % (t.length + 1)) ⊥) := by
  rcases a with ⟨i, p⟩
  obtain rfl := Fin.eq_zero i
  by_cases h : p.val = 0
  · simp [preceding, index, h, withSentinel, List.getD_eq_getElem?_getD, singleCode]
  · have bound : p.val < t.length + 1 := p.isLt
    have hp : p.val - 1 < t.length := by omega
    have rem : (p.val + t.length) % (t.length + 1) = p.val - 1 := by
      rw [show p.val + t.length = p.val - 1 + (t.length + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hl : p.val - 1 < (t.map WithBot.some).length := by simpa using hp
    simp only [preceding, h, dite_false, index, rem, withSentinel, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hl, List.getElem?_map, List.getElem?_eq_getElem hp]
    rfl

/-- A one-text collection produces the existing rotation-matrix BWT, up to sentinel coding. -/
theorem merge_singleton_bwt (t : List (Fin σ)) :
    (merge (sourceBWTs (fun _ : Fin 1 => t) (fun _ => (0 : Fin 1)))).bwt =
      (bwt t).map singleCode := by
  rw [merge_correct, SuffixArrayBWT.bwt_eq_map_suffixArray, ← singleton_sa, List.map_map,
    List.map_map]
  exact List.map_congr_left fun a _ => singleton_prev t a

end Cslib.Bioinformatics.Indexing.GapMerge
