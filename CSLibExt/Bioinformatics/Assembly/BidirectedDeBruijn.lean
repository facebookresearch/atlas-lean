/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import CSLibExt.Algorithms.Lean.Sort.Radix
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.List.Destutter
import Mathlib.Data.List.Infix

/-!
# Observed bidirected de Bruijn graphs

Kundeti et al., *Efficient parallel and out of core algorithms for constructing large
bi-directed de Bruijn graphs* (2010), doi:10.1186/1471-2105-11-560, Preliminaries and
BiConstruct, steps 1–3. We construct **support**, not occurrence counts. On an ordered alphabet
with a fixed-point-free complement involution and at positive odd vertex order `k`, a read and its
reverse complement specify the same edge classes. Oddness makes the middle letter of a `k`-mer
differ from its complement, so its sign is unambiguous. At even order this can fail: at `k = 2`,
AAT and its reverse complement ATT yield different signed records because AT is self-complementary
under reversal. The construction still computes at that order.

An edge keeps two signed incidence slots, even on a loop. An unambiguous sign for each `k`-mer
does not give a unique edge between two unsigned vertices: at order one, AA, AT and TA give three
loops on the same molecule.
Vertices are collected independently because a read of exactly the vertex length has no edge.
There is no claim about the cost of materializing windows, parallel or external-memory
construction, or compaction.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.BidirectedDeBruijn

open DeBruijn

variable {α : Type*}

/-- Reverse a word and complement each letter. -/
def rc (c : α → α) (w : List α) : List α := (w.map c).reverse

@[simp] theorem rc_rc {c : α → α} (hc : Function.Involutive c) (w : List α) :
    rc c (rc c w) = w := by
  simp [rc, List.map_reverse, List.map_map, Function.comp_def, hc _]

/-- At odd length a fixed word would have a fixed middle letter. -/
theorem rc_ne_of_odd {c : α → α} (hf : ∀ a, c a ≠ a) {w : List α} {n : ℕ}
    (hw : w.length = 2 * n + 1) : rc c w ≠ w := by
  intro h
  have hi : n < w.length := by omega
  have hr : n < (rc c w).length := by simpa [rc] using hi
  have he := List.getElem_of_eq h hr
  simp only [rc, List.getElem_reverse, List.length_map, List.getElem_map] at he
  have hm : w.length - 1 - n = n := by omega
  exact hf w[n] (by simpa [hm] using he)

/-- A molecule and its strand bit, ordered lexicographically; `false` is canonical. -/
abbrev Endpt (α : Type*) := List α ×ₗ Bool

/-- Two ordered incidence slots, not a set of endpoints. -/
abbrev Dart (α : Type*) := Endpt α ×ₗ Endpt α

/-- Choose the smaller strand, recording whether the input was the other one. -/
def signed [LinearOrder α] (c : α → α) (w : List α) : Endpt α :=
  if w ≤ rc c w then toLex (w, false) else toLex (rc c w, true)

/-- Recover the oriented word carried by a signed incidence. -/
def decode (c : α → α) (p : Endpt α) : List α :=
  if (ofLex p).2 then rc c (ofLex p).1 else (ofLex p).1

/-- On an ordered alphabet with an involutive complement, the signed representative decodes to
its input word. This round trip does not require odd length or unique signs. -/
@[simp] theorem decode_signed [LinearOrder α] {c : α → α} (hc : Function.Involutive c)
    (w : List α) : decode c (signed c w) = w := by
  unfold signed
  split <;> simp [decode, rc_rc hc]

/-- Change strands without changing the molecule. -/
def toggle (p : Endpt α) : Endpt α := toLex ((ofLex p).1, !(ofLex p).2)

/-- Reverse traversal exchanges the slots and changes both signs. -/
def flip (d : Dart α) : Dart α := toLex (toggle (ofLex d).2, toggle (ofLex d).1)

@[simp] theorem flip_flip (d : Dart α) : flip (flip d) = d := by
  simp [flip, toggle]

private theorem signed_rc [LinearOrder α] {c : α → α} (hc : Function.Involutive c)
    {w : List α} (hne : rc c w ≠ w) : signed c (rc c w) = toggle (signed c w) := by
  rcases lt_or_gt_of_ne hne with h | h
  · simp [signed, toggle, rc_rc hc, h.le, not_le.mpr h]
  · simp [signed, toggle, rc_rc hc, h.le, not_le.mpr h]

/-- On an ordered alphabet with a fixed-point-free complement involution, a word of positive
odd length has exactly one strand bit that decodes its canonical representative to that word. -/
theorem decode_eq_iff_sign [LinearOrder α] {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {w : List α} {n : ℕ} (hw : w.length = 2 * n + 1) (b : Bool) :
    decode c (toLex ((ofLex (signed c w)).1, b)) = w ↔ b = (ofLex (signed c w)).2 := by
  have h := rc_ne_of_odd hf hw
  unfold signed
  split <;> cases b <;> simp [decode, h, rc_rc hc]

/-- Encode a single window using the prefix and suffix of the canonical directed graph API. -/
def windowDart [LinearOrder α] (c : α → α) (w : List α) : Dart α :=
  toLex (signed c (kmerEdge w).1, signed c (kmerEdge w).2)

/-- On an ordered alphabet with a fixed-point-free complement involution, reverse-complementing
a window of length `k + 1` flips its dart when the vertex order `k` is positive and odd. -/
theorem windowDart_rc [LinearOrder α] {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {w : List α} {n : ℕ} (hw : w.length = 2 * n + 2) :
    windowDart c (rc c w) = flip (windowDart c w) := by
  have hp : w.dropLast.length = 2 * n + 1 := by simp [hw]
  have hs : w.tail.length = 2 * n + 1 := by simp [hw]
  simp only [windowDart, kmerEdge, flip, ofLex_toLex]
  have hd : (rc c w).dropLast = rc c w.tail := by rw [rc, List.dropLast_reverse, rc, List.map_tail]
  have ht : (rc c w).tail = rc c w.dropLast := by rw [rc, List.tail_reverse, rc, List.map_dropLast]
  rw [hd, ht, signed_rc hc (rc_ne_of_odd hf hs), signed_rc hc (rc_ne_of_odd hf hp)]

/-- Normalize the whole signed pair, so equal-vertex ties retain their strand information. -/
def normal [LinearOrder α] (d : Dart α) : Dart α := min d (flip d)

@[simp] theorem normal_flip [LinearOrder α] (d : Dart α) : normal (flip d) = normal d := by
  simp [normal, min_comm]

private theorem mem_kmers_iff {k : ℕ} {s w : List α} :
    w ∈ kmers k s ↔ w.length = k ∧ w <:+: s := by
  constructor
  · rintro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hb := List.mem_range.mp hi
    refine ⟨?_, ((List.take_prefix k _).isInfix.trans (List.drop_suffix i s).isInfix)⟩
    simp only [List.length_take, List.length_drop]
    omega
  · rintro ⟨rfl, a, b, rfl⟩
    apply List.mem_map.mpr
    refine ⟨a.length, List.mem_range.mpr ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simp [List.append_assoc]

private theorem rc_mem_kmers {c : α → α} (hc : Function.Involutive c) {s w : List α} {k : ℕ} :
    w ∈ kmers k (rc c s) ↔ rc c w ∈ kmers k s := by
  have go {s w : List α} (h : w ∈ kmers k s) : rc c w ∈ kmers k (rc c s) := by
    obtain ⟨hl, hi⟩ := mem_kmers_iff.mp h
    exact mem_kmers_iff.mpr ⟨by simpa [rc] using hl, (hi.map c).reverse⟩
  exact ⟨fun h => by simpa [rc_rc hc] using go h, fun h => by simpa [rc_rc hc] using go h⟩

/-- The sorted support of an ordered list: sort first, then collapse equal runs. -/
def support {β : Type*} [LinearOrder β] (xs : List β) : List β :=
  (xs.mergeSort (fun a b => decide (a ≤ b))).destutter (· ≠ ·)

private theorem support_eq {β : Type*} [LinearOrder β] (xs : List β) :
    support xs = (xs.mergeSort (fun a b => decide (a ≤ b))).dedup := by
  have h : (xs.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
    simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun a b : β => decide (a ≤ b)) (by intro a b c; simpa using @le_trans β _ a b c)
      (by simpa using @le_total β _) xs
  exact h.destutter_eq_dedup

@[simp] theorem mem_support {β : Type*} [LinearOrder β] {xs : List β} {x : β} :
    x ∈ support xs ↔ x ∈ xs := by simp [support_eq, List.mem_mergeSort]

theorem nodup_support {β : Type*} [LinearOrder β] (xs : List β) : (support xs).Nodup := by
  rw [support_eq]
  exact List.nodup_dedup _

/-- Vertex support includes an exact-length read even when that read yields no edge. -/
def vertices [LinearOrder α] (c : α → α) (k : ℕ) (reads : List (List α)) : List (List α) :=
  support ((reads.flatMap (kmers k)).map fun w => (ofLex (signed c w)).1)

/-- All and only the molecules of the observed `k`-mers occur as vertices. -/
theorem mem_vertices [LinearOrder α] {c : α → α} {k : ℕ} {rs : List (List α)} {v : List α} :
    v ∈ vertices c k rs ↔ ∃ r ∈ rs, ∃ w ∈ kmers k r, (ofLex (signed c w)).1 = v := by
  simp only [vertices, mem_support, List.mem_map, List.mem_flatMap]
  grind

/-- One normalized full dart for each window occurrence, separately within each read. -/
def records [LinearOrder α] (c : α → α) (k : ℕ) (rs : List (List α)) : List (Dart α) :=
  (rs.flatMap (kmers (k + 1))).map fun w => normal (windowDart c w)

/-- Edge support: sorted, distinct representatives, with no occurrence multiplicities. -/
def edges [LinearOrder α] (c : α → α) (k : ℕ) (rs : List (List α)) : List (Dart α) :=
  support (records c k rs)

private theorem mem_edges [LinearOrder α] {c : α → α} {k : ℕ} {rs : List (List α)} {d : Dart α} :
    d ∈ edges c k rs ↔ ∃ r ∈ rs, ∃ w ∈ kmers (k + 1) r, normal (windowDart c w) = d := by
  simp only [edges, records, mem_support, List.mem_map, List.mem_flatMap]
  grind

/-- Decode the two slots of an oriented dart as a directed pair. -/
def directed (c : α → α) (d : Dart α) : List α × List α :=
  (decode c (ofLex d).1, decode c (ofLex d).2)

private theorem directed_window [LinearOrder α] {c : α → α} (hc : Function.Involutive c)
    (w : List α) : directed c (windowDart c w) = kmerEdge w := by
  simp [directed, windowDart, decode_signed hc]

/-- A directed pair is in the expansion if it decodes from a stored dart or its flip.
This is set membership, so a fixed dart is not counted twice. -/
def Expands (c : α → α) (table : List (Dart α)) (p : List α × List α) : Prop :=
  ∃ d ∈ table, directed c d = p ∨ directed c (flip d) = p

private theorem expand_normal [LinearOrder α] (c : α → α) (d : Dart α) (p : List α × List α) :
    (directed c (normal d) = p ∨ directed c (flip (normal d)) = p) ↔
      directed c d = p ∨ directed c (flip d) = p := by
  rcases le_total d (flip d) with h | h
  · simp [normal, min_eq_left h]
  · simp [normal, min_eq_right h, or_comm]

/-- **Exact directed expansion.** For positive odd vertex order on an ordered alphabet with a
fixed-point-free complement involution, expanding the stored darts gives precisely the directed
adjacencies on individual reads or their reverse complements. -/
theorem expands_edges_iff [LinearOrder α] {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) (n : ℕ) (rs : List (List α)) (p : List α × List α) :
    Expands c (edges c (2 * n + 1) rs) p ↔ ∃ r ∈ rs,
      p ∈ deBruijnEdges (2 * n + 2) r ∨ p ∈ deBruijnEdges (2 * n + 2) (rc c r) := by
  constructor
  · rintro ⟨d, hd, hp⟩
    obtain ⟨r, hr, w, hw, rfl⟩ := mem_edges.mp hd
    have hl := (mem_kmers_iff.mp hw).1
    rw [expand_normal, ← windowDart_rc hc hf hl, directed_window hc, directed_window hc] at hp
    refine ⟨r, hr, hp.imp (fun h => List.mem_map.mpr ⟨w, hw, h⟩) (fun h => ?_)⟩
    exact List.mem_map.mpr ⟨rc c w, (rc_mem_kmers hc).mpr (by simpa [rc_rc hc] using hw), h⟩
  · rintro ⟨r, hr, hp⟩
    have make {w : List α} (hw : w ∈ kmers (2 * n + 2) r)
        (h : kmerEdge w = p ∨ kmerEdge (rc c w) = p) :
        Expands c (edges c (2 * n + 1) rs) p := by
      refine ⟨_, mem_edges.mpr ⟨r, hr, w, hw, rfl⟩, ?_⟩
      rwa [expand_normal, ← windowDart_rc hc hf (mem_kmers_iff.mp hw).1,
        directed_window hc, directed_window hc]
    rcases hp with h | h <;> obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    · exact make hw (Or.inl he)
    · exact make ((rc_mem_kmers hc).mp hw) (Or.inr (by simpa [rc_rc hc] using he))

/-- Spell a window from the oriented slots, adding just the last letter of the suffix. -/
def reconstruct (c : α → α) (d : Dart α) : List α :=
  let p := directed c d
  p.1 ++ p.2.getLast?.toList

private theorem reconstruct_window [LinearOrder α] {c : α → α} (hc : Function.Involutive c)
    {w : List α} (hw : 2 ≤ w.length) : reconstruct c (windowDart c w) = w := by
  simp only [reconstruct, directed_window hc, kmerEdge, List.getLast?_tail,
    ite_eq_right (by omega : w.length ≠ 1), List.dropLast_eq_take, List.take_append_getLast?]

/-- For a window of length `k + 1` with positive odd `k`, the normalized dart spells the window
or its reverse complement, on an ordered alphabet with a fixed-point-free complement involution. -/
theorem reconstruct_normal [LinearOrder α] {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {w : List α} {n : ℕ} (hw : w.length = 2 * n + 2) :
    let z := reconstruct c (normal (windowDart c w))
    z = w ∨ z = rc c w := by
  dsimp only
  rcases le_total (windowDart c w) (flip (windowDart c w)) with h | h
  · exact Or.inl (by rw [normal, min_eq_left h, reconstruct_window hc (by omega)])
  · right
    rw [normal, min_eq_right h, ← windowDart_rc hc hf hw, reconstruct_window hc]
    simpa [rc] using (show 2 ≤ w.length by omega)

/-- Watson–Crick complementation under the encoding A=0, C=1, G=2, T=3. -/
def dnaComplement (a : Fin 4) : Fin 4 := a.rev

theorem dnaComplement_involutive : Function.Involutive dnaComplement := fun a => Fin.rev_rev a

theorem dnaComplement_ne (a : Fin 4) : dnaComplement a ≠ a := by
  intro h
  have he := congrArg Fin.val h
  simp only [dnaComplement, Fin.val_rev] at he
  omega

/-- Both endpoint words of a fixed-width dart have the specified length. -/
def HasWidth (k : ℕ) (d : Dart α) : Prop :=
  (ofLex (ofLex d).1).1.length = k ∧ (ofLex (ofLex d).2).1.length = k

/-- Every recorded edge has two width-`k` endpoints, also after strand normalization. -/
theorem records_width [LinearOrder α] (c : α → α) (k : ℕ) (rs : List (List α))
    (d : Dart α) (h : d ∈ records c k rs) : HasWidth k d := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hw
  have hl := (mem_kmers_iff.mp hr).1
  have hs (s : List α) : (ofLex (signed c s)).1.length = s.length := by
    unfold signed
    split <;> simp [rc]
  rcases le_total (windowDart c w) (flip (windowDart c w)) with he | he
  · rw [normal, min_eq_left he]
    simp [HasWidth, windowDart, kmerEdge, hs, hl]
  · rw [normal, min_eq_right he]
    simp [HasWidth, flip, toggle, windowDart, kmerEdge, hs, hl]

/-- Fixed alphabet digits for a single endpoint, including its trailing strand digit. -/
def endDigits (p : Endpt (Fin 4)) : List (Fin 4) :=
  (ofLex p).1 ++ [if (ofLex p).2 then 1 else 0]

/-- Fixed-width radix key: left word and strand digit, then right word and strand digit.
Each letter occupies one base-four digit, including leading A's. -/
def dnaKey {k : ℕ} (d : {d : Dart (Fin 4) // HasWidth k d}) : Vector (Fin 4) (k + 1 + (k + 1)) :=
  ⟨(endDigits (ofLex d.val).1 ++ endDigits (ofLex d.val).2).toArray, by
    simp only [List.size_toArray, List.length_append, endDigits, List.length_singleton,
      d.property.1, d.property.2]⟩

private theorem endDigits_injective : Function.Injective endDigits := by
  rintro ⟨w, b⟩ ⟨v, a⟩ h
  change w ++ [if b then (1 : Fin 4) else 0] = v ++ [if a then 1 else 0] at h
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_singleton, Nat.add_left_inj] at hl
  obtain ⟨rfl, ht⟩ := List.append_inj h hl
  cases a <;> cases b <;> first | rfl | exfalso; revert ht; decide

/-- No two distinct full darts of width `k` share a radix key. -/
theorem dnaKey_injective (k : ℕ) : Function.Injective (@dnaKey k) := by
  intro d e h
  have he := congrArg Vector.toList h
  simp only [dnaKey, Vector.toList_mk] at he
  have lens : (endDigits (ofLex d.val).1).length = (endDigits (ofLex e.val).1).length := by
    simp [endDigits, d.property.1, e.property.1]
  obtain ⟨hl, hr⟩ := List.append_inj he lens
  exact Subtype.ext (Prod.ext (endDigits_injective hl) (endDigits_injective hr))

open Cslib.Algorithms.Lean.TimeM in
/-- Sort normalized DNA records by their entire fixed-width key using stable counting-sort
passes, then keep one record from each adjacent equal run. -/
def radixTable {k : ℕ} (xs : List {d : Dart (Fin 4) // HasWidth k d}) :=
  ((radixSort dnaKey xs.toArray (by decide)).ret.toList).destutter (· ≠ ·)

open Cslib.Algorithms.Lean.TimeM in
/-- The actual radix-and-reduce output has no repeats, retains exactly the input support, and
is ordered by the fixed-width digit vectors. Key formation and reduction are not part of the
radix cost. -/
theorem radixTable_spec {k : ℕ} (xs : List {d : Dart (Fin 4) // HasWidth k d}) :
    (radixTable xs).Nodup ∧ (∀ x, x ∈ radixTable xs ↔ x ∈ xs) ∧
      (radixTable xs).Pairwise (fun a b => dnaKey a ≤ dnaKey b) := by
  have h := radixSort_correct dnaKey xs.toArray (by decide)
  let : Std.Antisymm (fun a b : {d : Dart (Fin 4) // HasWidth k d} => dnaKey a ≤ dnaKey b) :=
    ⟨fun _ _ h₁ h₂ => dnaKey_injective k (Vector.le_antisymm h₁ h₂)⟩
  rw [radixTable, h.1.destutter_eq_dedup]
  exact ⟨List.nodup_dedup _, fun x => by simpa only [List.mem_dedup, List.toList_toArray]
    using (h.2.1.mem_iff (a := x)), h.1.sublist (List.dedup_sublist _)⟩

/-- The radix implementation on reads, not just on an externally supplied array of keys. -/
def dnaEdges (k : ℕ) (rs : List (List (Fin 4))) : List (Dart (Fin 4)) :=
  (radixTable ((records dnaComplement k rs).attachWith _ (records_width _ _ _))).map Subtype.val

/-- Radix-reduced edges agree in support with the generic construction on every input. -/
theorem mem_dnaEdges {k : ℕ} {rs : List (List (Fin 4))} {d : Dart (Fin 4)} :
    d ∈ dnaEdges k rs ↔ d ∈ edges dnaComplement k rs := by
  simp only [dnaEdges, List.mem_map, edges, mem_support]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (List.mem_attachWith _ _).mp ((radixTable_spec _).2.1 x |>.mp hx)
  · intro h
    let x := (⟨d, records_width _ _ _ _ h⟩ : {d : Dart (Fin 4) // HasWidth k d})
    exact ⟨x, ((radixTable_spec _).2.1 x).mpr ((List.mem_attachWith _ x).mpr h), rfl⟩

/-- At positive odd vertex order, the DNA radix table with Watson–Crick complementation expands
to precisely the directed adjacencies on individual reads or their reverse complements. -/
theorem expands_dnaEdges_iff (n : ℕ) (rs : List (List (Fin 4))) (p : List (Fin 4) × List (Fin 4)) :
    Expands dnaComplement (dnaEdges (2 * n + 1) rs) p ↔ ∃ r ∈ rs,
      p ∈ deBruijnEdges (2 * n + 2) r ∨ p ∈ deBruijnEdges (2 * n + 2) (rc dnaComplement r) := by
  rw [← expands_edges_iff dnaComplement_involutive dnaComplement_ne]
  simp only [Expands, mem_dnaEdges]

/-- The DNA table has no duplicate full darts, even when reads or strands are repeated. -/
theorem nodup_dnaEdges (k : ℕ) (rs : List (List (Fin 4))) : (dnaEdges k rs).Nodup :=
  (radixTable_spec _).1.map Subtype.val_injective

/-- Fix a positive odd vertex order `k` and an ordered alphabet with a fixed-point-free
complement involution. Two windows of length `k + 1` give the same normalized dart exactly
when they are equal or one is the reverse complement of the other. -/
theorem normal_window_eq_iff [LinearOrder α] {c : α → α} (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {n : ℕ} {w v : List α}
    (hw : w.length = 2 * n + 2) (hv : v.length = 2 * n + 2) :
    normal (windowDart c w) = normal (windowDart c v) ↔ w = v ∨ w = rc c v := by
  constructor
  · intro h
    have hw' := reconstruct_normal hc hf hw
    have hv' := reconstruct_normal hc hf hv
    dsimp only at hw' hv'
    rw [h] at hw'
    rcases hw' with h₁ | h₁ <;> rcases hv' with h₂ | h₂
    · exact Or.inl (h₁.symm.trans h₂)
    · exact Or.inr (h₁.symm.trans h₂)
    · exact Or.inr (by simpa [rc_rc hc] using congrArg (rc c) (h₁.symm.trans h₂))
    · exact Or.inl (by simpa [rc_rc hc] using congrArg (rc c) (h₁.symm.trans h₂))
  · rintro (rfl | rfl)
    · rfl
    · rw [windowDart_rc hc hf hv, normal_flip]

/-- Both incidence slots of every stored edge name vertices of the same read graph. -/
theorem endpoints_mem_vertices [LinearOrder α] {c : α → α} {k : ℕ} {rs : List (List α)}
    {d : Dart α} (hd : d ∈ edges c k rs) :
    (ofLex (ofLex d).1).1 ∈ vertices c k rs ∧ (ofLex (ofLex d).2).1 ∈ vertices c k rs := by
  obtain ⟨r, hr, w, hw, rfl⟩ := mem_edges.mp hd
  obtain ⟨hl, hi⟩ := mem_kmers_iff.mp hw
  have hp : w.dropLast ∈ kmers k r := mem_kmers_iff.mpr
    ⟨by simp [hl], (List.dropLast_prefix w).isInfix.trans hi⟩
  have hs : w.tail ∈ kmers k r := mem_kmers_iff.mpr
    ⟨by simp [hl], (List.tail_suffix w).isInfix.trans hi⟩
  have vp := mem_vertices.mpr ⟨r, hr, _, hp, rfl (a := (ofLex (signed c w.dropLast)).1)⟩
  have vs := mem_vertices.mpr ⟨r, hr, _, hs, rfl (a := (ofLex (signed c w.tail)).1)⟩
  rcases le_total (windowDart c w) (flip (windowDart c w)) with h | h
  · rw [normal, min_eq_left h]
    exact ⟨vp, vs⟩
  · rw [normal, min_eq_right h]
    exact ⟨vs, vp⟩

end Cslib.Bioinformatics.Assembly.BidirectedDeBruijn
