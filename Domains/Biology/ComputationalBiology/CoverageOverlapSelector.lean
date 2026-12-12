/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CoveragePreservingAssemblyGraphs
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.List.MinMax

/-!
# Executable read selections for coverage-preserving overlap walks

Jain's construction for Theorem 2 chooses a matching read onset in each window, resolving
ties first by the least start and then by the least end. Here both the read indices and the
window positions are finite. We preserve the existing cyclic occurrence and coverage predicates.
We use unwrapped natural positions and exclusive ends; the index of a read resolves identical
start and end keys in the supplied indexed multiset. The original source leaves this tie open.

After selecting windows, the largest selected read is moved to the beginning by rotating the
window order. The prefix of windows moved past the origin is shifted forward exactly one lap.
For a long first read the output records the self-overlap length. Otherwise the scan keeps the
first interval advancing both start and end, then repeats, stopping before the shifted first
start. Its closing occurrence is kept separately, not emitted among the selected intervals.
The short branch is a subsequence construction, not here a proof of a complete spelling walk.

Source: C. Jain, *Coverage-preserving sparsification of overlap graphs for long-read assembly*,
Bioinformatics 39(3), 2023, btad124, <https://doi.org/10.1093/bioinformatics/btad124>,
Section 3, Theorem 2 construction and Figure 3. The finite indexed program and its proofs are
introduced here, without a running-time or assembly accuracy claim.
-/

public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.CoveragePreservingAssemblyGraphs.WindowSelection

variable {α : Type*} {n : ℕ}

/-- An unwrapped start position and an index into the read multiset.

Source: Jain (2023), btad124, Section 3, Theorem 2 construction; the indexed record is new. -/
structure Occurrence (n : ℕ) where
  /-- The zero-based unwrapped start. -/
  start : ℕ
  /-- The read index. -/
  read : Fin n
  deriving DecidableEq, Repr

/-- The exclusive end of a read occurrence (`start + length`).

Source: Jain (2023), btad124, Section 3, Theorem 2 construction; exclusive ends are used here. -/
def stop (R : Fin n → List α) (o : Occurrence n) : ℕ := o.start + (R o.read).length

/-- The order for choosing a read: start, then exclusive end, then read index.

Source: Jain (2023), btad124, Section 3, Theorem 2 construction; the final index tie is new. -/
def key (R : Fin n → List α) (o : Occurrence n) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (o.start, toLex (stop R o, o.read.val))

/-- An occurrence qualifies when its start is in the half-open window, its read is long enough,
and that read matches the periodic string at that start.

Source: Jain (2023), btad124, Sections 2.3 and 3, Theorem 2 construction; this predicate is new. -/
def Matches (R : Fin n → List α) (z : List α) (l₁ l₂ i : ℕ) (o : Occurrence n) : Prop :=
  i ≤ o.start ∧ o.start < i + (l₁ - l₂) ∧ l₁ ≤ (R o.read).length ∧
    OccursAt z (R o.read) o.start

private def matchesRead [DecidableEq α] (R : Fin n → List α) (z : List α) (l₁ : ℕ)
    (o : Occurrence n) : Bool := by
  letI : Decidable (OccursAt z (R o.read) o.start) := by unfold OccursAt; infer_instance
  exact decide (l₁ ≤ (R o.read).length ∧ OccursAt z (R o.read) o.start)

private def windowMatches [DecidableEq α] (R : Fin n → List α) (z : List α)
    (l₁ l₂ i : ℕ) : List (Occurrence n) :=
  ((List.range (l₁ - l₂)).flatMap fun j => (List.finRange n).map (Occurrence.mk (i + j))).filter
    (matchesRead R z l₁)

/-- Search the finite start positions and indexed reads of one window, returning a least-key
match if one exists.

Source: Jain (2023), btad124, Section 3, Theorem 2 construction; the finite selector is new. -/
def select [DecidableEq α] (R : Fin n → List α) (z : List α) (l₁ l₂ i : ℕ) :
    Option (Occurrence n) := (windowMatches R z l₁ l₂ i).argmin (key R)

private def collect {β : Type*} (f : ℕ → Option β) : List ℕ → Option (List β)
  | [] => some []
  | i :: is => do
    let x ← f i
    let xs ← collect f is
    return x :: xs

/-- Select one match for every window origin from `0` up to but excluding `z.length`, in order.
Return `none` if any window has no match.

Source: Jain (2023), btad124, Section 3, Theorem 2 construction; the finite collection is new. -/
def selectWindows [DecidableEq α] (R : Fin n → List α) (z : List α) (l₁ l₂ : ℕ) :
    Option (List (Occurrence n)) := collect (select R z l₁ l₂) (List.range z.length)

/-- Compare read lengths at the positions of a list of occurrences, returning the first
position with maximum length when there is one.

Source: Jain (2023), btad124, Section 3, rotation before Lemma 1; the index tie rule is new. -/
def longestIndex (R : Fin n → List α) (xs : List (Occurrence n)) : Option (Fin xs.length) :=
  (List.finRange xs.length).argmax (fun i => (R xs[i].read).length)

private def shift {n : ℕ} (lap : ℕ) (o : Occurrence n) : Occurrence n :=
  { o with start := o.start + lap }

/-- The tail of the rotated window order after index `i`: first the entries after `i`, then the
entries before `i` with their starts shifted by one lap. The entry at `i` is omitted.

Source: Jain (2023), btad124, Section 3, rotation before Lemma 1; the unwrapped list is new. -/
def rotatedTail (xs : List (Occurrence n)) (i : Fin xs.length) (lap : ℕ) : List (Occurrence n) :=
  xs.drop (i.val + 1) ++ (xs.take i.val).map (shift lap)

/-- The second occurrence starts and ends strictly later than the first.

Source: Jain (2023), btad124, Section 3, subsequence before Lemma 2; this predicate is new. -/
def Advances (R : Fin n → List α) (a b : Occurrence n) : Prop :=
  a.start < b.start ∧ stop R a < stop R b

private instance (R : Fin n → List α) (a b : Occurrence n) : Decidable (Advances R a b) := by
  unfold Advances; infer_instance

/-- Scan in order, retaining an occurrence if it strictly advances both endpoints relative to
the most recently retained occurrence (or initially to `last`). Stop before the first entry
whose start reaches or exceeds `terminal`.

Source: Jain (2023), btad124, Section 3, Figure 3 and Lemmas 2–4; the explicit lap cut is new. -/
def greedy (R : Fin n → List α) (terminal : ℕ) (last : Occurrence n) :
    List (Occurrence n) → List (Occurrence n)
  | [] => []
  | o :: os =>
    if o.start < terminal then
      if Advances R last o then o :: greedy R terminal o os else greedy R terminal last os
    else []

/-- The two outputs of the selection stage: a long first occurrence with its proposed
self-overlap length, or the first occurrence, retained subsequent occurrences, and a separate
closing copy in the short branch.

Source: Jain (2023), btad124, Section 3, Theorem 2 construction; this output type is new. -/
inductive Selection (n : ℕ) where
  | long (first : Occurrence n) (overlap : ℕ)
  | short (first : Occurrence n) (tail : List (Occurrence n)) (closing : Occurrence n)
  deriving DecidableEq, Repr

private def finish (R : Fin n → List α) (lap l₂ : ℕ) (xs : List (Occurrence n))
    (i : Fin xs.length) : Selection n :=
  let first := xs[i]
  if lap + l₂ ≤ (R first.read).length then
    .long first ((R first.read).length - lap)
  else
    let closing := shift lap first
    .short first (greedy R closing.start first (rotatedTail xs i lap)) closing

/-- Run the finite selection on a nonempty circular string with `0 < l₂ < l₁`. After choosing a
maximum-length first occurrence, return its length minus `z.length` when its length is at
least `z.length + l₂`; otherwise return the greedy selection with the shifted closing copy.
Returns `none` on an empty string, invalid thresholds or an unsuccessful window search.

Source: Jain (2023), btad124, Section 3, Theorem 2 construction; this finite selection is new. -/
def run [DecidableEq α] (R : Fin n → List α) (z : List α) (l₁ l₂ : ℕ) :
    Option (Selection n) := do
  if 0 < z.length ∧ 0 < l₂ ∧ l₂ < l₁ then
    let xs ← selectWindows R z l₁ l₂
    let i ← longestIndex R xs
    return finish R z.length l₂ xs i
  else none

private theorem mem_windowMatches [DecidableEq α] (R : Fin n → List α) (z : List α)
    (l₁ l₂ i : ℕ) (o : Occurrence n) : o ∈ windowMatches R z l₁ l₂ i ↔ Matches R z l₁ l₂ i o := by
  have hpos : o ∈ (List.range (l₁ - l₂)).flatMap
      (fun j => (List.finRange n).map (Occurrence.mk (i + j))) ↔
      i ≤ o.start ∧ o.start < i + (l₁ - l₂) := by
    obtain ⟨s, r⟩ := o
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_finRange, true_and,
      Occurrence.mk.injEq]
    constructor
    · rintro ⟨j, hj, a, h₁, h₂⟩
      omega
    · rintro ⟨h₁, h₂⟩
      exact ⟨s - i, by omega, r, by omega, rfl⟩
  simp only [windowMatches, List.mem_filter, hpos, matchesRead, decide_eq_true_eq,
    Matches, and_assoc]

/-- A successful selection is a qualifying cyclic read occurrence, whose lexicographic key is at
most that of every qualifying occurrence in its window.

Source: Jain (2023), btad124, Section 3, Theorem 2 construction; the finite proof is new. -/
theorem select_spec [DecidableEq α] (R : Fin n → List α) (z : List α) (l₁ l₂ i : ℕ)
    {o : Occurrence n} (h : select R z l₁ l₂ i = some o) :
    Matches R z l₁ l₂ i o ∧ ∀ q, Matches R z l₁ l₂ i q → key R o ≤ key R q := by
  obtain ⟨hm, hk, -⟩ := List.argmin_eq_some_iff.mp h
  exact ⟨(mem_windowMatches R z l₁ l₂ i o).mp hm,
    fun q hq => hk q ((mem_windowMatches R z l₁ l₂ i q).mpr hq)⟩

/-- The finite selector fails exactly when there is no qualifying read in the window.

Source: Jain (2023), btad124, Section 3, Theorem 2 construction; the exhaustion proof is new. -/
theorem select_eq_none_iff [DecidableEq α] (R : Fin n → List α) (z : List α) (l₁ l₂ i : ℕ) :
    select R z l₁ l₂ i = none ↔ ∀ o, ¬ Matches R z l₁ l₂ i o := by
  rw [select, List.argmin_eq_none]
  constructor
  · intro h o ho
    have hm := (mem_windowMatches _ _ _ _ _ _).mpr ho
    simp [h] at hm
  · intro h
    by_contra hn
    obtain ⟨o, hm⟩ := List.exists_mem_of_ne_nil (windowMatches R z l₁ l₂ i) hn
    exact h o ((mem_windowMatches _ _ _ _ _ _).mp hm)

private theorem cover_has_match (R : Fin n → List α) (z : List α) {l₁ l₂ i : ℕ}
    (h : SufficientlyCovered R l₁ l₂ z) (hi : i < z.length) :
    ∃ o, Matches R z l₁ l₂ i o := by
  obtain ⟨s, hs, j, hj, hm⟩ := h i hi
  exact ⟨⟨s, j⟩, (Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2, hj, hm⟩

/-- In a sufficiently covered string every window in the first lap has an actual selected
occurrence. Completeness uses the finite enumeration and the canonical coverage hypothesis.

Source: Jain (2023), btad124, Sections 2.3 and 3; this finite completeness result is new. -/
theorem select_exists_of_covered [DecidableEq α] (R : Fin n → List α) (z : List α) {l₁ l₂ i : ℕ}
    (h : SufficientlyCovered R l₁ l₂ z) (hi : i < z.length) :
    ∃ o, select R z l₁ l₂ i = some o := by
  obtain ⟨o, ho⟩ := cover_has_match R z h hi
  cases hs : select R z l₁ l₂ i with
  | none => exact (((select_eq_none_iff R z l₁ l₂ i).mp hs) o ho).elim
  | some q => exact ⟨q, rfl⟩

private theorem collect_some {β : Type*} (f : ℕ → Option β) (is : List ℕ) (xs : List β)
    (h : collect f is = some xs) : List.Forall₂ (fun i x => f i = some x) is xs := by
  induction is generalizing xs with
  | nil =>
    have he : [] = xs := Option.some.inj h
    subst xs
    exact .nil
  | cons i is ih =>
    cases hi : f i with
    | none => simp [collect, hi] at h
    | some x =>
      cases ht : collect f is with
      | none => simp [collect, hi, ht] at h
      | some ys =>
        have he : x :: ys = xs := by simpa [collect, hi, ht] using h
        subst xs
        exact .cons hi (ih _ ht)

private theorem collect_exists {β : Type*} (f : ℕ → Option β) (is : List ℕ)
    (h : ∀ i ∈ is, ∃ x, f i = some x) : ∃ xs, collect f is = some xs := by
  induction is with
  | nil => exact ⟨[], rfl⟩
  | cons i is ih =>
    obtain ⟨x, hx⟩ := h i (by simp)
    obtain ⟨ys, hy⟩ := ih (fun j hj => h j (by simp [hj]))
    exact ⟨x :: ys, by simp [collect, hx, hy]⟩

/-- A completed list of window selections pairs, in order, the origins in `[0, z.length)` with
exact outputs of the one-window selector.

Source: Jain (2023), btad124, Section 3, Theorem 2 construction; this list proof is new. -/
theorem selectWindows_spec [DecidableEq α] (R : Fin n → List α) (z : List α) (l₁ l₂ : ℕ)
    {xs : List (Occurrence n)} (h : selectWindows R z l₁ l₂ = some xs) :
    List.Forall₂ (fun i o => select R z l₁ l₂ i = some o) (List.range z.length) xs :=
  collect_some _ _ _ h

/-- If the string is sufficiently covered, finite selection succeeds for all its windows.

Source: Jain (2023), btad124, Sections 2.3 and 3; this finite completeness result is new. -/
theorem selectWindows_exists_of_covered [DecidableEq α] (R : Fin n → List α) (z : List α)
    {l₁ l₂ : ℕ} (h : SufficientlyCovered R l₁ l₂ z) :
    ∃ xs, selectWindows R z l₁ l₂ = some xs :=
  collect_exists _ _ (fun _ hi => select_exists_of_covered R z h (List.mem_range.mp hi))

/-- The returned first position has maximal read length among those selected for the windows.

Source: Jain (2023), btad124, Section 3, rotation before Lemma 1; this finite proof is new. -/
theorem longestIndex_spec (R : Fin n → List α) (xs : List (Occurrence n))
    {i : Fin xs.length} (h : longestIndex R xs = some i) (j : Fin xs.length) :
    (R xs[j].read).length ≤ (R xs[i].read).length :=
  (List.argmax_eq_some_iff.mp h).2.1 j (List.mem_finRange j)

private theorem greedy_spec (R : Fin n → List α) (terminal : ℕ) (last : Occurrence n)
    (xs : List (Occurrence n)) :
    (greedy R terminal last xs).Sublist xs ∧
      (last :: greedy R terminal last xs).IsChain (Advances R) ∧
      ∀ o ∈ greedy R terminal last xs, o.start < terminal := by
  induction xs generalizing last with
  | nil => simp [greedy]
  | cons o os ih =>
    by_cases ht : o.start < terminal
    · by_cases ha : Advances R last o
      · obtain ⟨hsub, hchain, hb⟩ := ih o
        rw [greedy, ite_eq_left ht, ite_eq_left ha]
        exact ⟨hsub.cons_cons o, List.isChain_cons_cons.mpr ⟨ha, hchain⟩,
          fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ht) (hb p)⟩
      · obtain ⟨hsub, hchain, hb⟩ := ih last
        rw [greedy, ite_eq_left ht, ite_eq_right ha]
        exact ⟨hsub.cons o, hchain, hb⟩
    · simp [greedy, ht]

/-- The scan returns a subsequence; prepending its initial occurrence makes a chain of strict
advances. Every emitted occurrence starts before the terminal position.

Source: Jain (2023), btad124, Section 3, subsequence before Lemma 2; this scan proof is new. -/
theorem greedy_ordered (R : Fin n → List α) (terminal : ℕ) (last : Occurrence n)
    (xs : List (Occurrence n)) :
    (greedy R terminal last xs).Sublist xs ∧
      (last :: greedy R terminal last xs).IsChain (Advances R) ∧
      ∀ o ∈ greedy R terminal last xs, o.start < terminal := greedy_spec R terminal last xs

/-- The first emitted entry is the first strict advance in the prefix before the lap cut.

Source: Jain (2023), btad124, Section 3, subsequence before Lemma 2; this firstness proof is new. -/
theorem greedy_head (R : Fin n → List α) (terminal : ℕ) (last : Occurrence n)
    (xs : List (Occurrence n)) :
    (greedy R terminal last xs).head? =
      (xs.takeWhile (fun o => o.start < terminal)).find?
        (fun o => last.start < o.start ∧ stop R last < stop R o) := by
  induction xs with
  | nil => rfl
  | cons o os ih =>
    by_cases ht : o.start < terminal
    · by_cases ha : last.start < o.start ∧ stop R last < stop R o <;>
        simp [greedy, Advances, ht, ha, ih]
    · simp [greedy, ht]

/-- On a nonempty sufficiently covered string with `0 < l₂ < l₁`, the selection stage returns a
result. This concerns selection only, not certification of a closed walk in the short branch.

Source: Jain (2023), btad124, Section 3, Theorem 2 construction; this totality proof is new. -/
theorem run_exists_of_covered [DecidableEq α] (R : Fin n → List α) (z : List α) {l₁ l₂ : ℕ}
    (hz : 0 < z.length) (hl₂ : 0 < l₂) (hl : l₂ < l₁) (hc : SufficientlyCovered R l₁ l₂ z) :
    ∃ s, run R z l₁ l₂ = some s := by
  obtain ⟨xs, hx⟩ := selectWindows_exists_of_covered R z hc
  have hlen : xs.length = z.length := by
    simpa using (selectWindows_spec R z l₁ l₂ hx).length_eq.symm
  have hi : ∃ i, longestIndex R xs = some i := by
    cases he : longestIndex R xs with
    | none =>
      have hh := List.argmax_eq_none.mp he
      have he' := congrArg List.length hh
      simp [hlen, hz.ne'] at he'
    | some i => exact ⟨i, rfl⟩
  obtain ⟨i, hi⟩ := hi
  exact ⟨finish R z.length l₂ xs i, by simp [run, hx, hi, hz, hl₂, hl]⟩

private theorem run_data [DecidableEq α] (R : Fin n → List α) (z : List α) (l₁ l₂ : ℕ)
    {result : Selection n} (h : run R z l₁ l₂ = some result) :
    0 < z.length ∧ 0 < l₂ ∧ l₂ < l₁ ∧
      ∃ (xs : List (Occurrence n)) (i : Fin xs.length),
        selectWindows R z l₁ l₂ = some xs ∧ longestIndex R xs = some i ∧
          result = finish R z.length l₂ xs i := by
  by_cases hv : 0 < z.length ∧ 0 < l₂ ∧ l₂ < l₁
  · cases hx : selectWindows R z l₁ l₂ with
    | none => simp [run, hv.1, hv.2.1, hv.2.2, hx] at h
    | some xs =>
      cases hi : longestIndex R xs with
      | none => simp [run, hv.1, hv.2.1, hv.2.2, hx, hi] at h
      | some i =>
        refine ⟨hv.1, hv.2.1, hv.2.2, xs, i, rfl, hi, ?_⟩
        simpa [run, hv.1, hv.2.1, hv.2.2, hx, hi] using h.symm
  · simp [run, hv] at h

private theorem forall₂_witness {β γ : Type*} {P : β → γ → Prop} {is : List β} {xs : List γ}
    (h : List.Forall₂ P is xs) {o : γ} (hm : o ∈ xs) : ∃ i, P i o := by
  induction h with
  | nil => simp at hm
  | cons h₁ _ ih =>
    rcases List.mem_cons.mp hm with rfl | h₂
    · exact ⟨_, h₁⟩
    · exact ih h₂

private theorem selected_valid [DecidableEq α] (R : Fin n → List α) (z : List α) (l₁ l₂ : ℕ)
    {xs : List (Occurrence n)} (h : selectWindows R z l₁ l₂ = some xs) {o : Occurrence n}
    (hm : o ∈ xs) : l₁ ≤ (R o.read).length ∧ OccursAt z (R o.read) o.start := by
  obtain ⟨i, hi⟩ := forall₂_witness (selectWindows_spec R z l₁ l₂ h) hm
  exact (select_spec R z l₁ l₂ i hi).1.2.2

private theorem occurs_shift (R : Fin n → List α) (z : List α) (o : Occurrence n)
    (h : OccursAt z (R o.read) o.start) :
    OccursAt z (R (shift z.length o).read) (shift z.length o).start := by
  intro i hi
  change z[(o.start + z.length + i) % z.length]? = some (R o.read)[i]
  rw [show o.start + z.length + i = o.start + i + z.length by omega, Nat.add_mod_right]
  exact h i hi

/-- A short result consists of actual sufficiently long cyclic read matches. Before the
closing copy, both endpoints advance strictly, and every emitted tail start precedes the
closing start. The closing copy is the same read one lap after the first.

Source: Jain (2023), btad124, Section 3, Figure 3 and Lemmas 2–4; this selection proof is new. -/
theorem run_short_spec [DecidableEq α] (R : Fin n → List α) (z : List α) (l₁ l₂ : ℕ)
    {first closing : Occurrence n} {tail : List (Occurrence n)}
    (h : run R z l₁ l₂ = some (.short first tail closing)) :
    (first :: tail).IsChain (Advances R) ∧
      (∀ o ∈ tail, o.start < closing.start) ∧
      closing.start = first.start + z.length ∧ closing.read = first.read ∧
      ∀ o ∈ first :: (tail ++ [closing]),
        l₁ ≤ (R o.read).length ∧ OccursAt z (R o.read) o.start := by
  obtain ⟨-, -, -, xs, i, hx, -, he⟩ := run_data R z l₁ l₂ h
  let start := xs[i]
  by_cases hv : z.length + l₂ ≤ (R start.read).length
  · have hn : finish R z.length l₂ xs i = .long start ((R start.read).length - z.length) :=
      ite_eq_left hv
    rw [hn] at he
    contradiction
  · have hs : finish R z.length l₂ xs i = .short start
        (greedy R (shift z.length start).start start (rotatedTail xs i z.length))
        (shift z.length start) := ite_eq_right hv
    rw [hs, Selection.short.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hsub, hchain, hb⟩ := greedy_spec R (shift z.length start).start start
      (rotatedTail xs i z.length)
    have hstart : l₁ ≤ (R start.read).length ∧ OccursAt z (R start.read) start.start :=
      selected_valid R z l₁ l₂ hx (List.getElem_mem (l := xs) i.isLt)
    refine ⟨hchain, hb, rfl, rfl, ?_⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl | hm
    · exact hstart
    · rcases List.mem_append.mp hm with hm | hm
      · have hm' := hsub.subset hm
        rw [rotatedTail, List.mem_append] at hm'
        rcases hm' with hm' | hm'
        · exact selected_valid R z l₁ l₂ hx (List.mem_of_mem_drop hm')
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm'
          have hq' := selected_valid R z l₁ l₂ hx (List.mem_of_mem_take hq)
          exact ⟨hq'.1, occurs_shift R z q hq'.2⟩
      · have hh : o = shift z.length start := List.mem_singleton.mp hm
        subst o
        exact ⟨hstart.1, occurs_shift R z start hstart.2⟩

private theorem periodic_overlap (R : Fin n → List α) (z : List α) (o : Occurrence n)
    (h : OccursAt z (R o.read) o.start) (hl : z.length ≤ (R o.read).length) :
    (R o.read).rtake ((R o.read).length - z.length) =
      (R o.read).take ((R o.read).length - z.length) := by
  let x := R o.read
  change z.length ≤ x.length at hl
  change OccursAt z x o.start at h
  change x.drop (x.length - (x.length - z.length)) = x.take (x.length - z.length)
  rw [show x.length - (x.length - z.length) = z.length by omega]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i + z.length < x.length := by
      simp only [List.length_drop] at hi
      omega
    have hj' : i < x.length := by omega
    have h₁ := h (z.length + i) (by omega)
    have h₂ := h i hj'
    rw [show o.start + (z.length + i) = o.start + i + z.length by omega, Nat.add_mod_right] at h₁
    simpa only [List.getElem_drop, List.getElem_take] using Option.some.inj (h₁.symm.trans h₂)

/-- If the program takes its long branch and the overlap threshold `k` is at most `l₂`, that
branch's returned overlap length defines a proper self-arc of the existing overlap graph,
with edge weight equal to the length of the circular string.

Source: Jain (2023), btad124, Section 3, single-read case before Lemma 1; this arc proof is new. -/
theorem run_long_arc [DecidableEq α] (R : Fin n → List α) (z : List α) {l₁ l₂ k : ℕ}
    (hk : k ≤ l₂) {first : Occurrence n} {overlap : ℕ}
    (h : run R z l₁ l₂ = some (.long first overlap)) :
    k ≤ overlap ∧
      Cslib.Bioinformatics.Assembly.SuffixPrefixMatch.IsSPM (Set.range R)
        (R first.read) (R first.read) overlap ∧ (R first.read).length - overlap = z.length := by
  obtain ⟨hz, hl₂, -, xs, i, hx, -, he⟩ := run_data R z l₁ l₂ h
  let start := xs[i]
  by_cases hv : z.length + l₂ ≤ (R start.read).length
  · have hs : finish R z.length l₂ xs i = .long start ((R start.read).length - z.length) :=
      ite_eq_left hv
    rw [hs, Selection.long.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hread : l₁ ≤ (R start.read).length ∧ OccursAt z (R start.read) start.start :=
      selected_valid R z l₁ l₂ hx (List.getElem_mem (l := xs) i.isLt)
    refine ⟨by omega, ⟨⟨_, rfl⟩, ⟨_, rfl⟩, by omega, lt_min (by omega) (by omega), ?_⟩,
      by omega⟩
    exact periodic_overlap R z start hread.2 (by omega)
  · have hs : finish R z.length l₂ xs i = .short start
        (greedy R (shift z.length start).start start (rotatedTail xs i z.length))
        (shift z.length start) := ite_eq_right hv
    rw [hs] at he
    contradiction

end Domains.Biology.ComputationalBiology.CoveragePreservingAssemblyGraphs.WindowSelection
