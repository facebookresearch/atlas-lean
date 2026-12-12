/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fringe patterns in the forward construction of ranked tree-child networks

With `n` external lineages, choose an ordered pair of slots independently and uniformly.
On the diagonal, split the lineage, retaining its slot and opening a fresh one. Off the
diagonal, the two parental lineages continue in their slots and the hybrid child gets the
fresh slot. The first event is necessarily a split. The resulting histories are ordered and
unlabelled; their *pattern counts*, not the histories themselves, have the law for uniform
leaf-labelled ranked tree-child networks (Fuchs, Liu and Yu, §2).
-/

@[expose] public section

namespace RankedTreeChild

open Finset
open scoped BigOperators

/-- A forward history with `k + 1` leaves chooses an ordered pair of the `i + 1` current
slots at each rank `i < k`. Equal slots branch; distinct slots reticulate. Slot `i + 1` is new.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, Definition 2 and §2, forward construction. -/
abbrev History (k : ℕ) := (i : Fin k) → Fin (i.val + 1) × Fin (i.val + 1)

/-- For a choice from `n` slots, the new event outputs both selected slots and the fresh slot
`n`; a repeated input contributes just once, so a split has two outputs, a reticulation three.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, Figure 2 and §2. -/
def nextTips {n : ℕ} (p : Fin n × Fin n) : Finset (Fin (n + 1)) :=
  {p.1.castSucc, p.2.castSucc, Fin.last n}

/-- Given a choice `p` among `n` slots and a list of tip sets, retain exactly the sets avoiding
both inputs of `p` and embed their slots in the enlarged set of `n + 1` slots.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, §2, forward construction. -/
def survivors {n : ℕ} (p : Fin n × Fin n) (xs : List (Finset (Fin n))) :=
  (xs.filter fun s => decide (p.1 ∉ s ∧ p.2 ∉ s)).map (fun s => s.map Fin.castSuccEmb)

/-- The live output sets of the reticulations (`true`) or splits (`false`) after `k` events.
Begin with no events; retain untouched sets and prepend the outputs when the new event is of
the selected kind. Thus a later event never revives an occurrence it has destroyed.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, §1, Figure 2 and §2. -/
def active (retic : Bool) : (k : ℕ) → History k → List (Finset (Fin (k + 1)))
  | 0, _ => []
  | k + 1, h =>
    let p := h (Fin.last k)
    let old := survivors p (active retic k (fun i => h i.castSucc))
    if decide (p.1 ≠ p.2) = retic then nextTips p :: old else old

/-- The number of height-one fringe events after the `k` ranks of `h` (`k + 1` leaves).
For `retic = false` these are splits whose two outputs remain external (cherries); for
`retic = true` they are reticulations whose three outputs remain external (tridents).
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, §1, Figure 2 and §2. -/
def fringeCount {k : ℕ} (retic : Bool) (h : History k) : ℕ := (active retic k h).length

/-- The nine connected two-event fringe shapes, named for the panels and columns of Figure 3.
In panel order: a split followed by a split or by rejoining both outputs; a split joined to an
outside lineage; a trident split at a side or middle output; a trident rejoined along a side
and middle or along both sides; a side or middle output of a trident joined to an outside lineage.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, Theorem 2 and Figure 3. -/
inductive TwoEventShape where
  | aI | aII | bI | bII | bIII | bIV | bV | cI | cII
  deriving DecidableEq, Repr

/-- At rank `i < k` of `h`, the input slots are the set of the two chosen indices;
it is a singleton for a split. Slot numbers are retained across later ranks.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, §2, forward construction. -/
def inputs {k : ℕ} (h : History k) (i : Fin k) : Finset ℕ :=
  {((h i).1 : ℕ), ((h i).2 : ℕ)}

/-- At rank `i < k` of `h`, the output slots are its inputs together with the fresh slot `i+1`.
For a reticulation the fresh slot denotes its hybrid child, not a parental continuation.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, Figure 2 and §2. -/
def outputs {k : ℕ} (h : History k) (i : Fin k) : Finset ℕ :=
  insert (i.val + 1) (inputs h i)

/-- Classify the attachment at slots of ranks `i,j < k` by event kinds, number of shared slots,
and use of the first event's hybrid output. No common slot gives `none`. This local test does
not require `i < j` or check survival; `twoEventCount` separately imposes those conditions.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, Figure 3. -/
def classify {k : ℕ} (h : History k) (i j : Fin k) : Option TwoEventShape :=
  let used := outputs h i ∩ inputs h j
  if used = ∅ then none
  else if (h i).1 = (h i).2 then
    if (h j).1 = (h j).2 then some .aI else if used.card = 2 then some .aII else some .bI
  else if (h j).1 = (h j).2 then
    if i.val + 1 ∈ used then some .bIII else some .bII
  else if used.card = 2 then
    if i.val + 1 ∈ used then some .bIV else some .bV
  else if i.val + 1 ∈ used then some .cII else some .cI

/-- For a `k`-event history, count each ordered pair of ranks `i < j` with the specified shape
once. No intervening event may touch an output of `i`; after `j` neither an unused output of
`i` nor an output of `j` may be touched. Unrelated events may intervene, and occurrences with
different first ranks may share their last event. The fresh output of a reticulation is its middle.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, Figure 3 and §3, especially Figures 5–6. -/
def twoEventCount {k : ℕ} (shape : TwoEventShape) (h : History k) : ℕ :=
  (univ.filter fun r : Fin k × Fin k => r.1 < r.2 ∧ classify h r.1 r.2 = some shape ∧
    (∀ t, r.1 < t → t < r.2 → Disjoint (outputs h r.1) (inputs h t)) ∧
    ∀ t, r.2 < t → Disjoint ((outputs h r.1 \ inputs h r.2) ∪ outputs h r.2) (inputs h t)).card

private theorem active_card {k : ℕ} (h : History k) {s : Finset (Fin (k + 1))}
    (hs : s ∈ active true k h) : s.card = 3 := by
  induction k with
  | zero => simp [active] at hs
  | succ k ih =>
    let p := h (Fin.last k)
    have hold : ∀ t ∈ survivors p (active true k (fun i => h i.castSucc)), t.card = 3 := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact (card_map _).trans (ih _ (List.mem_filter.mp hu).1)
    change s ∈ (if decide (p.1 ≠ p.2) = true then _ else _) at hs
    split at hs
    · rename_i hp
      rcases List.mem_cons.mp hs with rfl | hs
      · change (nextTips p).card = 3
        have hab : p.1 ≠ p.2 := of_decide_eq_true hp
        simp [nextTips, hab, Fin.castSucc_ne_last]
      · exact hold _ hs
    · exact hold _ hs

private theorem avoid_average {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3) :
    (𝔼 p : Fin n × Fin n, if p.1 ∉ s ∧ p.2 ∉ s then (1 : ℝ) else 0) =
      (1 - 3 / (n : ℝ)) ^ 2 := by
  classical
  have hn : 3 ≤ n := by simpa [hs] using s.card_le_univ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hset : (univ.filter fun p : Fin n × Fin n => p.1 ∉ s ∧ p.2 ∉ s) = sᶜ ×ˢ sᶜ := by
    ext p
    simp
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter]
  simp [hset, Finset.card_compl, hs, Nat.cast_sub hn, Fintype.card_prod]
  field_simp

private theorem survivors_average {n : ℕ} (xs : List (Finset (Fin n)))
    (hc : ∀ s ∈ xs, s.card = 3) :
    (𝔼 p : Fin n × Fin n, ((survivors p xs).length : ℝ)) =
      (1 - 3 / (n : ℝ)) ^ 2 * xs.length := by
  induction xs with
  | nil => simp [survivors]
  | cons s xs ih =>
    have step (p : Fin n × Fin n) : ((survivors p (s :: xs)).length : ℝ) =
        (if p.1 ∉ s ∧ p.2 ∉ s then 1 else 0) + (survivors p xs).length := by
      by_cases h : p.1 ∉ s ∧ p.2 ∉ s <;> simp [survivors, h, add_comm]
    simp_rw [step]
    rw [expect_add_distrib, avoid_average s (hc s (by simp)), ih (fun t ht => hc t (by simp [ht]))]
    simp [mul_add, add_comm]

private theorem birth_average (k : ℕ) :
    (𝔼 p : Fin (k + 1) × Fin (k + 1), if p.1 ≠ p.2 then (1 : ℝ) else 0) =
      1 - 1 / (k + 1 : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter]
  have he : (univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1 ≠ p.2) =
      (univ : Finset (Fin (k + 1))).offDiag := by ext p; simp
  simp [he, offDiag_card, Fintype.card_prod]
  field_simp

/-- For `k + 1` leaves the mean number of tridents is the arithmetic average of the live
reticulation count over all ordered forward histories of length `k`.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, §2, forward construction and Lemma 2. -/
noncomputable def tridentMean (k : ℕ) : ℝ := 𝔼 h : History k, (fringeCount true h : ℝ)

/-- Append one event to `h` with `k + 1` leaves by choosing two of its slots, with
replacement. Equality gives a split and inequality a reticulation, producing `k + 2` leaves.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, §2, forward construction. -/
def advance {k : ℕ} (h : History k) (p : Fin (k + 1) × Fin (k + 1)) : History (k + 1) :=
  Fin.snoc (α := fun i : Fin (k + 1) => Fin (i.val + 1) × Fin (i.val + 1)) h p

private theorem live_advance {k : ℕ} (h : History k) (p : Fin (k + 1) × Fin (k + 1)) :
    fringeCount true (advance h p) = (survivors p (active true k h)).length +
      (if p.1 ≠ p.2 then 1 else 0) := by
  by_cases hp : p.1 = p.2 <;> simp [fringeCount, advance, active, hp]

private theorem step_average {k : ℕ} (h : History k) :
    (𝔼 p, (fringeCount true (advance h p) : ℝ)) =
      (1 - 3 / (k + 1 : ℝ)) ^ 2 * fringeCount true h + (1 - 1 / (k + 1 : ℝ)) := by
  simp only [live_advance, Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  rw [expect_add_distrib, survivors_average _ (fun _ ht => active_card _ ht), birth_average]
  simp [fringeCount]

/-- With `n = k + 1` leaves, the uniform mean after one more event is
`(1 - 3/n)²` times the previous mean plus `1 - 1/n`. The cited recurrence starts at `n = 2`;
the `n = 1` case follows here from the initial forced split.
Sources: Bienvenu, Lambert and Steel, arXiv:2007.09701, Proposition 4.7; also Fuchs, Liu and Yu,
arXiv:2204.07676, Lemma 2. -/
theorem tridentMean_succ (k : ℕ) : tridentMean (k + 1) =
    (1 - 3 / (k + 1 : ℝ)) ^ 2 * tridentMean k + 1 - 1 / (k + 1 : ℝ) := by
  classical
  let e := Fin.snocEquiv (fun i : Fin (k + 1) => Fin (i.val + 1) × Fin (i.val + 1))
  unfold tridentMean
  rw [← Fintype.expect_equiv e (fun x => (fringeCount true (advance x.2 x.1) : ℝ))
    (fun h => (fringeCount true h : ℝ)) (fun _ => rfl), ← univ_product_univ, expect_product,
    expect_comm]
  simp_rw [step_average]
  rw [expect_add_distrib, ← mul_expect, Fintype.expect_const]
  exact (add_sub_assoc _ _ _).symm

/-- For every `n ≥ 4`, the uniform trident mean with `n` leaves is
`(15n³ - 85n² + 144n - 71)n / (105(n-1)(n-2)(n-3))`.
Sources: Bienvenu, Lambert and Steel, arXiv:2007.09701, Proposition 4.7; also Fuchs, Liu and Yu,
arXiv:2204.07676, Lemma 2, equation (5). -/
theorem tridentMean_closed (n : ℕ) (hn : 4 ≤ n) : tridentMean (n - 1) =
    (15 * (n : ℝ) ^ 3 - 85 * (n : ℝ) ^ 2 + 144 * n - 71) * n /
      (105 * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [tridentMean_succ, show (4 - 1 : ℕ) = 2 + 1 by decide]
  | succ n hn ih =>
    have hs : n = (n - 1) + 1 := by omega
    have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hs.symm
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
    conv_lhs => rw [hs, tridentMean_succ, hc, ih]
    rw [show (n : ℝ) + 1 - 1 = n by ring,
      show (n : ℝ) + 1 - 2 = n - 1 by ring, show (n : ℝ) + 1 - 3 = n - 2 by ring]
    have h0 : (n : ℝ) ≠ 0 := by linarith
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have h3 : (n : ℝ) - 3 ≠ 0 := by linarith
    field_simp [h0, h1, h2, h3]
    ring

private def covered {n : ℕ} (xs : List (Finset (Fin n))) : Finset (Fin n) :=
  xs.foldr (· ∪ ·) ∅

private theorem mem_covered {n : ℕ} (xs : List (Finset (Fin n))) (a : Fin n) :
    a ∈ covered xs ↔ ∃ s ∈ xs, a ∈ s := by
  induction xs with
  | nil => simp [covered]
  | cons s xs ih =>
    change a ∈ s ∪ covered xs ↔ _
    simp [ih]

private theorem active_disjoint {k : ℕ} (h : History k) : (active true k h).Pairwise Disjoint := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    let p := h (Fin.last k)
    let xs := active true k (fun i => h i.castSucc)
    have hd : xs.Pairwise Disjoint := ih _
    have hs : (survivors p xs).Pairwise Disjoint := by
      apply List.Pairwise.map _ (fun _ _ hab => (Finset.disjoint_map _).2 hab)
      exact hd.filter _
    change (if decide (p.1 ≠ p.2) = true then nextTips p :: survivors p xs else _).Pairwise _
    split
    · refine List.pairwise_cons.mpr ⟨?_, hs⟩
      intro t ht
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp ht
      have hh : p.1 ∉ s ∧ p.2 ∉ s := of_decide_eq_true (List.mem_filter.mp hs').2
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx'
      have hy' : y = p.1 ∨ y = p.2 := by simpa [nextTips] using hx
      rcases hy' with rfl | rfl
      · exact hh.1 hy
      · exact hh.2 hy
    · exact hs

private theorem covered_card {n : ℕ} (xs : List (Finset (Fin n))) (hd : xs.Pairwise Disjoint)
    (hc : ∀ s ∈ xs, s.card = 3) : (covered xs).card = 3 * xs.length := by
  induction xs with
  | nil => simp [covered]
  | cons s xs ih =>
    have hdis : Disjoint s (covered xs) := by
      refine Finset.disjoint_left.mpr fun a ha hax => ?_
      obtain ⟨t, ht, hat⟩ := (mem_covered xs a).mp hax
      exact Finset.disjoint_left.mp (List.pairwise_cons.mp hd |>.1 t ht) ha hat
    change (s ∪ covered xs).card = _
    rw [Finset.card_union_of_disjoint hdis, hc s (by simp),
      ih (List.pairwise_cons.mp hd).2 (fun t ht => hc t (by simp [ht]))]
    simp [Nat.mul_add, Nat.add_comm]

private def miss {n : ℕ} (a : Fin n) (xs : List (Finset (Fin n))) :=
  xs.filter fun s => decide (a ∉ s)

private theorem miss_bound {n : ℕ} (a : Fin n) (xs : List (Finset (Fin n)))
    (hd : xs.Pairwise Disjoint) : xs.length ≤ (miss a xs).length + 1 := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    rcases List.pairwise_cons.mp hd with ⟨h, hxs⟩
    by_cases ha : a ∈ s
    · have he : miss a xs = xs := List.filter_eq_self.mpr fun t ht =>
        decide_eq_true (fun hat => Finset.disjoint_left.mp (h t ht) ha hat)
      simpa [miss, ha] using (show xs.length + 1 ≤ (miss a xs).length + 1 by rw [he])
    · simpa [miss, ha, Nat.add_assoc] using Nat.succ_le_succ (ih hxs)

private theorem live_bounds {k : ℕ} (h : History k) (p : Fin (k + 1) × Fin (k + 1)) :
    let j := fringeCount true h
    let v := fringeCount true (advance h p)
    v ≤ j + 1 ∧ j ≤ v + 1 := by
  let xs := active true k h
  have hd := active_disjoint h
  have hu : (survivors p xs).length ≤ xs.length := by
    simpa [survivors] using List.length_filter_le (fun s => decide (p.1 ∉ s ∧ p.2 ∉ s)) xs
  have ha := miss_bound p.1 xs hd
  have hb := miss_bound p.2 (miss p.1 xs) (hd.filter _)
  have he : (survivors p xs).length = (miss p.2 (miss p.1 xs)).length := by
    simp [survivors, miss, List.filter_filter, Bool.and_comm]
  rw [live_advance]
  let b := if p.1 ≠ p.2 then 1 else 0
  change (survivors p xs).length + b ≤ xs.length + 1 ∧
    xs.length ≤ (survivors p xs).length + b + 1
  by_cases hp : p.1 = p.2
  · have hsame : (survivors p xs).length = (miss p.1 xs).length := by simp [survivors, miss, hp]
    have hb0 : b = 0 := by simp [b, hp]
    omega
  · have hb1 : b = 1 := ite_eq_left hp
    omega

private theorem up_iff {k : ℕ} (h : History k) (p : Fin (k + 1) × Fin (k + 1)) :
    fringeCount true (advance h p) = fringeCount true h + 1 ↔
      p ∈ (covered (active true k h))ᶜ.offDiag := by
  let xs := active true k h
  have hu := List.length_filter_le (fun s => decide (p.1 ∉ s ∧ p.2 ∉ s)) xs
  rw [live_advance, Finset.mem_offDiag]
  change (survivors p xs).length + (if p.1 ≠ p.2 then 1 else 0) = xs.length + 1 ↔
    p.1 ∈ (covered xs)ᶜ ∧ p.2 ∈ (covered xs)ᶜ ∧ p.1 ≠ p.2
  by_cases hp : p.1 ≠ p.2
  · rw [ite_eq_left hp, Nat.add_right_cancel_iff]
    simp only [survivors, List.length_map, List.length_filter_eq_length_iff,
      decide_eq_true_eq, Finset.mem_compl, mem_covered]
    grind
  · rw [ite_eq_right hp, Nat.add_zero]
    have hlt : (survivors p xs).length < xs.length + 1 := by
      simpa [survivors] using Nat.lt_succ_of_le hu
    exact iff_of_false hlt.ne (fun q => hp q.2.2)

private theorem up_average {k : ℕ} (h : History k) :
    let n : ℝ := k + 1
    let j : ℝ := fringeCount true h
    (𝔼 p, if fringeCount true (advance h p) = fringeCount true h + 1 then (1 : ℝ) else 0) =
      (n - 3 * j) * (n - 3 * j - 1) / n ^ 2 := by
  let s := (covered (active true k h))ᶜ
  have hc := covered_card _ (active_disjoint h) (fun _ ht => active_card _ ht)
  have hle := (covered (active true k h)).card_le_univ
  have hn : s.card = (k + 1) - 3 * fringeCount true h := by
    simp [s, Finset.card_compl, hc, fringeCount]
  have hb : 3 * fringeCount true h ≤ k + 1 := by simpa [hc, fringeCount] using hle
  have hd : s.card ≤ s.card * s.card := Nat.le_mul_self _
  simp only [up_iff]
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter]
  change (∑ _p ∈ univ.filter (· ∈ s.offDiag), (1 : ℝ)) / _ = _
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [sum_const, nsmul_eq_mul, mul_one, offDiag_card, Fintype.card_prod,
    Fintype.card_fin]
  rw [Nat.cast_sub hd, Nat.cast_mul, hn, Nat.cast_sub hb]
  push_cast
  ring

/-- For a fixed history with `n = k+1` leaves and `j` tridents, one uniform ordered choice
changes the count by at most one. The probabilities of increments `+1`, `-1`, and `0` are
`(n-3j)(n-3j-1)/n²`, `3j(3j-2)/n²`, and the remaining mass, respectively. This also covers
`j=0` and `3j=n`, without identifying a decrement at zero with a holding step. The cited chain
starts at two leaves with zero tridents. The one-lineage step is derived here: the forced split
leaves the trident count at zero with probability one.
Sources: Bienvenu, Lambert and Steel, arXiv:2007.09701, Proposition 4.6; also Fuchs, Liu and Yu,
arXiv:2204.07676, Lemma 1, equation (4). -/
theorem trident_transition {k : ℕ} (h : History k) :
    let n : ℝ := k + 1
    let j := fringeCount true h
    let v := fun p => fringeCount true (advance h p)
    let up := (n - 3 * j) * (n - 3 * j - 1) / n ^ 2
    let down := 3 * (j : ℝ) * (3 * j - 2) / n ^ 2
    (∀ p, v p ≤ j + 1 ∧ j ≤ v p + 1) ∧
    (𝔼 p, if v p = j + 1 then (1 : ℝ) else 0) = up ∧
    (𝔼 p, if v p + 1 = j then (1 : ℝ) else 0) = down ∧
    (𝔼 p, if v p = j then (1 : ℝ) else 0) = 1 - up - down := by
  dsimp only
  let v := fun p => fringeCount true (advance h p)
  let j := fringeCount true h
  let n : ℝ := k + 1
  let U := fun p => if v p = j + 1 then (1 : ℝ) else 0
  let D := fun p => if v p + 1 = j then (1 : ℝ) else 0
  let S := fun p => if v p = j then (1 : ℝ) else 0
  have cases' (p) : v p = j + 1 ∨ v p + 1 = j ∨ v p = j := by
    have := live_bounds h p
    change v p ≤ j + 1 ∧ j ≤ v p + 1 at this
    omega
  have drift (p) : (v p : ℝ) = j + U p - D p := by
    rcases cases' p with e | e | e
    · have ed : v p + 1 ≠ j := by omega
      simp only [U, D, ite_eq_left e, ite_eq_right ed, sub_zero]
      exact_mod_cast e
    · have eu : v p ≠ j + 1 := by omega
      simp only [U, D, ite_eq_right eu, ite_eq_left e, add_zero]
      have he : (v p : ℝ) + 1 = j := by exact_mod_cast e
      linarith
    · have eu : v p ≠ j + 1 := by omega
      have ed : v p + 1 ≠ j := by omega
      simp only [U, D, ite_eq_right eu, ite_eq_right ed, add_zero, sub_zero, e]
  have total (p) : S p = 1 - U p - D p := by
    rcases cases' p with e | e | e
    · have es : v p ≠ j := by omega
      have ed : v p + 1 ≠ j := by omega
      simp only [S, U, D, ite_eq_right es, ite_eq_left e, ite_eq_right ed, sub_self]
    · have es : v p ≠ j := by omega
      have eu : v p ≠ j + 1 := by omega
      simp only [S, U, D, ite_eq_right es, ite_eq_right eu, ite_eq_left e, sub_self, sub_zero]
    · have eu : v p ≠ j + 1 := by omega
      have ed : v p + 1 ≠ j := by omega
      simp only [S, U, D, ite_eq_left e, ite_eq_right eu, ite_eq_right ed, sub_zero]
  have hm := step_average h
  change (𝔼 p, (v p : ℝ)) = (1 - 3 / n) ^ 2 * j + (1 - 1 / n) at hm
  simp_rw [drift] at hm
  rw [expect_sub_distrib, expect_add_distrib, Fintype.expect_const] at hm
  have hu := up_average h
  change (𝔼 p, U p) = (n - 3 * j) * (n - 3 * j - 1) / n ^ 2 at hu
  have hn : n ≠ 0 := by dsimp [n]; positivity
  have dd : (𝔼 p, D p) = 3 * (j : ℝ) * (3 * j - 2) / n ^ 2 := by
    rw [hu] at hm
    field_simp [hn] at hm ⊢
    linarith
  refine ⟨live_bounds h, hu, dd, ?_⟩
  change (𝔼 p, S p) = _
  simp_rw [total]
  rw [expect_sub_distrib, expect_sub_distrib, Fintype.expect_const, hu, dd]

end RankedTreeChild
