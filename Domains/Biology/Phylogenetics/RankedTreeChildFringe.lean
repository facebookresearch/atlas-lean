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
public import Mathlib.Data.Real.Basic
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

private def nextTips {n : ℕ} (p : Fin n × Fin n) : Finset (Fin (n + 1)) :=
  {p.1.castSucc, p.2.castSucc, Fin.last n}

private def survivors {n : ℕ} (p : Fin n × Fin n) (xs : List (Finset (Fin n))) :=
  (xs.filter fun s => decide (p.1 ∉ s ∧ p.2 ∉ s)).map (fun s => s.map Fin.castSuccEmb)

private def active (retic : Bool) : (k : ℕ) → History k → List (Finset (Fin (k + 1)))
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

private def inputs {k : ℕ} (h : History k) (i : Fin k) : Finset ℕ :=
  {((h i).1 : ℕ), ((h i).2 : ℕ)}

private def outputs {k : ℕ} (h : History k) (i : Fin k) : Finset ℕ :=
  insert (i.val + 1) (inputs h i)

private def classify {k : ℕ} (h : History k) (i j : Fin k) : Option TwoEventShape :=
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
      · have hab : p.1.castSucc ≠ p.2.castSucc := fun e => of_decide_eq_true hp (Fin.ext (congrArg Fin.val e))
        have ha := (Fin.castSucc_lt_last p.1).ne
        have hb := (Fin.castSucc_lt_last p.2).ne
        simp [nextTips, hab, ha, hb]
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
  <;> field_simp <;> ring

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
    simp [mul_add]

private theorem birth_average (k : ℕ) :
    (𝔼 p : Fin (k + 1) × Fin (k + 1), if p.1 ≠ p.2 then (1 : ℝ) else 0) =
      1 - 1 / (k + 1 : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter]
  have he : (univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1 ≠ p.2) =
      (univ : Finset (Fin (k + 1))).offDiag := by ext p; simp
  simp [he, offDiag_card, Fintype.card_prod]
  <;> field_simp <;> ring

/-- For `k + 1` leaves the mean number of tridents is the arithmetic average of the live
reticulation count over all ordered forward histories of length `k`.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, §2, forward construction and Lemma 2. -/
noncomputable def tridentMean (k : ℕ) : ℝ := 𝔼 h : History k, (fringeCount true h : ℝ)

/-- With `n = k + 1` leaves, the uniform mean after one more event is
`(1 - 3/n)²` times the previous mean plus `1 - 1/n`. This includes the initial forced split.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, Lemma 2; the one-lineage extension is derived here. -/
theorem tridentMean_succ (k : ℕ) : tridentMean (k + 1) =
    (1 - 3 / (k + 1 : ℝ)) ^ 2 * tridentMean k + 1 - 1 / (k + 1 : ℝ) := by
  classical
  let P := Fin (k + 1) × Fin (k + 1)
  let e : P × History k ≃ History (k + 1) := Fin.snocEquiv _
  have hstep (p : P) (h : History k) : (fringeCount true (e (p, h)) : ℝ) =
      ((survivors p (active true k h)).length : ℝ) + (if p.1 ≠ p.2 then 1 else 0) := by
    dsimp [e, fringeCount, active]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    by_cases hp : p.1 = p.2 <;> simp [hp]
  unfold tridentMean
  rw [← expect_equiv e (by simp) (fun x _ => rfl), ← univ_product_univ, expect_product,
    expect_comm]
  simp_rw [hstep, expect_add_distrib, survivors_average _ (fun _ ht => active_card _ ht),
    birth_average]
  rw [expect_add_distrib, ← mul_expect]
  simp [P, fringeCount, sub_eq_add_neg, add_assoc]

/-- For every `n ≥ 4`, the uniform trident mean with `n` leaves is
`(15n³ - 85n² + 144n - 71)n / (105(n-1)(n-2)(n-3))`.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, Lemma 2, equation (5). -/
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
    field_simp <;> ring

end RankedTreeChild
