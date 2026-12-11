/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.MyersBitVector
public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Bounds
import CSLibExt.Algorithms.Lean.DynamicProgramming.AlignmentBridges

/-!
# Verifying a candidate read-mapping window

The Myers scan updates a column of vertical edit-distance deltas in parallel. Its correctness
against the free-start dynamic program is `MyersBitVector.myersMatches_eq`. Here we connect that
program to ordinary Levenshtein distance on reference factors, then characterize the absolute
endpoints reported when scanning only a candidate's window. All intervals are half open.

Cheng et al., *BitMapper: an efficient all-mapper based on bit-vector computing*, BMC
Bioinformatics 16, 192 (2015), Lemma 1 and equations (2)–(3), doi:10.1186/s12859-015-0626-9.
We use the full-height Myers column update, not a diagonally banded or packed implementation.
-/

@[expose] public section

namespace Bioinformatics.ReadVerification

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Alignment.MyersBitVector

variable {α : Type*} [DecidableEq α]

-- Cost for a fixed start g, as opposed to the free start in dp.
private abbrev factorCost (p t : List α) (i j g : ℕ) : ℕ :=
  (editDistance (p.take i) ((t.take j).drop g)).ret.distance

private theorem factorCost_step (p t : List α) {i j g : ℕ}
    (hi : i < p.length) (hj : j < t.length) (hg : g ≤ j) :
    factorCost p t (i + 1) (j + 1) g =
      min (min (factorCost p t i (j + 1) g + 1) (factorCost p t (i + 1) j g + 1))
        (factorCost p t i j g + if p[i]? = t[j]? then 0 else 1) := by
  have ht : (t.take (j + 1)).drop g = (t.take j).drop g ++ [t[j]] := by
    rw [List.take_succ_eq_append_getElem hj, List.drop_append_of_le_length]
    simpa [Nat.min_eq_left hj.le] using hg
  simp only [factorCost, List.take_succ_eq_append_getElem hi, ht, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.some.injEq]
  let x := p.take i
  let y := (t.take j).drop g
  have h := nwScore_snoc (fun a b : α ↦ if a == b then 0 else -1) (-1) x y p[i] t[j]
  have h₁ := editDistance_distance_eq_neg_nwScore (x ++ [p[i]]) (y ++ [t[j]])
  have h₂ := editDistance_distance_eq_neg_nwScore x (y ++ [t[j]])
  have h₃ := editDistance_distance_eq_neg_nwScore (x ++ [p[i]]) y
  have h₄ := editDistance_distance_eq_neg_nwScore x y
  dsimp only [x, y] at h h₁ h₂ h₃ h₄
  have hm : (if p[i] = t[j] then 0 else 1 : ℕ) = (if p[i] == t[j] then 0 else 1) := by
    simp only [beq_iff_eq]
  rw [hm]
  clear hm
  cases he : p[i] == t[j] <;>
    simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

private theorem dp_le_row (p t : List α) (i j : ℕ) : dp p t i j ≤ i := by
  induction i with
  | zero => simp
  | succ i ih => have := dp_succ_left_le p t i j; omega

-- A least-cost start exists, and no fixed start improves on the free-start cell.
private theorem cell_minimum (p t : List α) (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ t.length) :
    (∃ g ≤ j, factorCost p t i j g ≤ dp p t i j) ∧
    ∀ g ≤ j, dp p t i j ≤ factorCost p t i j g := by
  match i, j with
  | 0, j =>
    refine ⟨⟨j, le_rfl, ?_⟩, fun _ _ ↦ ?_⟩ <;> simp [factorCost, editDistance_nil_left]
  | i + 1, 0 =>
    refine ⟨⟨0, le_rfl, ?_⟩, fun _ _ ↦ ?_⟩ <;>
      simp [factorCost, editDistance_nil_right, Nat.min_eq_left hi]
  | i + 1, j + 1 =>
    have hip : i < p.length := by omega
    have hjt : j < t.length := by omega
    obtain ⟨⟨u, hu, hU⟩, up⟩ := cell_minimum p t i (j + 1) hip.le hj
    obtain ⟨⟨l, hl, hL⟩, left⟩ := cell_minimum p t (i + 1) j hi hjt.le
    obtain ⟨⟨a, ha, hA⟩, diag⟩ := cell_minimum p t i j hip.le hjt.le
    have hdp := dp_succ_succ p t i j
    constructor
    · -- Choose a start attaining the predecessor that supplied the minimum.
      by_cases h : dp p t (i + 1) (j + 1) = dp p t i (j + 1) + 1
      · refine ⟨u, hu, ?_⟩
        rcases Nat.lt_or_eq_of_le hu with hu' | rfl
        · have := factorCost_step p t hip hjt (Nat.le_of_lt_succ hu'); omega
        · simp only [factorCost, List.drop_take_self, editDistance_nil_right, List.length_take,
            Nat.min_eq_left hi, Nat.min_eq_left hip.le] at hU ⊢
          omega
      by_cases h' : dp p t (i + 1) (j + 1) = dp p t (i + 1) j + 1
      · refine ⟨l, by omega, ?_⟩
        have := factorCost_step p t hip hjt hl
        omega
      · refine ⟨a, by omega, ?_⟩
        have := factorCost_step p t hip hjt ha
        omega
    · intro g hg
      rcases Nat.lt_or_eq_of_le hg with hg' | rfl
      · have hg₀ := Nat.le_of_lt_succ hg'
        have := factorCost_step p t hip hjt hg₀
        have := up g hg
        have := left g hg₀
        have := diag g hg₀
        omega
      · simpa [factorCost, editDistance_nil_right, Nat.min_eq_left hi] using
          dp_le_row p t (i + 1) (j + 1)
termination_by (i, j)

/-- The free-start cell at in-bounds prefix lengths `i,j` is at most `k` exactly when some
suffix of the first `j` text characters has ordinary unit-cost edit distance at most `k`
from the first `i` pattern characters. The empty suffix (`g = j`) is included. This is the
substring interpretation of the recurrence in Cheng et al., equation (2). -/
theorem dp_le_iff_exists_editDistance (p t : List α) {i j : ℕ} (hi : i ≤ p.length)
    (hj : j ≤ t.length) (k : ℕ) :
    dp p t i j ≤ k ↔ ∃ g ≤ j, (editDistance (p.take i) ((t.take j).drop g)).ret.distance ≤ k := by
  obtain ⟨⟨g, hg, hbest⟩, hmin⟩ := cell_minimum p t i j hi hj
  exact ⟨fun h ↦ ⟨g, hg, hbest.trans h⟩, fun ⟨b, hb, h⟩ ↦ (hmin b hb).trans h⟩

/-- Scan the clipped reference interval `[d-k, d+|p|+k)` using Myers' delta-encoded column
update at threshold `k`; return the positive local endpoints translated to absolute, exclusive
reference coordinates. The first character of the reference has index zero. -/
def verifyWindow (p ref : List α) (d k : ℕ) : List ℕ :=
  (myersMatches p (ref.extract (d - k) (d + p.length + k)) k).map ((d - k) + ·)

omit [DecidableEq α] in
private theorem window_factor (ref : List α) (lo stop j g : ℕ)
    (hj : j ≤ (ref.extract lo stop).length) :
    (((ref.extract lo stop).take j).drop g) = ref.extract (lo + g) (lo + j) := by
  have h : j ≤ stop - lo := by
    simp only [List.extract_eq_take_drop, List.length_take] at hj
    omega
  simp only [List.extract_eq_take_drop, List.take_take, Nat.min_eq_left h, List.drop_take,
    List.drop_drop, Nat.add_sub_add_left]

/-- For a nonempty read, the delta-encoded verifier reports the absolute exclusive endpoint `e`
exactly when it lies after the left edge and at or before the clipped right edge of the window,
and a reference factor `[b,e)` wholly inside that window has ordinary edit distance at most `k`
from the read. Derived from Myers' column recurrence and Cheng et al., equation (2). -/
theorem mem_verifyWindow_iff {p : List α} (hp : p ≠ []) (ref : List α) (d k e : ℕ) :
    e ∈ verifyWindow p ref d k ↔
      d - k < e ∧ e ≤ min (d + p.length + k) ref.length ∧
        ∃ b, d - k ≤ b ∧ b ≤ e ∧ (editDistance p (ref.extract b e)).ret.distance ≤ k := by
  let lo := d - k
  let stop := d + p.length + k
  let w := ref.extract lo stop
  change e ∈ (myersMatches p w k).map (lo + ·) ↔ lo < e ∧ e ≤ min stop ref.length ∧ _
  have hlen : w.length = min (stop - lo) (ref.length - lo) := by simp [w]
  simp only [List.mem_map, myersMatches_eq hp, List.mem_filter, List.mem_range'_1,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, ⟨⟨hj₀, hj⟩, hscore⟩, rfl⟩
    have hjw : j ≤ w.length := by omega
    obtain ⟨g, hg, h⟩ := (dp_le_iff_exists_editDistance p w le_rfl hjw k).mp (by omega)
    rw [List.take_length, window_factor ref lo stop j g hjw] at h
    exact ⟨by omega, by omega, lo + g, by omega, by omega, h⟩
  · rintro ⟨hlo, he, b, hb, hbe, hdist⟩
    have hjw : e - lo ≤ w.length := by omega
    have h : (w.take (e - lo)).drop (b - lo) = ref.extract b e := by
      calc
        _ = ref.extract (lo + (b - lo)) (lo + (e - lo)) :=
          window_factor ref lo stop (e - lo) (b - lo) hjw
        _ = _ := by rw [Nat.add_sub_of_le (show lo ≤ b from hb), Nat.add_sub_of_le hlo.le]
    have hscore := (dp_le_iff_exists_editDistance p w le_rfl hjw k).mpr
      ⟨b - lo, by omega, by simpa only [List.take_length, h] using hdist⟩
    exact ⟨e - lo, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

/-- **Seeded start and end bounds** (Cheng et al., Lemma 1). Align the same seed in a read
`x ++ seed ++ y` and a reference factor `u ++ seed ++ v` starting at `s`. Its reference offset
`s + |u|` equals `d + |x|` for the predicted start `d`. If the two flanks can be aligned with
at most `k` edits in total, the actual start is within `k` of `d`, and the exclusive end is
within `k` of `d + |read|`. Bounds below zero are clipped to zero. The seed occurrence must be
the one used by this alignment, not merely another occurrence in the reference. -/
theorem seeded_window_bounds (x seed y u v : List α) (s d k : ℕ)
    (hseed : s + u.length = d + x.length)
    (hcost : (editDistance x u).ret.distance + (editDistance y v).ret.distance ≤ k) :
    d - k ≤ s ∧ s ≤ d + k ∧
      d + (x ++ seed ++ y).length - k ≤ s + (u ++ seed ++ v).length ∧
      s + (u ++ seed ++ v).length ≤ d + (x ++ seed ++ y).length + k := by
  have h₁ := length_le_length_add_editDistance x u
  have h₂ := length_le_length_add_editDistance u x
  have h₃ := length_le_length_add_editDistance y v
  have h₄ := length_le_length_add_editDistance v y
  rw [editDistance_comm u x] at h₂
  rw [editDistance_comm v y] at h₄
  simp only [List.length_append]
  omega

end Bioinformatics.ReadVerification
