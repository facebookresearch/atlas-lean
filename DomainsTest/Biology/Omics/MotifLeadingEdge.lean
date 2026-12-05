/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.MotifLeadingEdge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Tests for leading-edge target selection: a library of five rankings whose background is
nondecreasing, where the leading edge is a rank at which the recovery curve has just increased
(non-vacuity of the spec); two identical rankings, where the smallest of two maximizers is
taken; and two rankings whose background decreases, where the leading edge is not at a jump of
the recovery curve, so the spec needs its monotonicity hypothesis. -/

namespace DomainsTest.Biology.Omics.MotifLeadingEdge

open Domains.Biology.Omics.MotifRecoveryEnrichment Domains.Biology.Omics.MotifLeadingEdge
open scoped BigOperators

variable {G N : ℕ}

/-- The background `b x` of `leadingEdge`, written out. -/
private noncomputable def background (rank : Fin N → Equiv.Perm (Fin G)) (Q : Finset (Fin G))
    (hN : 2 ≤ N) (x : ℕ) : ℝ :=
  let r (j : Fin N) : ℝ := ((recoveryEnrichment rank Q hN) j).1 x
  (𝔼 j, r j) + 2 * Real.sqrt (𝔼 j, (r j - 𝔼 k, r k) ^ 2)

/-- The score `rec m x - b x` of `leadingEdge`. -/
private noncomputable def score (rank : Fin N → Equiv.Perm (Fin G)) (Q : Finset (Fin G))
    (hN : 2 ≤ N) (m : Fin N) (x : ℕ) : ℝ :=
  ((recoveryEnrichment rank Q hN) m).1 x - background rank Q hN x

/-- The leading edge is the rank `x` in `[1, X_max]` that maximizes the score and beats every
smaller rank there; the targets are the query genes of one-based rank at most `x`. -/
private theorem leadingEdge_eq (rank : Fin N → Equiv.Perm (Fin G)) (Q : Finset (Fin G))
    (hN : 2 ≤ N) (Xmax : {X : ℕ // 1 ≤ X ∧ X ≤ G}) (m : Fin N) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 Xmax.val)
    (hmax : ∀ y ∈ Finset.Icc 1 Xmax.val, score rank Q hN m y ≤ score rank Q hN m x)
    (hmin : ∀ y ∈ Finset.Icc 1 Xmax.val, y < x → score rank Q hN m y < score rank Q hN m x) :
    leadingEdge rank Q hN Xmax m = (x, Q.filter fun g => (rank m g).val + 1 ≤ x) := by
  have hfind : (leadingEdge rank Q hN Xmax m).1 = x := by
    unfold leadingEdge
    dsimp only
    rw [Nat.find_eq_iff]
    exact ⟨⟨hx, hmax⟩, fun y hy ⟨hyI, hy'⟩ => absurd (hy' x hx) (not_le.2 (hmin y hyI hy))⟩
  refine Prod.ext hfind ?_
  change (Q.filter fun g => (rank m g).val + 1 ≤ (leadingEdge rank Q hN Xmax m).1) = _
  rw [hfind]

private theorem expect_two (v : Fin 2 → ℝ) : (𝔼 j, v j) = (v 0 + v 1) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Fintype.card_fin]
  norm_num

private theorem expect_five (v : Fin 5 → ℝ) :
    (𝔼 j, v j) = (v 0 + v 1 + v 2 + v 3 + v 4) / 5 := by
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_five, Fintype.card_fin]
  norm_num

/-! ### Five rankings with a nondecreasing background -/

/-- Ranking `0` puts gene `0` first and gene `1` last; rankings `1` to `4` put gene `2`
first, gene `0` second and gene `1` last. -/
private def rankFive (j : Fin 5) : Equiv.Perm (Fin 3) :=
  if j = 0 then Equiv.swap 1 2 else finRotate 3

private def queryFive : Finset (Fin 3) := {0, 1}

private def thresholdTwo : {X : ℕ // 1 ≤ X ∧ X ≤ 3} := ⟨2, by norm_num⟩

private theorem recFive (j : Fin 5) :
    ((recoveryEnrichment rankFive queryFive (by decide)) j).1 1 = (if j = 0 then 1 else 0) ∧
      ((recoveryEnrichment rankFive queryFive (by decide)) j).1 2 = 1 := by
  simp only [recoveryEnrichment_rec_eq_sum_indicator]
  revert j
  decide +kernel

-- The background `b x = r̄ x + 2 s x` of the five rankings is `1` at ranks `1` and `2`: at
-- rank `1` the recoveries are `1, 0, 0, 0, 0`, with mean `1 / 5` and standard deviation `2 / 5`,
-- and at rank `2` they are all `1`.
private theorem backgroundFive (x : ℕ) (hx : x = 1 ∨ x = 2) :
    background rankFive queryFive (by decide) x = 1 := by
  rcases hx with rfl | rfl
  · have hsq : Real.sqrt (4 / 25) = 2 / 5 := by
      rw [show (4 / 25 : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [background, expect_five, (recFive _).1]
    norm_num [hsq]
  · simp only [background, expect_five, (recFive _).2]
    norm_num

/-- With threshold `X_max = 2`, motif `1` recovers no query gene at rank `1` and gene `0` at
rank `2`, with scores `-1` and `0`, so its leading edge is `2` and its predicted target set is
`{0}`. -/
example : leadingEdge rankFive queryFive (by decide) thresholdTwo 1 = (2, {0}) := by
  have hs (x : ℕ) (hx : x = 1 ∨ x = 2) :
      score rankFive queryFive (by decide) 1 x = if x = 1 then -1 else 0 := by
    simp only [score, backgroundFive x hx]
    rcases hx with rfl | rfl <;> simp [(recFive 1).1, (recFive 1).2]
  rw [leadingEdge_eq (x := 2) _ _ _ _ _ (by decide)]
  · congr 1
  · intro y hy
    rcases (by simpa [thresholdTwo] using hy : 1 ≤ y ∧ y ≤ 2) with ⟨h1, h2⟩
    interval_cases y <;> norm_num [hs]
  · intro y hy hlt
    rcases (by simpa [thresholdTwo] using hy : 1 ≤ y ∧ y ≤ 2) with ⟨h1, h2⟩
    interval_cases y
    norm_num [hs]

/-- On the five rankings the background is nondecreasing on the ranks `1, 2`, and `leadingEdge_spec`
gives a leading edge of motif `1` at a jump of its recovery curve (non-vacuity). -/
example :
    let e := leadingEdge rankFive queryFive (by decide) thresholdTwo 1
    e.2.card = ((recoveryEnrichment rankFive queryFive (by decide)) 1).1 e.1 ∧
      (e.1 = 1 ∨ ((recoveryEnrichment rankFive queryFive (by decide)) 1).1 (e.1 - 1) <
        ((recoveryEnrichment rankFive queryFive (by decide)) 1).1 e.1) := by
  intro e
  obtain ⟨hcard, hjump⟩ := leadingEdge_spec rankFive queryFive (by decide) thresholdTwo 1
  refine ⟨hcard, hjump ?_⟩
  intro x hx y hy _
  change background rankFive queryFive (by decide) x ≤ background rankFive queryFive (by decide) y
  rw [backgroundFive x (by simp [thresholdTwo] at hx; omega),
    backgroundFive y (by simp [thresholdTwo] at hy; omega)]

/-! ### Ties: the smallest maximizer -/

private def rankSame (_ : Fin 2) : Equiv.Perm (Fin 2) := Equiv.refl _

private def threshold (G : ℕ) (hG : 1 ≤ G) : {X : ℕ // 1 ≤ X ∧ X ≤ G} := ⟨G, hG, le_rfl⟩

/-- Two identical rankings that put the one query gene `0` first have background `1` at
ranks `1` and `2`, so both ranks score `0`; the leading edge is the smaller, `1`. -/
example : leadingEdge rankSame {0} (by decide) (threshold 2 (by norm_num)) 0 = (1, {0}) := by
  have hr (j : Fin 2) (x : ℕ) (hx : x = 1 ∨ x = 2) :
      ((recoveryEnrichment rankSame {0} (by decide)) j).1 x = 1 := by
    simp only [recoveryEnrichment_rec_eq_sum_indicator]
    rcases hx with rfl | rfl <;> revert j <;> decide +kernel
  have hs (x : ℕ) (hx : x = 1 ∨ x = 2) : score rankSame {0} (by decide) 0 x = 0 := by
    simp only [score, background, hr _ x hx, expect_two]
    norm_num
  rw [leadingEdge_eq (x := 1) _ _ _ _ _ (by decide)]
  · congr 1
  · intro y hy
    rcases (by simpa [threshold] using hy : 1 ≤ y ∧ y ≤ 2) with ⟨h1, h2⟩
    rw [hs y (by omega), hs 1 (by omega)]
  · intro y hy hlt
    exact absurd hlt (by simp [threshold] at hy; omega)

/-! ### A decreasing background -/

/-- Ranking `0` puts gene `0` first; ranking `1` puts it second. -/
private def rankSplit (j : Fin 2) : Equiv.Perm (Fin 2) :=
  if j = 0 then Equiv.refl _ else Equiv.swap 0 1

/-- For the query `{0}` the background is `3 / 2` at rank `1` (recoveries `1, 0`) and `1` at
rank `2` (recoveries `1, 1`). Motif `0` recovers gene `0` at rank `1`, so it scores `-1 / 2`
and `0` at ranks `1` and `2`: its leading edge is `2`, although its recovery curve is `1` at
both ranks. Without a nondecreasing background, the leading edge need not be at a jump. -/
example : leadingEdge rankSplit {0} (by decide) (threshold 2 (by norm_num)) 0 = (2, {0}) ∧
    ((recoveryEnrichment rankSplit {0} (by decide)) 0).1 1 =
      ((recoveryEnrichment rankSplit {0} (by decide)) 0).1 2 := by
  have hr (j : Fin 2) :
      ((recoveryEnrichment rankSplit {0} (by decide)) j).1 1 = (if j = 0 then 1 else 0) ∧
        ((recoveryEnrichment rankSplit {0} (by decide)) j).1 2 = 1 := by
    simp only [recoveryEnrichment_rec_eq_sum_indicator]
    revert j
    decide +kernel
  have hsq : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs1 : score rankSplit {0} (by decide) 0 1 = -1 / 2 := by
    simp only [score, background, expect_two, (hr 0).1, (hr 1).1]
    norm_num [hsq]
  have hs2 : score rankSplit {0} (by decide) 0 2 = 0 := by
    simp only [score, background, expect_two, (hr 0).2, (hr 1).2]
    norm_num
  refine ⟨?_, by rw [(hr 0).1, (hr 0).2]; rfl⟩
  rw [leadingEdge_eq (x := 2) _ _ _ _ _ (by decide)]
  · congr 1
  · intro y hy
    rcases (by simpa [threshold] using hy : 1 ≤ y ∧ y ≤ 2) with ⟨h1, h2⟩
    interval_cases y <;> norm_num [hs1, hs2]
  · intro y hy hlt
    rcases (by simpa [threshold] using hy : 1 ≤ y ∧ y ≤ 2) with ⟨h1, h2⟩
    interval_cases y
    norm_num [hs1, hs2]

end DomainsTest.Biology.Omics.MotifLeadingEdge
