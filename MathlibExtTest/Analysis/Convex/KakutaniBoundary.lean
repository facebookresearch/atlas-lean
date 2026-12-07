/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.KakutaniFixedPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Worked case and boundary witnesses for `KakutaniFixedPoint.exists_mem_self` on `K = [0, 1]`.

* `halfInterval_kakutani`: the interval-valued correspondence `x ↦ [x/2, 1/2]` satisfies every
  hypothesis; the theorem yields a fixed point, and independently its fixed-point set is exactly
  `[0, 1/2]` (`fixedSet_halfInterval`).
* `farPoint_boundary`: `x ↦ {y ∈ [0, 1] | |y - x| ≥ 1/3}` has a closed graph and nonempty values
  in `[0, 1]`, its value at `1/2` is not convex, and it has no fixed point.
* `lateInterval_boundary`: `x ↦ {y ∈ [0, 1] | y ≥ x + 1/2}` has a closed graph and convex values
  in `[0, 1]`, its value at `1` is empty, and it has no fixed point.
-/

@[expose] public section

open Set MathlibExt.Analysis.Convex.KakutaniFixedPoint

namespace MathlibExtTest.Analysis.Convex.KakutaniBoundary

/-- The interval-valued correspondence `x ↦ [x/2, 1/2]`. -/
noncomputable def halfInterval (x : ℝ) : Set ℝ := Icc (x / 2) (1 / 2)

theorem isClosed_graph_halfInterval :
    IsClosed {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ halfInterval q.1} :=
  (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le (continuous_fst.div_const 2) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

/-- Independent computation of the fixed-point set of `halfInterval` on `[0, 1]`. -/
theorem fixedSet_halfInterval :
    {x | x ∈ Icc (0 : ℝ) 1 ∧ x ∈ halfInterval x} = Icc 0 (1 / 2) := by
  ext x
  simp only [mem_ofPred_eq, halfInterval, mem_Icc]
  constructor
  · rintro ⟨⟨h0, _⟩, _, h2⟩
    exact ⟨h0, h2⟩
  · rintro ⟨h0, h2⟩
    exact ⟨⟨h0, by linarith⟩, by linarith, h2⟩

/-- Worked case: Kakutani's theorem applies to `halfInterval`, and the fixed point it produces
lies in `[0, 1/2]`. -/
theorem halfInterval_kakutani : ∃ x ∈ Icc (0 : ℝ) 1, x ∈ halfInterval x ∧ x ≤ 1 / 2 := by
  obtain ⟨x, hx, hmem⟩ := exists_mem_self (Φ := halfInterval) isCompact_Icc (convex_Icc 0 1)
    ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (fun x hx => ⟨1 / 2, by linarith [hx.2], le_rfl⟩) (fun _ _ => convex_Icc _ _)
    (fun _ hx _ hy => ⟨by linarith [hx.1, hy.1], by linarith [hy.2]⟩)
    isClosed_graph_halfInterval
  exact ⟨x, hx, hmem, hmem.2⟩

/-- The far-point correspondence `x ↦ {y ∈ [0, 1] | |y - x| ≥ 1/3}`. -/
noncomputable def farPoint (x : ℝ) : Set ℝ := {y | y ∈ Icc (0 : ℝ) 1 ∧ 1 / 3 ≤ |y - x|}

theorem isClosed_graph_farPoint :
    IsClosed {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ farPoint q.1} :=
  (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_Icc.preimage continuous_snd).inter
      (isClosed_le continuous_const (continuous_snd.sub continuous_fst).abs))

theorem farPoint_nonempty : ∀ x ∈ Icc (0 : ℝ) 1, (farPoint x).Nonempty := by
  intro x hx
  by_cases h : x ≤ 1 / 2
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [abs_of_nonneg (by linarith [hx.2])]
    linarith
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [zero_sub, abs_neg, abs_of_nonneg hx.1]
    linarith

theorem farPoint_subset : ∀ x ∈ Icc (0 : ℝ) 1, farPoint x ⊆ Icc 0 1 := fun _ _ _ hy => hy.1

theorem not_convex_farPoint_half : ¬ Convex ℝ (farPoint (1 / 2)) := by
  intro h
  have h0 : (0 : ℝ) ∈ farPoint (1 / 2) := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have h1 : (1 : ℝ) ∈ farPoint (1 / 2) := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
    norm_num
  have hmid := (h h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).2
  simp only [smul_eq_mul] at hmid
  norm_num at hmid

theorem farPoint_no_fixedPoint : ¬ ∃ x ∈ Icc (0 : ℝ) 1, x ∈ farPoint x := by
  rintro ⟨x, _, hx⟩
  have h := hx.2
  rw [sub_self, abs_zero] at h
  norm_num at h

/-- Boundary witness for convex values: closed graph, nonempty values in `[0, 1]`, a nonconvex
value, and no fixed point. -/
theorem farPoint_boundary :
    IsClosed {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ farPoint q.1} ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (farPoint x).Nonempty) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, farPoint x ⊆ Icc 0 1) ∧ ¬ Convex ℝ (farPoint (1 / 2)) ∧
      ¬ ∃ x ∈ Icc (0 : ℝ) 1, x ∈ farPoint x :=
  ⟨isClosed_graph_farPoint, farPoint_nonempty, farPoint_subset, not_convex_farPoint_half,
    farPoint_no_fixedPoint⟩

/-- The late-interval correspondence `x ↦ {y ∈ [0, 1] | y ≥ x + 1/2}`. -/
noncomputable def lateInterval (x : ℝ) : Set ℝ := {y | y ∈ Icc (0 : ℝ) 1 ∧ x + 1 / 2 ≤ y}

theorem isClosed_graph_lateInterval :
    IsClosed {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ lateInterval q.1} :=
  (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_Icc.preimage continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_const) continuous_snd))

theorem convex_lateInterval : ∀ x ∈ Icc (0 : ℝ) 1, Convex ℝ (lateInterval x) :=
  fun x _ => (convex_Icc 0 1).inter (convex_Ici (x + 1 / 2))

theorem lateInterval_subset : ∀ x ∈ Icc (0 : ℝ) 1, lateInterval x ⊆ Icc 0 1 :=
  fun _ _ _ hy => hy.1

theorem lateInterval_zero_nonempty : (lateInterval 0).Nonempty :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem lateInterval_one_eq_empty : lateInterval 1 = ∅ :=
  eq_empty_of_forall_notMem fun _ hy => by linarith [hy.1.2, hy.2]

theorem lateInterval_no_fixedPoint : ¬ ∃ x ∈ Icc (0 : ℝ) 1, x ∈ lateInterval x := by
  rintro ⟨x, _, hx⟩
  linarith [hx.2]

/-- Boundary witness for nonempty values: closed graph, convex values in `[0, 1]`, nonempty at
`0` but empty at `1`, and no fixed point. -/
theorem lateInterval_boundary :
    IsClosed {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ lateInterval q.1} ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Convex ℝ (lateInterval x)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, lateInterval x ⊆ Icc 0 1) ∧ (lateInterval 0).Nonempty ∧
      lateInterval 1 = ∅ ∧ ¬ ∃ x ∈ Icc (0 : ℝ) 1, x ∈ lateInterval x :=
  ⟨isClosed_graph_lateInterval, convex_lateInterval, lateInterval_subset,
    lateInterval_zero_nonempty, lateInterval_one_eq_empty, lateInterval_no_fixedPoint⟩

end MathlibExtTest.Analysis.Convex.KakutaniBoundary
