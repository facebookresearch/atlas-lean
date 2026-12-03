/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentSweepAdjacency
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for sweep-line adjacency before a crossing

The three fixture segments lie on the lines $y=x$, $y=6-x$ and $y=5/2$. The first is given with its
right endpoint first. The second crossing, at $(3,3)$, is preceded by the crossing at $(5/2,5/2)$,
not by an endpoint. The horizontal segment separates the crossing pair before the preceding event
but lies below both throughout the tested slab. The concrete computations are independent of the
adjacency theorem; a separate example uses the theorem as a client.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

private noncomputable def fixture : Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) :=
  ![((6, 6), (0, 0)), ((1, 5), (8, -2)), ((2, 5 / 2), (7, 5 / 2))]

local notation "seg[" i "]" => segment ℝ (Prod.fst (fixture i)) (Prod.snd (fixture i))

private theorem mem_a {p : ℝ × ℝ} : p ∈ seg[0] ↔ 0 ≤ p.1 ∧ p.1 ≤ 6 ∧ p.2 = p.1 := by
  have height (x : ℝ) : lineY (0, 0) (6, 6) x = x := by
    have h := lineY_sub (0, 0) (6, 6) x 0
    have h₀ := lineY_left ((0, 0) : ℝ × ℝ) (6, 6)
    norm_num at h h₀
    linarith
  change p ∈ segment ℝ (6, 6) (0, 0) ↔ _
  rw [segment_symm ℝ ((6, 6) : ℝ × ℝ) (0, 0),
    mem_segment_iff_lineY (show (0 : ℝ) < 6 by norm_num), height]

private theorem mem_b {p : ℝ × ℝ} : p ∈ seg[1] ↔ 1 ≤ p.1 ∧ p.1 ≤ 8 ∧ p.2 = 6 - p.1 := by
  have height (x : ℝ) : lineY (1, 5) (8, -2) x = 6 - x := by
    have h := lineY_sub (1, 5) (8, -2) x 1
    have h₁ := lineY_left ((1, 5) : ℝ × ℝ) (8, -2)
    norm_num at h h₁
    linarith
  change p ∈ segment ℝ (1, 5) (8, -2) ↔ _
  rw [mem_segment_iff_lineY (show (1 : ℝ) < 8 by norm_num), height]

private theorem mem_c {p : ℝ × ℝ} : p ∈ seg[2] ↔ 2 ≤ p.1 ∧ p.1 ≤ 7 ∧ p.2 = 5 / 2 := by
  have height (x : ℝ) : lineY (2, 5 / 2) (7, 5 / 2) x = 5 / 2 := by
    have h := lineY_sub (2, 5 / 2) (7, 5 / 2) x 2
    have h₂ := lineY_left ((2, 5 / 2) : ℝ × ℝ) (7, 5 / 2)
    norm_num at h h₂
    linarith
  change p ∈ segment ℝ (2, 5 / 2) (7, 5 / 2) ↔ _
  rw [mem_segment_iff_lineY (show (2 : ℝ) < 7 by norm_num), height]

private theorem fixture_crossing {i j : Fin 3} {p : ℝ × ℝ} (hij : i ≠ j)
    (hp : p ∈ seg[i] ∩ seg[j]) : p = (5 / 2, 5 / 2) ∨ p = (3, 3) ∨ p = (7 / 2, 5 / 2) := by
  have hab (ha : p ∈ seg[0]) (hb : p ∈ seg[1]) : p = (3, 3) := by
    have ea := (mem_a.mp ha).2.2
    have eb := (mem_b.mp hb).2.2
    apply Prod.ext <;> norm_num <;> linarith only [ea, eb]
  have hac (ha : p ∈ seg[0]) (hc : p ∈ seg[2]) : p = (5 / 2, 5 / 2) := by
    have ea := (mem_a.mp ha).2.2
    have ec := (mem_c.mp hc).2.2
    apply Prod.ext <;> norm_num <;> linarith only [ea, ec]
  have hbc (hb : p ∈ seg[1]) (hc : p ∈ seg[2]) : p = (7 / 2, 5 / 2) := by
    have eb := (mem_b.mp hb).2.2
    have ec := (mem_c.mp hc).2.2
    apply Prod.ext <;> norm_num <;> linarith only [eb, ec]
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · exact Or.inr (Or.inl (hab hp.1 hp.2))
  · exact Or.inl (hac hp.1 hp.2)
  · exact Or.inr (Or.inl (hab hp.2 hp.1))
  · exact Or.inr (Or.inr (hbc hp.1 hp.2))
  · exact Or.inl (hac hp.2 hp.1)
  · exact Or.inr (Or.inr (hbc hp.2 hp.1))

private theorem fixture_events : segmentSweepEvents fixture =
    {(0, 0), (6, 6), (1, 5), (8, -2), (2, 5 / 2), (7, 5 / 2), (5 / 2, 5 / 2), (3, 3), (7 / 2, 5 / 2)} := by
  ext p
  rw [mem_segmentSweepEvents_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨i, rfl | rfl⟩ | ⟨i, j, hij, hp⟩)
    · fin_cases i <;> simp [fixture]
    · fin_cases i <;> simp [fixture]
    · rcases fixture_crossing hij hp with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨0, Or.inr rfl⟩
    · exact Or.inl ⟨0, Or.inl rfl⟩
    · exact Or.inl ⟨1, Or.inl rfl⟩
    · exact Or.inl ⟨1, Or.inr rfl⟩
    · exact Or.inl ⟨2, Or.inl rfl⟩
    · exact Or.inl ⟨2, Or.inr rfl⟩
    · exact Or.inr ⟨0, 2, by decide, by norm_num [Set.mem_inter_iff, mem_a, mem_c]⟩
    · exact Or.inr ⟨0, 1, by decide, by norm_num [Set.mem_inter_iff, mem_a, mem_b]⟩
    · exact Or.inr ⟨1, 2, by decide, by norm_num [Set.mem_inter_iff, mem_b, mem_c]⟩

private theorem fixture_nonvertical (i : Fin 3) : (fixture i).1.1 ≠ (fixture i).2.1 := by
  fin_cases i <;> norm_num [fixture]

private theorem fixture_no_endpoint ⦃i j : Fin 3⦄ (hij : i ≠ j) :
    (fixture i).1 ∉ seg[j] ∧ (fixture i).2 ∉ seg[j] := by
  constructor
  · intro h
    rcases fixture_crossing hij ⟨left_mem_segment ℝ _ _, h⟩ with he | he | he <;>
      have hx := congrArg Prod.fst he <;> fin_cases i <;> norm_num [fixture] at hx
  · intro h
    rcases fixture_crossing hij ⟨right_mem_segment ℝ _ _, h⟩ with he | he | he <;>
      have hx := congrArg Prod.fst he <;> fin_cases i <;> norm_num [fixture] at hx

private theorem fixture_no_triple ⦃i j k : Fin 3⦄ (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    seg[i] ∩ seg[j] ∩ seg[k] = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  have hnot (ha : p ∈ seg[0]) (hb : p ∈ seg[1]) (hc : p ∈ seg[2]) : False :=
    by linarith only [(mem_a.mp ha).2.2, (mem_b.mp hb).2.2, (mem_c.mp hc).2.2]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num at hij <;> norm_num at hjk <;> norm_num at hik
  all_goals apply hnot <;> first | exact hp.1.1 | exact hp.1.2 | exact hp.2

private theorem fixture_distinct_x : Set.InjOn Prod.fst (segmentSweepEvents fixture) := by
  rw [fixture_events]
  intro p hp q hq hpq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    first | rfl | norm_num at hpq

private theorem crossing_at_three : (3, 3) ∈ seg[0] ∩ seg[1] := by
  norm_num [Set.mem_inter_iff, mem_a, mem_b]

private theorem preceding_x :
    IsGreatest (Prod.fst '' segmentSweepEvents fixture ∩ Set.Iio (3 : ℝ)) (5 / 2) := by
  rw [fixture_events]
  refine ⟨⟨⟨(5 / 2, 5 / 2), by simp, rfl⟩, by norm_num⟩, ?_⟩
  rintro _ ⟨⟨q, hq, rfl⟩, hx⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    norm_num [Set.mem_Iio] at hx <;> norm_num

-- Compute the two active heights and exclude every possible intervening segment on the slab.
example (x : ℝ) (hx : x ∈ Set.Ioo (5 / 2 : ℝ) 3) :
    (x, x) ∈ seg[0] ∧ (x, 6 - x) ∈ seg[1] ∧ x < 6 - x ∧
      ∀ k y, (x, y) ∈ seg[k] → y ∉ Set.Ioo x (6 - x) := by
  obtain ⟨hl, hr⟩ := hx
  refine ⟨mem_a.mpr ⟨by linarith, by linarith, rfl⟩,
    mem_b.mpr ⟨by linarith, by linarith, rfl⟩, by linarith, ?_⟩
  intro k y hy ⟨hlo, hhi⟩
  fin_cases k
  · have he := (mem_a.mp hy).2.2
    linarith only [hlo, he]
  · have he := (mem_b.mp hy).2.2
    linarith only [hhi, he]
  · have he := (mem_c.mp hy).2.2
    linarith only [hl, hlo, he]

-- The horizontal segment was strictly between the pair before its crossing with segment 0.
example : (9 / 4, 9 / 4) ∈ seg[0] ∧ (9 / 4, 15 / 4) ∈ seg[1] ∧ (9 / 4, 5 / 2) ∈ seg[2] ∧
    (5 / 2 : ℝ) ∈ Set.Ioo (9 / 4) (15 / 4) := by
  norm_num [mem_a, mem_b, mem_c, Set.mem_Ioo]

-- Client of the public theorem: certify adjacency at the second crossing in this arrangement.
example (x : ℝ) (hx : x ∈ Set.Ioo (5 / 2 : ℝ) 3) :
    ∃ yi yj, (x, yi) ∈ seg[0] ∧ (x, yj) ∈ seg[1] ∧ yi ≠ yj ∧
      ∀ k y, (x, y) ∈ seg[k] → y ∉ Set.Ioo (min yi yj) (max yi yj) := by
  obtain ⟨q, ⟨_, hq, hadj⟩, _⟩ := crossing_segments_adjacent_before_meeting fixture
    fixture_nonvertical fixture_no_endpoint fixture_no_triple fixture_distinct_x
    (by decide) crossing_at_three
  have hqx := hq.unique preceding_x
  exact hadj x (by rw [hqx]; exact hx)

#print axioms crossing_segments_adjacent_before_meeting

end Cslib.Algorithms.Lean.Geometry
