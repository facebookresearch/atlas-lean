/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.LocalGroupChart.Boundary
import MathlibExt.Topology.Algebra.LocalGroupChart.Shrink
import Mathlib.Tactic

/-!
# Partial product laws on real and quotient neighborhoods
-/

noncomputable section
open Set Metric Function Topology Topology.LocalGroupChart
open scoped Real Pointwise
namespace LocalGroupChartTest

example : InjOn ((↑) : ℝ → AddCircle (1 : ℝ)) (Ioo (-(1 / 2)) (1 / 2)) :=
  (interval_tests zero_lt_one (by norm_num) (by norm_num)).1.mpr (by norm_num)
example : ¬ InjOn ((↑) : ℝ → AddCircle (1 : ℝ)) (Ioo (-(3 / 5)) (3 / 5)) := by
  rw [(interval_tests zero_lt_one (by norm_num) (by norm_num)).1]; norm_num
example : preserves (· * ·) (· + ·) (circle_chart (T := (1 : ℝ)) (l := 1 / 3) (u := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm :=
  (circle_laws ..).2.mpr (by constructor <;> norm_num)
example : ¬ preserves (· * ·) (· + ·) (circle_chart (T := (1 : ℝ)) (l := 2 / 5) (u := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm := by
  rw [(circle_laws ..).2]; norm_num
-- Only the second bound fails here: the positive end wraps first.
example : ¬ preserves (· * ·) (· + ·) (circle_chart (T := (1 : ℝ)) (l := 1 / 10) (u := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm := by
  rw [(circle_laws ..).2]; norm_num
example : preserves (· * ·) (· + ·) (circle_chart (T := (1 : ℝ)) (l := 1 / 10) (u := 9 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm :=
  (circle_laws ..).2.mpr (by constructor <;> norm_num)
example : phase 1 (-(1 / 3)) = phase 1 (1 / 3) * phase 1 (1 / 3) := by
  rw [← phase_add]; apply congrArg AddCircle.toCircle
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by norm_num⟩
example (r : ℝ) (hr : 0 < r) (hi : r + r ≤ 1) (z : phase 1 '' Ioo (-r) r) :
    ((circle_chart zero_lt_one hr hr hi).symm z).val = (z.val : ℂ).arg / (2 * π) := by
  simpa using (centered_read zero_lt_one hr hi).2 z
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (hr : 0 < r) :
    InjOn ((↑) : E → E ⧸ (⊥ : AddSubgroup E)) (ball 0 r) := by
  apply (ball_injective _ hr).mpr; simp
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (L : AddSubgroup E) {r : ℝ}
    (hr : 0 < r) (v : E) (hv : v ∈ L) (ne : v ≠ 0) (short : ‖v‖ < 2 * r) :
    ¬ InjOn ((↑) : E → E ⧸ L) (ball 0 r) :=
  fun hi => short.not_ge ((ball_injective L hr).mp hi _ hv ne)
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (L : AddSubgroup E) {r : ℝ}
    (hr : 0 < r) (hi : InjOn ((↑) : E → E ⧸ L) (ball 0 r)) {v : E} (hv : v ∈ L) (ne : v ≠ 0)
    (gap : ‖v‖ < 3 * r) : ¬ preserves (· + ·) (· + ·) (quotient_chart L _ isOpen_ball hi).symm :=
  fun h => gap.not_ge ((ball_inverse L hr hi).mp h v hv ne)

-- Use source and target neighborhoods that need not be open in the original data.
example {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] {U : Set G} {V : Set H} (hu : U ∈ 𝓝 1) (hv : V ∈ 𝓝 1)
    (e : U ≃ₜ V) (h : preserves (· * ·) (· * ·) e) (D : Set G) (hd : D ∈ 𝓝 1) :
    ∃ W : Set G, IsOpen W ∧ 1 ∈ W ∧ W ⊆ D ∧ ∃ Z : Set H, IsOpen Z ∧ 1 ∈ Z ∧
      ∃ f : W ≃ₜ Z, preserves (· * ·) (· * ·) f ∧ preserves (· * ·) (· * ·) f.symm := by
  obtain ⟨W, ow, id, sub, _, Z, nz, oz, _, f, _, hf, inv⟩ := shrink hu hv e h hd
  exact ⟨W, ow, id, sub, Z, oz, mem_of_mem_nhds nz, f, hf, inv⟩

-- The third-period window does not enforce equality of sums lying outside it.
example : let x : ℝ := 1 / 4; let y : ℝ := -(1 / 4)
    x ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3) ∧ y ∈ Ioo (-(1 / 3 : ℝ)) (1 / 3) ∧
    phase 1 x * phase 1 x = phase 1 y * phase 1 y ∧ x + x ≠ y + y := by
  intro x y; refine ⟨by constructor <;> norm_num [x], by constructor <;> norm_num [y], ?_,
    by norm_num [x, y]⟩
  rw [← phase_add, ← phase_add]; apply congrArg AddCircle.toCircle
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by
    norm_num [x, y]⟩)
example : ∃ W ∈ 𝓝 (1 : Circle), IsOpen W ∧ W ⊆ closedBall 1 (1 / 7 : ℝ) ∧
    ∃ Z ∈ 𝓝 (1 : Circle), IsOpen Z ∧ ∃ f : W ≃ₜ Z, preserves (· * ·) (· * ·) f.symm := by
  let U := closedBall (1 : Circle) (1 / 2 : ℝ)
  have hu : U ∈ 𝓝 (1 : Circle) := closedBall_mem_nhds _ (by norm_num)
  have law : preserves (· * ·) (· * ·) (Homeomorph.refl U) := fun _ _ _ e => e
  obtain ⟨W, ow, id, sub, _, Z, nz, oz, _, f, _, _, inv⟩ :=
    shrink hu hu (Homeomorph.refl U) law (closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 7))
  exact ⟨W, ow.mem_nhds id, ow, sub, Z, nz, oz, f, inv⟩

end LocalGroupChartTest
