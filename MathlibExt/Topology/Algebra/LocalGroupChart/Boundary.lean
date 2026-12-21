/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.LocalGroupChart.Arc
import Mathlib.Tactic

/-!
# Extremal charts and the first wrap witness
-/

public noncomputable section
open Set Function Topology
namespace Topology.LocalGroupChart

/-- **The circle phase has half-period injectivity radius and third-period inverse-law radius.**
On the centered open real interval of positive radius $r$, the period-$T$ phase is injective
exactly when $r\le T/2$. Whenever it is a chart there, its inverse respects all products
formed inside the image exactly when $r\le T/3$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problem 28.19x, printed
p. 154. -/
theorem centered_radii {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    (InjOn (phase T) (Ioo (-r) r) ↔ r ≤ T / 2) ∧
    ∀ hi : r + r ≤ T, preserves (· * ·) (· + ·) (circle_chart hT hr hr hi).symm ↔ r ≤ T / 3 := by
  constructor
  · have inj : InjOn (phase T) (Ioo (-r) r) ↔ InjOn ((↑) : ℝ → AddCircle T) (Ioo (-r) r) := by
      exact ⟨fun h x hx y hy eq => h hx hy (congrArg AddCircle.toCircle eq),
        fun h x hx y hy eq => h hx hy (AddCircle.injective_toCircle hT.ne' eq)⟩
    rw [inj, (interval_tests hT hr hr).1]; constructor <;> intro h <;> linarith
  · intro hi; rw [(circle_laws hT hr hr hi).2]; constructor
    · rintro ⟨h, _⟩; linarith
    · intro h; constructor <;> linarith

/-- **Only the symmetric third-period interval attains the largest two-sided chart width.**
Among identity intervals $(-l,u)$ on which the period-$T$ phase chart respects both partial
operations, the width is at most $2T/3$. A chart with that width has both laws exactly when
$l=u=T/3$. In particular the symmetric open interval attains the bound.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problem 28.19x, printed
p. 154. -/
theorem maximal_width {T l u : ℝ} (hT : 0 < T) (hl : 0 < l) (hu : 0 < u) (hi : l + u ≤ T) :
    let e := circle_chart hT hl hu hi
    (preserves (· * ·) (· + ·) e.symm → l + u ≤ 2 * T / 3) ∧
    (preserves (· * ·) (· + ·) e.symm ∧ l + u = 2 * T / 3 ↔ l = T / 3 ∧ u = T / 3) := by
  intro e; constructor
  · intro h; obtain ⟨a, b⟩ := (circle_laws hT hl hu hi).2.mp h; linarith
  · rw [(circle_laws hT hl hu hi).2]; constructor
    · rintro ⟨⟨a, b⟩, eq⟩; constructor <;> linarith
    · rintro ⟨a, b⟩; constructor
      · constructor <;> linarith
      · linarith

/-- **One third of a period gives an explicit witness to failure of the inverse law.**
In a centered interval of radius strictly larger than $T/3$ and at most $T/2$, the phase
product of two copies of $T/3$ is the phase of $-T/3$. Its inverse chart coordinate is
therefore $-T/3$, not the sum $2T/3$ of the two original coordinates.

Source: Derived here as an explicit witness for the example posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problem 28.19x, printed
p. 154. -/
theorem first_wrap {T r : ℝ} (hT : 0 < T) (lo : T / 3 < r) (hi : r + r ≤ T) :
    let hr : 0 < r := (by linarith)
    let e := circle_chart hT hr hr hi
    let x : Ioo (-r) r := ⟨T / 3, by constructor <;> linarith⟩
    let z : Ioo (-r) r := ⟨-(T / 3), by constructor <;> linarith⟩
    ∃ p : phase T '' Ioo (-r) r, p.val = (e x).val * (e x).val ∧ (e.symm p).val = z.val ∧
      (e.symm p).val ≠ x.val + x.val := by
  intro hr e x z; refine ⟨e z, ?_, by rw [e.symm_apply_apply], ?_⟩
  · have per : ((T / 3 + T / 3 : ℝ) : AddCircle T) = ((-(T / 3) : ℝ) : AddCircle T) := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr; rw [show T / 3 + T / 3- -(T / 3) = T by ring]
      exact AddSubgroup.mem_zmultiples _
    simp only [e, circle_read, ← phase_add]; exact congrArg AddCircle.toCircle per.symm
  · rw [e.symm_apply_apply]; change -(T / 3) ≠ T / 3 + T / 3; linarith

end Topology.LocalGroupChart
