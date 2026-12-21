/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.LocalGroupChart.Quotient
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic

/-!
# Sharp ball radii for injectivity and the inverse law
-/

public noncomputable section
open Set Metric Function Topology
open scoped Pointwise
namespace Topology.LocalGroupChart

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (L : AddSubgroup E) {r : ℝ}

omit [NormedSpace ℝ E] in
private lemma period_free (s : ℝ) : ball 0 s ∩ (L : Set E) ⊆ {0} ↔
    ∀ v ∈ L, v ≠ 0 → s ≤ ‖v‖ := by
  constructor
  · intro h v hv ne; by_contra! bad; exact ne (h ⟨mem_ball_zero_iff.mpr bad, hv⟩)
  · intro h v hv; by_contra ne; exact (mem_ball_zero_iff.mp hv.1).not_ge (h v hv.2 ne)

/-- **Injectivity on an open ball excludes periods shorter than twice its radius.**
The projection of a real seminormed space modulo an additive subgroup is injective on the
open ball of radius $r>0$ about zero if and only if every nonzero period has seminorm at least
$2r$. A period of seminorm exactly $2r$ does not obstruct injectivity.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problems 28.19x–20x, printed
p. 154. -/
theorem ball_injective (hr : 0 < r) : InjOn ((↑) : E → E ⧸ L) (ball 0 r) ↔
    ∀ v ∈ L, v ≠ 0 → 2 * r ≤ ‖v‖ := by
  rw [inj_iff, ball_sub_ball hr hr, sub_zero, ← two_mul, period_free]

/-- **The inverse law on an open quotient ball excludes periods shorter than three radii.**
Suppose the projection of a real seminormed space modulo an additive subgroup is injective on
the open ball of radius $r>0$ about zero. The inverse of the resulting quotient chart preserves
all sums formed within its image if and only if each nonzero period has seminorm at least $3r$.
Equality is allowed for this open ball.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problems 28.19x–20x, printed
p. 154. -/
theorem ball_inverse (hr : 0 < r) (hi : InjOn ((↑) : E → E ⧸ L) (ball 0 r)) :
    preserves (· + ·) (· + ·) (quotient_chart L (ball 0 r) isOpen_ball hi).symm ↔
      ∀ v ∈ L, v ≠ 0 → 3 * r ≤ ‖v‖ := by
  rw [(window_laws L _ _ (quotient_read L _ isOpen_ball hi)).2.1, ball_add_ball hr hr, zero_add,
    ball_sub_ball (add_pos hr hr) hr, sub_zero, show r + r + r = 3 * r by ring, period_free]

/-- **When a ball gives a two-sided chart into the quotient.** For a subgroup $L$ of a real
seminormed space $E$ and $r>0$, there is a homeomorphism from the open ball of radius $r$ about
$0$ onto a subset of $E/L$, sending each point to its class, whose inverse preserves addition,
exactly when every nonzero $v\in L$ has $\|v\|\ge3r$. -/
lemma chart_exists (hr : 0 < r) :
    (∃ V : Set (E ⧸ L), ∃ e : ball (0 : E) r ≃ₜ V,
      (∀ x : ball (0 : E) r, (e x).val = (x.val : E ⧸ L)) ∧ preserves (· + ·) (· + ·) e.symm) ↔
      ∀ v ∈ L, v ≠ 0 → 3 * r ≤ ‖v‖ := by
  constructor
  · rintro ⟨V, e, read, inv⟩; have h := ((window_laws L _ e read).2.1.mp inv)
    rwa [ball_add_ball hr hr, zero_add, ball_sub_ball (add_pos hr hr) hr, sub_zero,
      show r + r + r = 3 * r by ring, period_free] at h
  · intro h
    have hi := (ball_injective L hr).mpr (fun v hv ne =>
      (by linarith : 2 * r ≤ 3 * r).trans (h v hv ne))
    exact ⟨_, quotient_chart L _ isOpen_ball hi, quotient_read L _ isOpen_ball hi,
      (ball_inverse L hr hi).mpr h⟩

end Topology.LocalGroupChart
