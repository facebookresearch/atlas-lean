/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.LocalGroupChart.Balls
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

/-!
# Asymmetric interval windows modulo a period
-/

public noncomputable section
open Set Metric Function Topology
open scoped Pointwise
namespace Topology.LocalGroupChart

private lemma period_interval {T l u : ℝ} (hT : 0 < T) (hl : 0 < l) (hu : 0 < u) :
    Ioo (-l) u ∩ (AddSubgroup.zmultiples T : Set ℝ) ⊆ {0} ↔ l ≤ T ∧ u ≤ T := by
  constructor
  · intro free; constructor
    · by_contra! e
      have h := free (show -T ∈ Ioo (-l) u ∩ (AddSubgroup.zmultiples T : Set ℝ) from
        ⟨⟨by linarith, by linarith⟩,
          (AddSubgroup.zmultiples T).neg_mem (AddSubgroup.mem_zmultiples _)⟩)
      exact (neg_ne_zero.mpr hT.ne') h
    · by_contra! e; exact hT.ne' (free ⟨⟨by linarith, e⟩, AddSubgroup.mem_zmultiples _⟩)
  · rintro ⟨lT, uT⟩ v ⟨⟨lv, vu⟩, hv⟩; obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    by_cases h : n = 0
    · simp [h]
    · simp only [zsmul_eq_mul] at lv vu
      rcases lt_or_gt_of_ne h with neg | pos
      · have k : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        nlinarith [mul_le_mul_of_nonneg_right k hT.le]
      · have k : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith [mul_le_mul_of_nonneg_right k hT.le]

private lemma windows {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    let W := Ioo (-l) u
    W - W = Ioo (-(l + u)) (l + u) ∧ W + W - W = Ioo (-(2 * l + u)) (l + 2 * u) := by
  intro W
  let c := (-l + u) / 2; let d := (u + l) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have eq : W = ball c d := by dsimp [W, c, d]; rw [Real.Ioo_eq_ball]; congr 2; ring
  rw [eq, ball_add_ball hd hd, ball_sub_ball (add_pos hd hd) hd, ball_sub_ball hd hd]
  simp only [Real.ball_eq_Ioo, c, d]; constructor <;> congr 1 <;> ring

/-- **An open interval chart modulo a positive period has two independent inverse-law bounds.**
For positive $l,u,T$ put $U=(-l,u)$. Projection to the additive circle of period $T$ is
injective on $U$ exactly when $l+u\le T$. The triple difference set $U+U-U$ contains no
nonzero period exactly when both $2l+u\le T$ and $l+2u\le T$. In particular each endpoint
bound includes equality for the open interval.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problems 28.19x–20x, printed
p. 154. -/
theorem interval_tests {T l u : ℝ} (hT : 0 < T) (hl : 0 < l) (hu : 0 < u) :
    let W := Ioo (-l) u
    (InjOn ((↑) : ℝ → AddCircle T) W ↔ l + u ≤ T) ∧
    ((W + W - W) ∩ (AddSubgroup.zmultiples T : Set ℝ) ⊆ {0} ↔ 2 * l + u ≤ T ∧ l + 2 * u ≤ T) := by
  intro W; obtain ⟨pair, triple⟩ := windows hl hu
  rw [inj_iff (AddSubgroup.zmultiples T), pair, triple,
    period_interval hT (add_pos hl hu) (add_pos hl hu),
    period_interval hT (by positivity) (by positivity)]
  simp

end Topology.LocalGroupChart
