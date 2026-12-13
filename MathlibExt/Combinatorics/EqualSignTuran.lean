/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import all MathlibExt.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta
import all MathlibExt.Combinatorics.ContinuousTuranMonotonicity

/-!
# Continuous Turán growth for two horizontal segments

For the lower bound, take the four endpoints. For the upper bound, extend a planar
avoiding set to a cylinder. A copy of the two stacked plus signs would place one
whole arm at each of the two required heights.
-/

namespace MetaMathlibExt
namespace EqualSignTuran
open Set Filter

private abbrev sign (s c : ℝ) : Set (ℝ × ℝ) := Icc 0 s ×ˢ {c, 2 * c}

private theorem upper {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (fun n : ℝ => opx n (sign s c)) =O[atTop] (fun n : ℝ => n ^ (3 / 2 : ℝ)) := by
  have swap (n : ℝ) : opx n (sign s c) = opx n ({c, 2 * c} ×ˢ Icc 0 s) := by
    rw [← opx_image_swap n (sign s c), sign, image_swap_prod]
  simp_rw [swap]
  apply opx_grid_two_columns_isTheta.upper_of_cylinder_avoids hs hc
  rintro n S hfree ⟨f, hf, hmem⟩
  -- A horizontal arm in each plus sign gives the full two segments, not just their endpoints.
  let v (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.2, 0, p.1]
  have hv (p : ℝ × ℝ) (hp : p ∈ ({c, 2 * c} : Set ℝ) ×ˢ Icc 0 s) :
      v p ∈ opx_grid_two_columns_isTheta.stack s c := by
    refine ⟨?_, by simpa [v] using hs.le, Or.inr rfl, ?_⟩
    · change |p.2| ≤ s; simpa only [abs_of_nonneg hp.2.1] using hp.2.2
    · rcases hp.1 with e | e
      · exact ⟨1, by decide, by decide, by simpa [v] using e⟩
      · exact ⟨2, by decide, by decide, by simpa [v] using e⟩
  exact hfree ⟨f 2, f 0, fun p hp q hq hlt => hf 2 _ (hv p hp) _ (hv q hq) hlt,
    fun p hp q hq hlt => hf 0 _ (hv p hp) _ (hv q hq) hlt, fun p hp => (hmem _ (hv p hp)).1⟩

private theorem lower {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (fun n : ℝ => n ^ (3 / 2 : ℝ)) =O[atTop] (fun n : ℝ => opx n (sign s c)) := by
  classical
  let X : Finset ℝ := {0, s}
  let Y : Finset ℝ := {c, 2 * c}
  let G := (X : Set ℝ) ×ˢ (Y : Set ℝ)
  have hX : X.card = 2 := Finset.card_pair hs.ne
  have hY : Y.card = 2 := Finset.card_pair (by linarith)
  have corner : PointSetContainsPattern (sign s c) G := by
    refine ⟨id, id, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun p hp => ?_⟩
    obtain ⟨hx, hy⟩ := hp
    have hx' : p.1 = 0 ∨ p.1 = s := by simpa [X] using hx
    change p.1 ∈ Icc 0 s ∧ p.2 ∈ ({c, 2 * c} : Set ℝ)
    constructor
    · rcases hx' with e | e <;> simp [e, hs.le]
    · simpa [Y] using hy
  obtain ⟨C, hC, hbound⟩ := (opx_grid_two_columns_isTheta hX hY.ge).symm.isBigO.exists_pos
  refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (3 / 2 : ℝ) * C) ?_
  filter_upwards [tendsto_nat_floor_atTop.eventually hbound.bound,
    Filter.eventually_ge_atTop (2 : ℝ)] with n h hn
  let m := ⌊n⌋₊
  have hn0 : 0 ≤ n := by linarith
  have hm : n ≤ 2 * (m : ℝ) := by linarith [Nat.lt_floor_add_one n]
  have hpow := Real.rpow_le_rpow hn0 hm (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)] at hpow
  change ‖(m : ℝ) ^ (3 / 2 : ℝ)‖ ≤ C * ‖opx m G‖ at h
  have hlow : (m : ℝ) ^ (3 / 2 : ℝ) ≤ C * opx m G := by
    simpa only [Real.norm_of_nonneg (opx_nonneg ..), Real.norm_of_nonneg (by positivity :
      0 ≤ (m : ℝ) ^ (3 / 2 : ℝ))] using h
  have hg := (opx_mono_left G (Nat.floor_le hn0)).trans (opx_mono_of_containsPattern n corner)
  rw [Real.norm_of_nonneg (opx_nonneg ..), Real.norm_of_nonneg (by positivity), mul_assoc]
  exact hpow.trans (mul_le_mul_of_nonneg_left
    (hlow.trans (mul_le_mul_of_nonneg_left hg hC.le)) (by positivity))

end EqualSignTuran

/-- **Continuous Turán number of the equal-sign pattern.** Let $s > 0$ and $c > 0$ be real numbers
and let $P_{s,2,c} = [0, s] \times \{c, 2c\}$ be the equal-sign pattern, two horizontal segments of
length $s$ at heights $c$ and $2c$. Then, as the real number $n$ tends to infinity with $s$ and
$c$ fixed, $\operatorname{opx}(n, P_{s,2,c}) = \Theta(s^{1/2} n^{3/2})$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 4.7
(`integers-2024-A1-thm-4-7`); `P_{s,t,c}` as defined before it. -/
public theorem opx_equal_sign_isTheta {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (fun n : ℝ => opx n (Set.Icc 0 s ×ˢ {c, 2 * c})) =Θ[Filter.atTop]
      (fun n : ℝ => s ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ)) := by
  exact Asymptotics.IsTheta.const_mul_right (Real.rpow_pos_of_pos hs _).ne'
    ⟨EqualSignTuran.upper hs hc, EqualSignTuran.lower hs hc⟩

end MetaMathlibExt
