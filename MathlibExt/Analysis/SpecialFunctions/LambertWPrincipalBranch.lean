/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LambertWFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The principal real branch of the Lambert W function

The Lambert map `h(y) = y e^y` (`lambertMap`) is strictly increasing on `[-1, ∞)` and maps it
onto `[-e⁻¹, ∞)`. Its inverse there is the principal real branch `W₀` of the Lambert W function
(`lambertW`): for `x ≥ -e⁻¹`, `W₀(x)` is the unique real `y ≥ -1` with `y e^y = x`. With Lean's
convention, `lambertW x = -1` for `x < -e⁻¹`, where `y e^y = x` has no real solution.

## Main results

* `lambertMap_strictMonoOn_Ici`, `neg_exp_neg_one_le_lambertMap`: `y ↦ y e^y` is strictly
  increasing on `[-1, ∞)` and bounded below by `-e⁻¹ = h(-1)` on all of `ℝ`.
* `exists_lambertMap_eq`: every `x ≥ -e⁻¹` equals `y e^y` for some `y ≥ -1`, including the
  endpoint `x = -e⁻¹` excluded from `existsUnique_lambertMap_preimage`.
* `lambertW_mul_exp`, `lambertW_mul_exp_self`, `lambertW_eq_iff`: for `x ≥ -e⁻¹` and `y ≥ -1`,
  `W₀(x) e^{W₀(x)} = x`, `W₀(y e^y) = y`, and `W₀(x) = y ↔ y e^y = x`.
* `lambertW_zero`, `lambertW_neg_exp_neg_one`: `W₀(0) = 0` and `W₀(-e⁻¹) = -1`.
* `lambertW_strictMonoOn`, `continuousOn_lambertW`: `W₀` is strictly increasing and continuous
  on `[-e⁻¹, ∞)`.
* `neg_one_lt_lambertW`, `lambertW_nonpos`: `W₀(x) > -1` for `x > -e⁻¹`, and `W₀(x) ≤ 0` for
  `x ≤ 0`.

## References

* R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
  function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1, eq. (1.5) and
  Figure 1 (the defining equation `W(z) e^{W(z)} = z` and the two real branches, the principal
  branch `W₀ ≥ -1` being defined on `[-e⁻¹, ∞)`).
-/

namespace MetaMathlibExt

@[expose] public section

open Real Set Filter
open scoped Topology

open scoped Classical in
/-- **Principal real branch of the Lambert W function.** If some real `y ≥ -1` satisfies
`lambertMap y = x`, that is `y e^y = x`, then `lambertW x` is such a `y`, chosen by
`Classical.choose`; otherwise `lambertW x = -1`. Since `y ↦ y e^y` is strictly increasing on
`[-1, ∞)` (`lambertMap_strictMonoOn_Ici`), the chosen `y` is unique, and such a `y` exists exactly
when `x ≥ -e⁻¹` (`exists_lambertMap_eq`, `neg_exp_neg_one_le_lambertMap`).

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the
Lambert W function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and
Figure 1 (the principal branch `W₀(x) ≥ -1` of the real equation `W(x) e^{W(x)} = x`). -/
noncomputable def lambertW (x : ℝ) : ℝ :=
  if h : ∃ y, -1 ≤ y ∧ lambertMap y = x then h.choose else -1

private theorem hasDerivAt_lambertMap (y : ℝ) :
    HasDerivAt lambertMap (Real.exp y * (1 + y)) y := by
  have h := (hasDerivAt_id y).mul (Real.hasDerivAt_exp y)
  change HasDerivAt lambertMap (1 * Real.exp y + y * Real.exp y) y at h
  rwa [show 1 * Real.exp y + y * Real.exp y = Real.exp y * (1 + y) by ring] at h

private theorem continuous_lambertMap : Continuous lambertMap :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_lambertMap y).continuousAt

/-- **The Lambert map increases on `[-1, ∞)`.** The function `y ↦ y e^y` is strictly increasing
on `[-1, ∞)`, since its derivative `e^y (1 + y)` is positive for `y > -1`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem lambertMap_strictMonoOn_Ici : StrictMonoOn lambertMap (Ici (-1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) continuous_lambertMap.continuousOn ?_
  intro y hy
  rw [interior_Ici] at hy
  rw [(hasDerivAt_lambertMap y).deriv]
  exact mul_pos (Real.exp_pos y) (by linarith [show -1 < y from hy])

/-- **Value of the Lambert map at `-1`.** `h(-1) = -e⁻¹`, written `-1 · e^{-1} = -e^{-1}`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the
Lambert W function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and
Figure 1 (the branch point `-e⁻¹`). -/
theorem lambertMap_neg_one : lambertMap (-1) = -Real.exp (-1) := by
  rw [lambertMap_apply]
  ring

/-- **Lower bound of the Lambert map.** For every real `y`, `y e^y ≥ -e⁻¹`; equivalently
`-y ≤ e^{-y-1}`, an instance of `x + 1 ≤ e^x`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the
Lambert W function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and
Figure 1 (the real equation has no solution below `-e⁻¹`). -/
theorem neg_exp_neg_one_le_lambertMap (y : ℝ) : -Real.exp (-1) ≤ lambertMap y := by
  rw [lambertMap_apply]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y - 1)) (Real.exp_pos y).le
  rw [← Real.exp_add, show -y - 1 + y = -1 by ring] at h
  linarith [show (-y - 1 + 1) * Real.exp y = -(y * Real.exp y) by ring]

/-- **Preimages of the Lambert map on the principal branch.** Every real `x ≥ -e⁻¹` equals
`y e^y` for some real `y ≥ -1`; the endpoint `x = -e⁻¹` is attained at `y = -1`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem exists_lambertMap_eq {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    ∃ y, -1 ≤ y ∧ lambertMap y = x := by
  have hle : (-1 : ℝ) ≤ max x 0 := le_trans (by norm_num) (le_max_right x 0)
  have hhi : x ≤ lambertMap (max x 0) := by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, lambertMap_apply, zero_mul]
      exact h
    · rw [max_eq_left h, lambertMap_apply]
      exact le_mul_of_one_le_right h (Real.one_le_exp h)
  obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc hle continuous_lambertMap.continuousOn
    ⟨by rw [lambertMap_neg_one]; exact hx, hhi⟩
  exact ⟨y, hy.1, hyx⟩

/-- **Defining property of `W₀`.** For `x ≥ -e⁻¹`, `lambertW x ≥ -1` and
`lambertMap (lambertW x) = x`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the
Lambert W function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1,
eq. (1.5) and Figure 1. -/
theorem lambertW_spec {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    -1 ≤ lambertW x ∧ lambertMap (lambertW x) = x := by
  have h := exists_lambertMap_eq hx
  unfold lambertW
  split_ifs
  exact h.choose_spec

/-- **`W₀` is at least `-1`.** For every real `x`, `lambertW x ≥ -1` (with equality for
`x < -e⁻¹` by Lean's convention).

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem neg_one_le_lambertW (x : ℝ) : -1 ≤ lambertW x := by
  unfold lambertW
  split_ifs with h
  · exact h.choose_spec.1
  · exact le_rfl

/-- **The Lambert equation for `W₀`.** For `x ≥ -e⁻¹`, `W₀(x) e^{W₀(x)} = x`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the
Lambert W function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1,
eq. (1.5). -/
theorem lambertW_mul_exp {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    lambertW x * Real.exp (lambertW x) = x := by
  rw [← lambertMap_apply]
  exact (lambertW_spec hx).2

/-- **`W₀` inverts the Lambert map on `[-1, ∞)`.** For `y ≥ -1`, `lambertW (lambertMap y) = y`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem lambertW_lambertMap {y : ℝ} (hy : -1 ≤ y) : lambertW (lambertMap y) = y := by
  have hx := neg_exp_neg_one_le_lambertMap y
  exact lambertMap_strictMonoOn_Ici.injOn (lambertW_spec hx).1 hy (lambertW_spec hx).2

/-- **`W₀(y e^y) = y` on the principal branch.** For every real `y ≥ -1`,
`lambertW (y e^y) = y`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem lambertW_mul_exp_self {y : ℝ} (hy : -1 ≤ y) : lambertW (y * Real.exp y) = y := by
  rw [← lambertMap_apply]
  exact lambertW_lambertMap hy

/-- **Characterization of `W₀`.** For `x ≥ -e⁻¹` and `y ≥ -1`, `lambertW x = y` if and only if
`y e^y = x`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem lambertW_eq_iff {x y : ℝ} (hx : -Real.exp (-1) ≤ x) (hy : -1 ≤ y) :
    lambertW x = y ↔ y * Real.exp y = x := by
  constructor
  · rintro rfl
    exact lambertW_mul_exp hx
  · rintro rfl
    exact lambertW_mul_exp_self hy

/-- **Lean's value of `W₀` below the branch point.** For `x < -e⁻¹`, no real `y` satisfies
`y e^y = x`, and `lambertW x = -1`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the
Lambert W function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1
(the real branches are defined on `[-e⁻¹, ∞)`). -/
theorem lambertW_of_lt {x : ℝ} (hx : x < -Real.exp (-1)) : lambertW x = -1 := by
  unfold lambertW
  split_ifs with h
  · obtain ⟨y, -, hy⟩ := h
    exact absurd (hy ▸ neg_exp_neg_one_le_lambertMap y) (not_le.2 hx)
  · rfl

/-- **`W₀(0) = 0`.** The principal branch vanishes at `0`, since `0 · e^0 = 0`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem lambertW_zero : lambertW 0 = 0 := by
  simpa using lambertW_mul_exp_self (y := 0) (by norm_num)

/-- **`W₀` at the branch point.** `W₀(-e⁻¹) = -1`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem lambertW_neg_exp_neg_one : lambertW (-Real.exp (-1)) = -1 := by
  have h := lambertW_mul_exp_self (y := -1) le_rfl
  rwa [neg_one_mul] at h

/-- **`W₀` increases.** `lambertW` is strictly increasing on `[-e⁻¹, ∞)`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem lambertW_strictMonoOn : StrictMonoOn lambertW (Ici (-Real.exp (-1))) := by
  intro a ha b hb hab
  by_contra h
  have h' := lambertMap_strictMonoOn_Ici.monotoneOn (lambertW_spec hb).1 (lambertW_spec ha).1
    (not_lt.1 h)
  rw [(lambertW_spec ha).2, (lambertW_spec hb).2] at h'
  linarith

/-- **`W₀` exceeds `-1` above the branch point.** For `x > -e⁻¹`, `lambertW x > -1`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem neg_one_lt_lambertW {x : ℝ} (hx : -Real.exp (-1) < x) : -1 < lambertW x := by
  have h := lambertW_strictMonoOn (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx
  rwa [lambertW_neg_exp_neg_one] at h

/-- **`W₀` is nonpositive on nonpositive arguments.** For every real `x ≤ 0`, `lambertW x ≤ 0`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem lambertW_nonpos {x : ℝ} (hx : x ≤ 0) : lambertW x ≤ 0 := by
  rcases lt_or_ge x (-Real.exp (-1)) with h | h
  · rw [lambertW_of_lt h]
    norm_num
  · rw [← lambertW_zero]
    exact lambertW_strictMonoOn.monotoneOn h
      (mem_Ici.2 (neg_nonpos.2 (Real.exp_pos _).le)) hx

/-- **Continuity of `W₀`.** `lambertW` is continuous on `[-e⁻¹, ∞)`: it is strictly increasing
there and maps every neighbourhood within `[-e⁻¹, ∞)` onto a neighbourhood within `[-1, ∞)`.

Source: R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey and D. E. Knuth, *On the Lambert W
function*, Advances in Computational Mathematics 5 (1996), 329–359, Section 1 and Figure 1. -/
theorem continuousOn_lambertW : ContinuousOn lambertW (Ici (-Real.exp (-1))) := by
  intro a ha
  have ha' : -Real.exp (-1) ≤ a := ha
  have hW := lambertW_strictMonoOn
  have hright : ContinuousWithinAt lambertW (Ici a) a := by
    refine hW.continuousWithinAt_right_of_surjOn
      (mem_of_superset self_mem_nhdsWithin (Ici_subset_Ici.2 ha')) ?_
    intro b hb
    have hb1 : -1 ≤ b := (neg_one_le_lambertW a).trans (le_of_lt hb)
    exact ⟨lambertMap b, neg_exp_neg_one_le_lambertMap b, lambertW_lambertMap hb1⟩
  rcases eq_or_lt_of_le ha' with h | h
  · subst h
    exact hright
  · have hlt : -1 < lambertW a := neg_one_lt_lambertW h
    have hsub : Icc (-1) (lambertW a) ⊆ lambertW '' Icc (-Real.exp (-1)) a := by
      intro y hy
      refine ⟨lambertMap y, ⟨neg_exp_neg_one_le_lambertMap y, ?_⟩, lambertW_lambertMap hy.1⟩
      have hm := lambertMap_strictMonoOn_Ici.monotoneOn hy.1 (lambertW_spec ha').1 hy.2
      rwa [(lambertW_spec ha').2] at hm
    have hleft : ContinuousWithinAt lambertW (Iic a) a :=
      (hW.mono Icc_subset_Ici_self).continuousWithinAt_left_of_image_mem_nhdsWithin
        (Icc_mem_nhdsLE h) (mem_of_superset (Icc_mem_nhdsLE hlt) hsub)
    exact (continuousAt_iff_continuous_left_right.2 ⟨hleft, hright⟩).continuousWithinAt

end

end MetaMathlibExt
