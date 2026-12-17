/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The extremal weighted complete graphs

The weight vector `profile s u v = (u, …, u, v)` on `Fin (s + 1)`, with `s` entries `u` and last
entry `v`. With `0 < v ≤ u` and `s u + v = 1`, the weighted complete graph with these weights is
the complete `(s + 1)`-partite graphon whose `s` largest parts have size `u`, and its triangle
density is Razborov's function `h` of its edge density (`triangleDensity_profile_eq`). Every edge
density in `[0, 1)` is attained by such a profile (`exists_profile`).

We also record that `h` is nonnegative and has no downward jump from the left on `(-∞, 1]`
(`razborovTriangleDensity_lowerSemicontinuous_left`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

/-- **The extremal weights** `(u, …, u, v)` on `Fin (s + 1)`: `s` entries `u`, last entry `v`. -/
noncomputable def profile (s : ℕ) (u v : ℝ) : Fin (s + 1) → ℝ :=
  fun i => if i = Fin.last s then v else u

/-- A sum over the profile weights: `∑ i, f (profile s u v i) = s f(u) + f(v)`. -/
theorem sum_profile (s : ℕ) (u v : ℝ) (f : ℝ → ℝ) :
    ∑ i, f (profile s u v i) = s * f u + f v := by
  rw [Fin.sum_univ_castSucc]
  simp [profile, Fin.castSucc_ne_last]

/-- The profile weights sum to `s u + v`. -/
theorem sum_profile_id (s : ℕ) (u v : ℝ) : ∑ i, profile s u v i = s * u + v :=
  sum_profile s u v fun y => y

private theorem sum_profile_self {s : ℕ} {u v : ℝ} (hsum : (s : ℝ) * u + v = 1) :
    ∑ i, profile s u v i = 1 :=
  (sum_profile s u v fun y => y).trans hsum

private theorem edgeDensity_profile {s : ℕ} {u v : ℝ} (hsum : (s : ℝ) * u + v = 1) :
    edgeDensity ((⊤ : SimpleGraph (Fin _)).adjMatrix ℝ) (profile s u v) =
      1 - (s * u ^ 2 + v ^ 2) := by
  rw [edgeDensity_adjMatrix_top (sum_profile_self hsum)]
  rw [sum_profile s u v fun y => y ^ 2]

/-- The weights `(u, …, u, v)` with `u, v ≥ 0` and `s u + v = 1` form a probability vector. -/
theorem isProbVec_profile {s : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsum : (s : ℝ) * u + v = 1) : IsProbVec (profile s u v) := by
  refine ⟨fun i => ?_, sum_profile_self hsum⟩
  unfold profile
  split_ifs
  exacts [hv, hu]

private theorem cast_choose_three (t : ℕ) : (t.choose 3 : ℝ) = t * (t - 1) * (t - 2) / 6 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.choose_succ_succ' t 2, Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast
    ring

/-- Razborov's part size `c` for `t` large parts at edge density `a`. -/
private noncomputable def razC (t : ℕ) (a : ℝ) : ℝ :=
  (t + Real.sqrt (t * (t - a * (t + 1)))) / (t * (t + 1))

/-- Razborov's formula for `h` on the piece with `t` large parts. -/
private noncomputable def razF (t : ℕ) (a : ℝ) : ℝ :=
  6 * ((t.choose 3 : ℝ) * razC t a ^ 3 + (t.choose 2 : ℝ) * razC t a ^ 2 * (1 - t * razC t a))

private theorem razborov_eq_razF {a : ℝ} (h1 : 1 / 2 < a) (h2 : a < 1) :
    razborovTriangleDensity a = razF (⌈1 / (1 - a)⌉₊ - 1) a := by
  unfold razborovTriangleDensity
  rw [ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2)]
  rfl

private theorem ceil_piece {a : ℝ} (h1 : 1 / 2 < a) (h2 : a < 1) :
    2 ≤ ⌈1 / (1 - a)⌉₊ - 1 ∧ 1 - 1 / ((⌈1 / (1 - a)⌉₊ - 1 : ℕ) : ℝ) < a ∧
      a ≤ 1 - 1 / (((⌈1 / (1 - a)⌉₊ - 1 : ℕ) : ℝ) + 1) := by
  have h1a : 0 < 1 - a := by linarith
  have hx : 1 / (1 - a) * (1 - a) = 1 := by field_simp
  have hx2 : ((2 : ℕ) : ℝ) < 1 / (1 - a) := by
    rw [lt_div_iff₀ h1a]; push_cast; linarith
  have hc2 : 2 < ⌈1 / (1 - a)⌉₊ := Nat.lt_ceil.2 hx2
  have hle := Nat.le_ceil (1 / (1 - a))
  have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / (1 - a))
  have hcast : ((⌈1 / (1 - a)⌉₊ - 1 : ℕ) : ℝ) = (⌈1 / (1 - a)⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hcast]
    have hpos : (0 : ℝ) < (⌈1 / (1 - a)⌉₊ : ℝ) - 1 := by
      have : ((2 : ℕ) : ℝ) < (⌈1 / (1 - a)⌉₊ : ℝ) := by exact_mod_cast hc2
      push_cast at this; linarith
    rw [sub_lt_comm, lt_div_iff₀ hpos]
    nlinarith
  · rw [hcast, sub_add_cancel]
    have hpos : (0 : ℝ) < (⌈1 / (1 - a)⌉₊ : ℝ) := by
      have : ((2 : ℕ) : ℝ) < (⌈1 / (1 - a)⌉₊ : ℝ) := by exact_mod_cast hc2
      push_cast at this; linarith
    rw [le_sub_comm, div_le_iff₀ hpos]
    nlinarith

private theorem razborov_eq_of_piece {t : ℕ} (ht : 2 ≤ t) {a : ℝ} (h1 : 1 - 1 / (t : ℝ) < a)
    (h2 : a ≤ 1 - 1 / ((t : ℝ) + 1)) : razborovTriangleDensity a = razF t a := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hhalf : 1 / 2 < a := by
    have : 1 / (t : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ht'
    linarith
  have hlt1 : a < 1 := by
    have : 0 < 1 / ((t : ℝ) + 1) := by positivity
    linarith
  have h1a : 0 < 1 - a := by linarith
  have hceil : ⌈1 / (1 - a)⌉₊ = t + 1 := by
    rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
    push_cast
    constructor
    · rw [lt_div_iff₀ h1a]
      have := (sub_lt_comm.1 h1)
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    · rw [div_le_iff₀ h1a]
      have := (le_sub_comm.1 h2)
      rw [div_le_iff₀ (by positivity)] at this
      linarith
  rw [razborov_eq_razF hhalf hlt1, hceil, Nat.add_sub_cancel]

/-- The weighted complete graph with weights `(u, …, u, v)` (`s` entries `u`), where
`0 < v ≤ u` and `s u + v = 1`, has triangle density `h(e)`, where `e` is its edge density and `h`
is `razborovTriangleDensity`: it attains Razborov's bound. -/
theorem triangleDensity_profile_eq {s : ℕ} {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u)
    (hsum : (s : ℝ) * u + v = 1) :
    triangleDensity ((⊤ : SimpleGraph (Fin _)).adjMatrix ℝ) (profile s u v) =
      razborovTriangleDensity
        (edgeDensity ((⊤ : SimpleGraph (Fin _)).adjMatrix ℝ) (profile s u v)) := by
  rw [triangleDensity_adjMatrix_top (sum_profile_self hsum), edgeDensity_profile hsum,
    sum_profile s u v fun y => y ^ 2, sum_profile s u v fun y => y ^ 3]
  have hu : 0 < u := hv.trans_le hvu
  rcases Nat.lt_or_ge s 2 with hs | hs
  · interval_cases s
    · have hv1 : v = 1 := by simpa using hsum
      subst hv1
      rw [razborovTriangleDensity_of_le_half (by norm_num)]
      norm_num
    · push_cast at hsum ⊢
      have hv1 : v = 1 - u := by linarith
      subst hv1
      rw [razborovTriangleDensity_of_le_half (by nlinarith [sq_nonneg (2 * u - 1)])]
      ring
  set P := (s : ℝ) * u ^ 2 + v ^ 2 with hP
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsv : ((s : ℝ) + 1) * v ≤ 1 := by nlinarith
  have hlow : (s : ℝ) * ((s + 1) * P - 1) = (1 - (s + 1) * v) ^ 2 := by
    rw [hP]; linear_combination (↑s + 1) * (↑s * u + 1 - v) * hsum
  have hup : 1 - s * P = v * (2 - (s + 1) * v) := by
    rw [hP]; linear_combination -(↑s * u + 1 - v) * hsum
  have hP1 : 1 ≤ (s + 1) * P := by nlinarith [sq_nonneg (1 - (s + 1) * v)]
  have hP2 : s * P < 1 := by nlinarith
  rw [razborov_eq_of_piece hs (a := 1 - P)]
  · have hc : razC s (1 - P) = u := by
      unfold razC
      have hD : (s : ℝ) * (s - (1 - P) * (s + 1)) = (1 - (s + 1) * v) ^ 2 := by
        linear_combination hlow
      rw [hD, Real.sqrt_sq (by linarith)]
      field_simp
      linear_combination -(↑s + 1) * hsum
    unfold razF
    rw [hc, cast_choose_three, Nat.cast_choose_two, hP]
    have hv' : v = 1 - s * u := by linarith
    rw [hv']
    ring
  · have : P < 1 / (s : ℝ) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  · have : 1 / ((s : ℝ) + 1) ≤ P := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith

/-- Every `e ∈ [0, 1)` is the edge density of a weighted complete graph with weights
`(u, …, u, v)` (`s` entries `u`), where `0 < v ≤ u` and `s u + v = 1`. -/
theorem exists_profile {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    ∃ (s : ℕ) (u v : ℝ), 0 < v ∧ v ≤ u ∧ (s : ℝ) * u + v = 1 ∧
      edgeDensity ((⊤ : SimpleGraph (Fin _)).adjMatrix ℝ) (profile s u v) = e := by
  rcases he0.eq_or_lt with rfl | he0'
  · exact ⟨0, 1, 1, one_pos, le_rfl, by simp, by rw [edgeDensity_profile (by simp)]; simp⟩
  rcases le_or_gt e (1 / 2) with hle | hgt
  · set r := Real.sqrt (1 - 2 * e) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = 1 - 2 * e := Real.sq_sqrt (by linarith)
    have hr1 : r < 1 := by nlinarith
    have hsum : ((1 : ℕ) : ℝ) * ((1 + r) / 2) + (1 - r) / 2 = 1 := by push_cast; ring
    refine ⟨1, (1 + r) / 2, (1 - r) / 2, by linarith, by linarith, hsum, ?_⟩
    rw [edgeDensity_profile hsum]
    push_cast
    linear_combination (-1 / 2 : ℝ) * hr2
  obtain ⟨ht2, hlo, hhi⟩ := ceil_piece hgt he1
  set t := ⌈1 / (1 - e)⌉₊ - 1
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hD0 : 0 ≤ (t : ℝ) * (t - e * (t + 1)) := by
    have := le_sub_comm.1 hhi
    rw [div_le_iff₀ (by positivity)] at this
    apply mul_nonneg (by positivity)
    nlinarith
  have hD1 : (t : ℝ) * (t - e * (t + 1)) < 1 := by
    have := sub_lt_comm.1 hlo
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  set r := Real.sqrt ((t : ℝ) * (t - e * (t + 1))) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (t : ℝ) * (t - e * (t + 1)) := Real.sq_sqrt hD0
  have hr1 : r < 1 := by nlinarith
  have hc : razC t e = (t + r) / (t * (t + 1)) := rfl
  have hv : 1 - t * razC t e = (1 - r) / (t + 1) := by
    rw [hc]; field_simp; ring
  refine ⟨t, razC t e, 1 - t * razC t e, ?_, ?_, by ring, ?_⟩
  · rw [hv]; apply div_pos <;> linarith
  · rw [hv, hc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hr0 (sq_nonneg ((t : ℝ) + 1))]
  · rw [edgeDensity_profile (by ring), hv, hc]
    have hsq : (t : ℝ) * ((t + r) / (t * (t + 1))) ^ 2 + ((1 - r) / (t + 1)) ^ 2 =
        (t + r ^ 2) / (t * (t + 1)) := by
      field_simp; ring
    rw [hsq, hr2]
    field_simp
    ring

/-- Razborov's function is nonnegative. -/
theorem razborovTriangleDensity_nonneg (a : ℝ) : 0 ≤ razborovTriangleDensity a := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [razborovTriangleDensity_of_le_half (by linarith)]
  rcases lt_or_ge a 1 with ha1 | ha1
  · obtain ⟨s, u, v, hv, hvu, hsum, he⟩ := exists_profile ha ha1
    rw [← he, ← triangleDensity_profile_eq hv hvu hsum]
    exact triangleDensity_nonneg isFractionalGraph_adjMatrix_top
      (isProbVec_profile (hv.le.trans hvu) hv.le hsum)
  · unfold razborovTriangleDensity
    rw [ite_eq_right (by linarith), ite_eq_left ha1]
    norm_num

private theorem razborovTriangleDensity_lsc_left_of_lt_one {a : ℝ} (ha1 : a < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ b, a - δ < b → b ≤ a →
      razborovTriangleDensity a - ε < razborovTriangleDensity b := by
  rcases le_or_gt a (1 / 2) with ha | ha
  · refine ⟨1, one_pos, fun b _ _ => ?_⟩
    rw [razborovTriangleDensity_of_le_half ha]
    linarith [razborovTriangleDensity_nonneg b]
  obtain ⟨ht2, hlo, hhi⟩ := ceil_piece ha ha1
  set t := ⌈1 / (1 - a)⌉₊ - 1
  have hcont : Continuous (razF t) := by
    unfold razF razC
    fun_prop
  obtain ⟨δ, hδ, hδa⟩ := Metric.continuous_iff.mp hcont a ε hε
  refine ⟨min δ (a - (1 - 1 / t)), lt_min hδ (by linarith), fun b hb hba => ?_⟩
  have hb1 : a - δ < b := by linarith [min_le_left δ (a - (1 - 1 / t))]
  have hb2 : 1 - 1 / (t : ℝ) < b := by linarith [min_le_right δ (a - (1 - 1 / t))]
  rw [razborov_eq_of_piece ht2 hlo hhi, razborov_eq_of_piece ht2 hb2 (hba.trans hhi)]
  have := hδa b (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at this
  linarith [this.1]

/-- Razborov's function is lower semicontinuous from the left at every `a ≤ 1`: for every
`ε > 0` there is `δ > 0` with `h(a) - ε < h(b)` whenever `a - δ < b ≤ a`. -/
theorem razborovTriangleDensity_lowerSemicontinuous_left {a : ℝ} (ha1 : a ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ b, a - δ < b → b ≤ a →
      razborovTriangleDensity a - ε < razborovTriangleDensity b := by
  rcases ha1.lt_or_eq with ha1 | rfl
  · exact razborovTriangleDensity_lsc_left_of_lt_one ha1 hε
  · have h1 : razborovTriangleDensity 1 = 1 := by
      unfold razborovTriangleDensity
      norm_num
    set d : ℝ := min (1 / 2) (ε / 3) with hd
    have hd0 : 0 < d := by positivity
    have hd1 : d ≤ 1 / 2 := min_le_left _ _
    have hd2 : d ≤ ε / 3 := min_le_right _ _
    refine ⟨d, hd0, fun b hb hb1 => ?_⟩
    rw [h1]
    rcases hb1.lt_or_eq with hb1 | rfl
    · have hb0 : 0 ≤ b := by linarith
      obtain ⟨s, u, v, hv, hvu, hsum, hed⟩ := exists_profile hb0 hb1
      have hg := edgeDensity_mul_le_triangleDensity isFractionalGraph_adjMatrix_top
        (isProbVec_profile (hv.le.trans hvu) hv.le hsum)
      rw [triangleDensity_profile_eq hv hvu hsum, hed] at hg
      nlinarith [mul_pos (sub_pos.2 hb) (by linarith : (0 : ℝ) < 3 - 4 * d), sq_nonneg d,
        sq_nonneg (b - (1 - d))]
    · rw [h1]
      linarith

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
