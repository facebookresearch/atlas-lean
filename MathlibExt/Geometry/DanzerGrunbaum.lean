/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Danzer–Grünbaum bound for nonobtuse point sets

For every natural number `d`, a finite set of exactly `2 ^ d + 1` points of `ℝ^d` contains three
pairwise distinct points forming an angle strictly greater than `π / 2` at one of them. This
includes straight angles. Without such a triple, each pair of points bounds a slab containing the
convex hull. We pack disjoint scaled copies of a slight thickening of that hull, so that the
volume comparison works even when the original hull is not full-dimensional.

## References

* L. Danzer and B. Grünbaum, *Über zwei Probleme bezüglich konvexer Körper von P. Erdös und von
  V. L. Klee*, Mathematische Zeitschrift **79** (1962), 95–99, Sätze I a) and II a), p. 96;
  proofs pp. 97–98, especially Eq. (7). https://doi.org/10.1007/BF01193107
* T. F. Bloom, Erdős Problems, Problem 224: https://www.erdosproblems.com/224
* An earlier Lean formalization by GPT-5.2 Thinking, Codex and Coder-Osman uses the slab and
  volume argument with an affine-span reduction instead of thickening:
  https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos224.lean
-/

namespace MathlibExt.Geometry.ObtuseAngleAmongPointsErdosProblem224Wanted

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

section Packing

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

-- The two inequalities on the hull follow by taking the inverse image of a real interval.
private theorem projection_mem_slab {A : Finset E}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, 0 ≤ ⟪y - x, z - x⟫)
    {x y z : E} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ convexHull ℝ (A : Set E)) :
    ⟪y - x, x⟫ ≤ ⟪y - x, z⟫ ∧ ⟪y - x, z⟫ ≤ ⟪y - x, y⟫ := by
  refine convexHull_min (t := (innerₗ E (y - x)) ⁻¹' Icc ⟪y - x, x⟫ ⟪y - x, y⟫) ?_
    ((convex_Icc (𝕜 := ℝ) _ _).linear_preimage _) hz
  intro w hw
  change ⟪y - x, x⟫ ≤ ⟪y - x, w⟫ ∧ ⟪y - x, w⟫ ≤ ⟪y - x, y⟫
  constructor
  · simpa only [inner_sub_right, sub_nonneg] using h x hx y hy w hw
  · have hh := h y hy x hx w hw
    rw [show x - y = -(y - x) from (neg_sub y x).symm, inner_neg_left, inner_sub_right,
      neg_sub] at hh
    exact sub_nonneg.mp hh

-- Sufficiently small thickening preserves the gap between copies scaled by `r < 1 / 2`.
private theorem disjoint_thickened_copies {H : Set E} {r ε : ℝ} {x y : E}
    (hr : 0 ≤ r) (hr' : r < 1 / 2) (hε : 0 < ε) (hxy : x ≠ y)
    (hgap : 2 * ε < (1 - 2 * r) * ‖y - x‖)
    (hslab : ∀ z ∈ H, ⟪y - x, x⟫ ≤ ⟪y - x, z⟫ ∧ ⟪y - x, z⟫ ≤ ⟪y - x, y⟫) :
    Disjoint ((fun u => (1 - r) • x + r • u) '' (H + closedBall 0 ε))
      ((fun u => (1 - r) • y + r • u) '' (H + closedBall 0 ε)) := by
  rw [Set.disjoint_left]
  rintro p ⟨_, ⟨a, ha, e, he, rfl⟩, hpx⟩ ⟨_, ⟨b, hb, f, hf, rfl⟩, hpy⟩
  have hv : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hwidth : ⟪y - x, y⟫ - ⟪y - x, x⟫ = ‖y - x‖ ^ 2 := by
    rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  have hcentres : ⟪y - x, a⟫ - ⟪y - x, b⟫ ≤ ‖y - x‖ ^ 2 := by
    linarith only [(hslab a ha).2, (hslab b hb).1, hwidth]
  have hnorm : ‖e - f‖ ≤ 2 * ε := by
    have he' : ‖e‖ ≤ ε := by simpa [mem_closedBall_iff_norm] using he
    have hf' : ‖f‖ ≤ ε := by simpa [mem_closedBall_iff_norm] using hf
    exact (norm_sub_le e f).trans (by linarith)
  have herr : ⟪y - x, e⟫ - ⟪y - x, f⟫ ≤ ‖y - x‖ * (2 * ε) := by
    rw [← inner_sub_right]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm hv.le)
  have hproj := congrArg (fun q : E => ⟪y - x, q⟫) (hpx.trans hpy.symm)
  simp only [inner_add_right, real_inner_smul_right] at hproj
  have hbalance : (1 - r) * ‖y - x‖ ^ 2 =
      r * (⟪y - x, a⟫ - ⟪y - x, b⟫) + r * (⟪y - x, e⟫ - ⟪y - x, f⟫) := by
    rw [← hwidth]
    linarith only [hproj]
  have hscaledErr : r * (⟪y - x, e⟫ - ⟪y - x, f⟫) ≤ ‖y - x‖ * (2 * ε) :=
    (mul_le_mul_of_nonneg_left herr hr).trans (mul_le_of_le_one_left (by positivity) (by linarith))
  linarith only [hbalance, mul_le_mul_of_nonneg_left hcentres hr, hscaledErr,
    mul_lt_mul_of_pos_right hgap hv]

-- Choose one positive thickening radius that works for every distinct pair of centres.
private theorem exists_thickening_radius (A : Finset E) {r : ℝ} (hr : r < 1 / 2) :
    ∃ ε > 0, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 * ε < (1 - 2 * r) * ‖y - x‖ := by
  have hgaps : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ A, ∀ y ∈ A,
      x ≠ y → 2 * ε < (1 - 2 * r) * ‖y - x‖ := by
    refine A.eventually_all.mpr fun x _ => A.eventually_all.mpr fun y _ => ?_
    by_cases hxy : x = y
    · exact Filter.Eventually.of_forall fun _ h => (h hxy).elim
    · have hpos : 0 < (1 - 2 * r) * ‖y - x‖ / 2 :=
        div_pos (mul_pos (by linarith) (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))))
          (by norm_num)
      have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < (1 - 2 * r) * ‖y - x‖ / 2 :=
        mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hpos)
      exact hsmall.mono fun ε hε _ => by linarith
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (hpos.and hgaps).exists

private theorem card_mul_pow_le_one_of_nonobtuse (A : Finset E) (hA : A.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, 0 ≤ ⟪y - x, z - x⟫)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) : (A.card : ℝ) * r ^ d ≤ 1 := by
  classical
  obtain ⟨ε, hε, hgap⟩ := exists_thickening_radius A hr'
  let H := convexHull ℝ (A : Set E)
  let K := H + closedBall (0 : E) ε
  let copy (x : E) : Set E := (fun u => (1 - r) • x + r • u) '' K
  have hK : IsCompact K := A.finite_toSet.isCompact_convexHull ℝ |>.add (isCompact_closedBall _ _)
  have hsub (x : E) (hx : x ∈ A) : copy x ⊆ K := by
    rintro _ ⟨_, ⟨a, ha, e, he, rfl⟩, rfl⟩
    have hcentre : (1 - r) • x + r • a ∈ H :=
      (convex_convexHull ℝ (A : Set E)) (subset_convexHull ℝ _ hx) ha (by linarith) hr.le
        (sub_add_cancel 1 r)
    have hoffset : r • e ∈ closedBall (0 : E) ε := by
      have he' : ‖e‖ ≤ ε := by simpa [mem_closedBall_iff_norm] using he
      rw [mem_closedBall_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left he' hr.le).trans (mul_le_of_le_one_left hε.le (by linarith))
    refine ⟨_, hcentre, _, hoffset, ?_⟩
    change ((1 - r) • x + r • a) + r • e = (1 - r) • x + r • (a + e)
    rw [smul_add, add_assoc]
  have hpair : (A : Set E).PairwiseDisjoint copy := by
    intro x hx y hy hxy
    exact disjoint_thickened_copies hr.le hr' hε hxy (hgap x hx y hy hxy)
      (fun _ hz => projection_mem_slab h hx hy hz)
  have hmeas (x : E) : MeasurableSet (copy x) := by
    have hc : Continuous (fun u : E => (1 - r) • x + r • u) := by fun_prop
    exact (hK.image hc).measurableSet
  have hvol (x : E) : volume (copy x) = ENNReal.ofReal (r ^ d) * volume K := by
    change volume ((fun u => (1 - r) • x +ᵥ r • u) '' K) = _
    rw [← Set.image_image (fun u : E => (1 - r) • x +ᵥ u) (fun u : E => r • u),
      Set.image_vadd, measure_vadd, Set.image_smul, Measure.addHaar_smul_of_nonneg _ hr.le,
      finrank_euclideanSpace_fin]
  have hpos : 0 < volume K := by
    obtain ⟨x, hx⟩ := hA
    refine (measure_ball_pos volume x hε).trans_le (measure_mono ?_)
    intro p hp
    refine ⟨x, subset_convexHull ℝ _ hx, p - x, ?_, ?_⟩
    · simpa [mem_closedBall_iff_norm, dist_eq_norm] using (ball_subset_closedBall hp)
    · change x + (p - x) = p
      abel
  have hpack : ((A.card : ℝ≥0∞) * ENNReal.ofReal (r ^ d)) * volume K ≤ volume K := calc
    _ = ∑ x ∈ A, volume (copy x) := by simp only [hvol, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = volume (⋃ x ∈ A, copy x) := (measure_biUnion_finset hpair fun x _ => hmeas x).symm
    _ ≤ volume K := measure_mono (iUnion₂_subset hsub)
  have hle := ENNReal.toReal_mono hK.measure_lt_top.ne hpack
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d)] at hle
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle)
    (ENNReal.toReal_pos hpos.ne' hK.measure_lt_top.ne)

end Packing

@[expose] public section

/-- Erdős Problem 224, a question of Erdős (erdosproblems.com/224 cites it to [Er57]) that Danzer
and Grünbaum proved [DaGr62]: among any `2^d + 1` points of `ℝ^d` some three distinct points
`y, x, z` determine an obtuse angle `∠ y x z > π / 2`. -/
def obtuseAngleAmongTwoPowPlusOnePoints : Prop :=
  ∀ (d : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))), A.card = 2 ^ d + 1 →
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Real.pi / 2 < EuclideanGeometry.angle y x z

/--
Resolved true: Danzer and Grünbaum proved that a set in `ℝ^d` in which all angles are at most `π /
2` has at most `2^d` points, so any `2^d + 1` points determine an obtuse angle;
erdosproblems.com/224 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#224, https://www.erdosproblems.com/224 (status PROVED (LEAN)); resolution: L. Danzer and B.
Grünbaum, Über zwei Probleme bezüglich konvexer Körper von P. Erdős und von V. L. Klee, Math. Z. 79
(1962), 95-99, a set in ℝ^d with no obtuse angle has at most 2^d points; erdosproblems.com/224:
proved by Danzer and Grünbaum, https://doi.org/10.1007/BF01193107.
-/
theorem obtuseAngleAmongTwoPowPlusOnePoints_holds :
    obtuseAngleAmongTwoPowPlusOnePoints := by
  intro d A hA
  by_contra! h
  have hinner (x) (hx : x ∈ A) (y) (hy : y ∈ A) (z) (hz : z ∈ A) :
      0 ≤ ⟪y - x, z - x⟫ := by
    by_cases hxy : x = y
    · simp [hxy]
    by_cases hxz : x = z
    · simp [hxz]
    by_cases hyz : y = z
    · simp [hyz]
    exact le_of_not_gt fun hneg => (not_lt_of_ge (h x hx y hy z hz hxy hxz hyz))
      (InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mp hneg)
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hA]; positivity)
  have hcard : (A.card : ℝ) = 2 ^ d + 1 := by exact_mod_cast hA
  have hhalf : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by rw [← mul_pow]; norm_num
  have hgt : 1 < (A.card : ℝ) * (1 / 2) ^ d := by
    rw [hcard, add_mul, hhalf]
    linarith only [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) d]
  have hopen : IsOpen {r : ℝ | 1 < (A.card : ℝ) * r ^ d} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_id.pow d))
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hgt)
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt (by norm_num : (0 : ℝ) < 1 / 2) ha)
  exact (not_lt_of_ge (card_mul_pow_le_one_of_nonobtuse A hne hinner
    ((le_max_left _ _).trans_lt hr) hr')) (hab ⟨(le_max_right _ _).trans_lt hr, hr'.trans hb⟩)

end

end MathlibExt.Geometry.ObtuseAngleAmongPointsErdosProblem224Wanted
