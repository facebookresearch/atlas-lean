/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Affine
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The focus–directrix property of an ellipse

A unit normal pointing from a directrix toward a focus gives a signed distance coordinate.
For eccentricity `0 < e < 1`, we identify the focus–directrix locus with the set of points
whose distances to the two foci sum to the major axis. The directrix is an affine subspace,
and distance to it is `Metric.infDist`.

## References

* S. L. Loney, *The Elements of Coordinate Geometry*, Macmillan (1905), Arts. 196, 247,
  250–252.
-/

public section

open scoped RealInnerProductSpace

namespace EuclideanGeometry

/-- The semimajor axis of an ellipse of eccentricity `e` whose focus is distance `p`
from the directrix is `e * p / (1 - e ^ 2)`. -/
noncomputable def ellipseSemiMajor (e p : ℝ) : ℝ := e * p / (1 - e ^ 2)

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace P] [NormedAddTorsor E P]

/-- The directrix normal to `u`, through the point reached by moving `-p` units along `u`
from `F`. For unit `u` and positive `p`, the directrix is at distance `p` from `F`. -/
noncomputable def ellipseDirectrix (F : P) (u : E) (p : ℝ) : AffineSubspace ℝ P :=
  AffineSubspace.mk' ((-p) • u +ᵥ F) (ℝ ∙ u)ᗮ

/-- The directrix is the translate of the orthogonal complement of the span of `u`
through the point `(-p) • u +ᵥ F`. -/
theorem ellipseDirectrix_eq_mk' (F : P) (u : E) (p : ℝ) :
    ellipseDirectrix F u p = AffineSubspace.mk' ((-p) • u +ᵥ F) (ℝ ∙ u)ᗮ := by
  rw [ellipseDirectrix]

/-- The second focus is reached by moving `2 * e * ellipseSemiMajor e p` units along the
normal `u` from the first focus `F`. -/
noncomputable def ellipseOtherFocus (F : P) (u : E) (e p : ℝ) : P :=
  (2 * e * ellipseSemiMajor e p) • u +ᵥ F

/-- Relative to a unit normal `u`, membership in the directrix at displacement `-p` from
`F` is the equation `⟪X -ᵥ F, u⟫ + p = 0`. -/
theorem mem_ellipseDirectrix_iff {F X : P} {u : E} (hu : ‖u‖ = 1) (p : ℝ) :
    X ∈ ellipseDirectrix F u p ↔ ⟪X -ᵥ F, u⟫ + p = 0 := by
  rw [ellipseDirectrix_eq_mk', AffineSubspace.mem_mk',
    Submodule.mem_orthogonal_singleton_iff_inner_left,
    ← vsub_sub_vsub_cancel_right X ((-p) • u +ᵥ F) F, vadd_vsub, inner_sub_left,
    real_inner_smul_left, inner_self_eq_one_of_norm_eq_one (𝕜 := ℝ) hu, mul_one, sub_neg_eq_add]

/-- Distance to the directrix of unit normal `u` is the absolute value of its signed normal
coordinate `⟪X -ᵥ F, u⟫ + p`. -/
theorem infDist_ellipseDirectrix (F X : P) {u : E} (hu : ‖u‖ = 1) (p : ℝ) :
    Metric.infDist X (ellipseDirectrix F u p : Set P) = |⟪X -ᵥ F, u⟫ + p| := by
  let s := ⟪X -ᵥ F, u⟫ + p
  let Y := (-s) • u +ᵥ X
  have hY : Y ∈ ellipseDirectrix F u p := by
    change (-s) • u +ᵥ X ∈ ellipseDirectrix F u p
    rw [mem_ellipseDirectrix_iff hu, vadd_vsub_assoc, inner_add_left,
      real_inner_smul_left, inner_self_eq_one_of_norm_eq_one (𝕜 := ℝ) hu, mul_one]
    dsimp only [s]
    ring
  change Metric.infDist X (ellipseDirectrix F u p : Set P) = |s|
  refine le_antisymm ?_ ((Metric.le_infDist ⟨Y, hY⟩).2 ?_)
  · calc
      _ ≤ dist X Y := Metric.infDist_le_dist_of_mem hY
      _ = |s| := by
        change dist X ((-s) • u +ᵥ X) = |s|
        rw [dist_comm, dist_eq_norm_vsub E, vadd_vsub, norm_smul, hu, mul_one,
          Real.norm_eq_abs, abs_neg]
  · intro Z hZ
    have hZ' := (mem_ellipseDirectrix_iff hu p).1 hZ
    have hb := abs_real_inner_le_norm (X -ᵥ Z) u
    rw [hu, mul_one, ← dist_eq_norm_vsub E, ← vsub_sub_vsub_cancel_right X Z F,
      inner_sub_left] at hb
    have hs : ⟪X -ᵥ F, u⟫ - ⟪Z -ᵥ F, u⟫ = s := by dsimp only [s]; linarith
    exact hs ▸ hb

private theorem ellipseSemiMajor_mul {e p : ℝ} (he : 0 < e) (he₁ : e < 1) :
    ellipseSemiMajor e p * (1 - e ^ 2) = e * p := by
  have hd : 0 < 1 - e ^ 2 := by nlinarith [mul_pos (sub_pos.mpr he₁) (show 0 < 1 + e by linarith)]
  exact div_mul_cancel₀ _ hd.ne'

private theorem ellipseSemiMajor_pos {e p : ℝ} (he : 0 < e) (he₁ : e < 1) (hp : 0 < p) :
    0 < ellipseSemiMajor e p := by
  have hd : 0 < 1 - e ^ 2 := by nlinarith [mul_pos (sub_pos.mpr he₁) (show 0 < 1 + e by linarith)]
  exact div_pos (mul_pos he hp) hd

/-- For a unit normal `u`, eccentricity `0 < e < 1` and directrix distance `p > 0`, the
focal separation is `e` times the major axis, hence strictly shorter than the major axis. -/
theorem dist_ellipseOtherFocus (F : P) {u : E} (hu : ‖u‖ = 1) {e p : ℝ}
    (he : 0 < e) (he₁ : e < 1) (hp : 0 < p) :
    dist F (ellipseOtherFocus F u e p) = e * (2 * ellipseSemiMajor e p) ∧
      dist F (ellipseOtherFocus F u e p) < 2 * ellipseSemiMajor e p := by
  have ha := ellipseSemiMajor_pos he he₁ hp
  have h : dist F (ellipseOtherFocus F u e p) = e * (2 * ellipseSemiMajor e p) := by
    rw [dist_comm, dist_eq_norm_vsub E, ellipseOtherFocus, vadd_vsub, norm_smul, hu, mul_one,
      Real.norm_eq_abs, abs_of_pos (mul_pos (by positivity) ha)]
    ring
  exact ⟨h, h ▸ (mul_lt_mul_of_pos_right he₁ (by positivity)).trans_eq (one_mul _)⟩

/-- For a unit normal and `0 < e < 1`, the locus where distance to the first focus is `e`
times distance to the directrix is exactly the locus where the two focal distances sum to
`2 * ellipseSemiMajor e p`. The first focus must lie at positive distance `p` from the directrix. -/
theorem ellipse_focus_directrix_iff (F X : P) {u : E} (hu : ‖u‖ = 1) {e p : ℝ}
    (he : 0 < e) (he₁ : e < 1) (hp : 0 < p) :
    dist X F = e * Metric.infDist X (ellipseDirectrix F u p : Set P) ↔
      dist X F + dist X (ellipseOtherFocus F u e p) = 2 * ellipseSemiMajor e p := by
  let a := ellipseSemiMajor e p
  let t := ⟪X -ᵥ F, u⟫
  let r := dist X F
  let s := dist X (ellipseOtherFocus F u e p)
  have ha : 0 < a := ellipseSemiMajor_pos he he₁ hp
  have hrel : a * (1 - e ^ 2) = e * p := ellipseSemiMajor_mul he he₁
  have hr : 0 ≤ r := dist_nonneg
  have hs : 0 ≤ s := dist_nonneg
  have ht : |t| ≤ r := by
    dsimp only [t, r]
    simpa only [hu, mul_one, dist_eq_norm_vsub E] using abs_real_inner_le_norm (X -ᵥ F) u
  have hsq : s ^ 2 = r ^ 2 - 2 * (2 * e * a) * t + (2 * e * a) ^ 2 := by
    dsimp only [s, r, t, a]
    rw [dist_eq_norm_vsub E X (ellipseOtherFocus F u e p), ellipseOtherFocus,
      ← vsub_sub_vsub_cancel_right X _ F, vadd_vsub, norm_sub_sq_real,
      ← dist_eq_norm_vsub E, real_inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs,
      sq_abs]
    ring
  have hfactor : s ^ 2 - (2 * a - r) ^ 2 = 4 * a * (r - e * (t + p)) := by
    have hh := congrArg (fun x : ℝ ↦ 4 * a * x) hrel
    linear_combination hsq - hh
  rw [infDist_ellipseDirectrix F X hu p]
  change r = e * |t + p| ↔ r + s = 2 * a
  constructor
  · intro h
    have hsign : 0 ≤ t + p := by
      by_contra! hneg
      rw [abs_of_neg hneg] at h
      have hl : -(t + p) < r := by linarith [(abs_le.mp ht).1]
      have hh := mul_lt_mul_of_pos_left hl he
      have hb : e * r ≤ r := by nlinarith [mul_nonneg (sub_nonneg.mpr he₁.le) hr]
      linarith
    rw [abs_of_nonneg hsign] at h
    have hle : (1 - e) * r ≤ e * p := by
      have h' := mul_le_mul_of_nonneg_left (add_le_add_right (abs_le.mp ht).2 p) he.le
      linarith only [h, h']
    have hp' : e * p = (1 - e) * ((1 + e) * a) := by rw [← hrel]; ring
    have hr' : r ≤ (1 + e) * a := by
      by_contra! hbad
      have hb := mul_lt_mul_of_pos_left hbad (sub_pos.mpr he₁)
      exact (not_lt_of_ge (hp' ▸ hle)) hb
    have hr'' : r ≤ 2 * a := hr'.trans (by nlinarith [mul_pos (sub_pos.mpr he₁) ha])
    have hz : (s - (2 * a - r)) * (s + (2 * a - r)) = 0 := by
      rw [sub_eq_zero.mpr h, mul_zero] at hfactor
      linear_combination hfactor
    rcases mul_eq_zero.mp hz with hh | hh <;> linarith only [hh, hs, hr'']
  · intro h
    have hz : (4 * a) * (r - e * (t + p)) = 0 := by
      rw [← hfactor, show 2 * a - r = s by linarith, sub_self]
    have hl := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) ha.ne'))
    have hsign : 0 ≤ t + p := by
      by_contra! hneg
      linarith only [hl, hr, mul_neg_of_pos_of_neg he hneg]
    rwa [abs_of_nonneg hsign]

/-- The semimajor axis in terms of the eccentricity and the focal distance to the directrix. -/
theorem ellipseSemiMajor_eq (e p : ℝ) : ellipseSemiMajor e p = e * p / (1 - e ^ 2) := by
  rw [ellipseSemiMajor]

/-- The second focus lies on the normal ray from `F` at displacement `2 * e * a`,
where `a` is the semimajor axis of the ellipse. -/
theorem ellipseOtherFocus_eq_vadd (F : P) (u : E) (e p : ℝ) :
    ellipseOtherFocus F u e p = (2 * e * ellipseSemiMajor e p) • u +ᵥ F := by
  rw [ellipseOtherFocus]

/-- Every focal-distance ellipse with distinct foci `F` and `G` and major axis `2 * a`
has a focus–directrix description. With `c` half the focal separation, the eccentricity
is `c / a`. The directrix for `F` passes through the point displaced `a ^ 2 / c` from the
midpoint in the direction from `G` to `F`, and is perpendicular to the focal axis. -/
theorem exists_ellipseDirectrix_of_foci (F G : P) {a : ℝ} (hFG : F ≠ G)
    (ha : dist F G < 2 * a) :
    ∃ u : E, ‖u‖ = 1 ∧ dist F G • u = G -ᵥ F ∧
      let c := dist F G / 2
      let e := c / a
      let p := a ^ 2 / c - c
      0 < e ∧ e < 1 ∧ 0 < p ∧
      ellipseDirectrix F u p =
        AffineSubspace.mk' ((-(a ^ 2 / c)) • u +ᵥ midpoint ℝ F G) (ℝ ∙ u)ᗮ ∧
      ∀ X : P, dist X F = e * Metric.infDist X (ellipseDirectrix F u p : Set P) ↔
        dist X F + dist X G = 2 * a := by
  let c := dist F G / 2
  let e := c / a
  let p := a ^ 2 / c - c
  let v : E := G -ᵥ F
  let u := NormedSpace.normalize v
  have hc : 0 < c := div_pos (dist_pos.mpr hFG) (by norm_num)
  have hca : c < a := by dsimp only [c]; linarith
  have ha₀ : 0 < a := hc.trans hca
  have he : 0 < e := div_pos hc ha₀
  have he₁ : e < 1 := (div_lt_iff₀ ha₀).2 (by simpa only [one_mul] using hca)
  have hp : 0 < p := by
    dsimp only [p]
    rw [sub_pos, lt_div_iff₀ hc]
    nlinarith only [mul_pos (sub_pos.mpr hca) (add_pos ha₀ hc)]
  have hv : v ≠ 0 := by
    intro h
    exact hFG ((vsub_eq_zero_iff_eq.mp h).symm)
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hv
  have huv : ‖v‖ • u = v := NormedSpace.norm_smul_normalize v
  have hvnorm : ‖v‖ = 2 * c := by
    dsimp only [v, c]
    rw [← dist_eq_norm_vsub E, dist_comm G F]
    ring
  have hd : 0 < 1 - e ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr he₁) (show 0 < 1 + e by linarith)]
  have hA : ellipseSemiMajor e p = a := by
    rw [ellipseSemiMajor, div_eq_iff hd.ne']
    dsimp only [e, p]
    field_simp [hc.ne', ha₀.ne']
  have hscale : 2 * e * a = 2 * c := by
    dsimp only [e]
    rw [mul_assoc, div_mul_cancel₀ _ ha₀.ne']
  have hfocus : ellipseOtherFocus F u e p = G := by
    rw [ellipseOtherFocus, hA, hscale, ← hvnorm, huv]
    exact vsub_vadd G F
  have hmid : midpoint ℝ F G = c • u +ᵥ F := by
    have h : c • u = midpoint ℝ F G -ᵥ F := calc
      c • u = (⅟ (2 : ℝ)) • ((2 * c) • u) := by
        rw [smul_smul, invOf_eq_inv]
        congr 1
        ring
      _ = (⅟ (2 : ℝ)) • (G -ᵥ F) := by rw [← hvnorm, huv]
      _ = _ := (midpoint_vsub_left (R := ℝ) (V := E) (p₁ := F) (p₂ := G)).symm
    rw [h, vsub_vadd]
  have hline : ellipseDirectrix F u p =
      AffineSubspace.mk' ((-(a ^ 2 / c)) • u +ᵥ midpoint ℝ F G) (ℝ ∙ u)ᗮ := by
    rw [ellipseDirectrix_eq_mk', hmid, ← add_vadd, ← add_smul]
    have h : -p = -(a ^ 2 / c) + c := by dsimp only [p]; ring
    rw [h]
  have hdir : dist F G • u = G -ᵥ F := by
    have heq : dist F G = ‖v‖ := by rw [hvnorm]; dsimp only [c]; ring
    rw [heq]
    exact huv
  refine ⟨u, hu, hdir, he, he₁, hp, hline, fun X ↦ ?_⟩
  simpa only [hfocus, hA] using ellipse_focus_directrix_iff F X hu he he₁ hp

/-- **Focus–directrix property of the ellipse.** Let $F$ be a point, let $\ell$ be the
directrix at distance $p > 0$ from $F$ normal to the unit vector $u$, with $u$ pointing from
$\ell$ towards $F$ (`ellipseDirectrix F u p`, an affine hyperplane, which is a line in the
plane), and let $0 < e < 1$. Put $a = ep/(1-e^2)$ (`ellipseSemiMajor e p`) and
$F' = F + \frac{2e^2p}{1-e^2} u$ (`ellipseOtherFocus F u e p`). Then $|FF'| < 2a$, the locus
$\{X : |XF| = e \operatorname{dist}(X, \ell)\}$ equals the ellipse
$\{X : |XF| + |XF'| = 2a\}$, and $e = |FF'|/(2a)$. Conversely, for distinct foci $F$, $G$ at
distance $2c$ and a major axis $2a > 2c$, the directrix belonging to $F$ is the affine
hyperplane perpendicular to the focal axis at distance $a^2/c$ from the center, on the side of
$F$, and the ellipse is the focus–directrix locus of $F$, that hyperplane and eccentricity
$c/a$.

The ambient space is any real inner product space; the Euclidean plane, where the directrix is
a line, is the case of dimension two.

Source: S. L. Loney, *The Elements of Coordinate Geometry*, Macmillan, 1905, Arts. 196, 247 and
250–252.

The statement bundles `dist_ellipseOtherFocus`, `ellipse_focus_directrix_iff` and
`exists_ellipseDirectrix_of_foci`; derived here. -/
theorem ellipse_focus_directrix :
    (∀ (F : P) (u : E) (e p : ℝ), ‖u‖ = 1 → 0 < e → e < 1 → 0 < p →
      dist F (ellipseOtherFocus F u e p) < 2 * ellipseSemiMajor e p ∧
      {X : P | dist X F = e * Metric.infDist X (ellipseDirectrix F u p : Set P)} =
        {X : P | dist X F + dist X (ellipseOtherFocus F u e p) = 2 * ellipseSemiMajor e p} ∧
      e = dist F (ellipseOtherFocus F u e p) / (2 * ellipseSemiMajor e p)) ∧
    ∀ (F G : P) (a : ℝ), F ≠ G → dist F G < 2 * a →
      ∃ u : E, ‖u‖ = 1 ∧ dist F G • u = G -ᵥ F ∧
        let c := dist F G / 2
        let e := c / a
        let p := a ^ 2 / c - c
        0 < e ∧ e < 1 ∧ 0 < p ∧
        ellipseDirectrix F u p =
          AffineSubspace.mk' ((-(a ^ 2 / c)) • u +ᵥ midpoint ℝ F G) (ℝ ∙ u)ᗮ ∧
        ∀ X : P, dist X F = e * Metric.infDist X (ellipseDirectrix F u p : Set P) ↔
          dist X F + dist X G = 2 * a := by
  refine ⟨fun F u e p hu he he₁ hp => ?_,
    fun F G a hFG ha => exists_ellipseDirectrix_of_foci F G hFG ha⟩
  have hd := dist_ellipseOtherFocus F hu he he₁ hp
  have ha : 2 * ellipseSemiMajor e p ≠ 0 := by
    have := ellipseSemiMajor_pos he he₁ hp
    positivity
  refine ⟨hd.2, Set.ext fun X => ellipse_focus_directrix_iff F X hu he he₁ hp, ?_⟩
  rw [hd.1, mul_div_assoc, div_self ha, mul_one]

end EuclideanGeometry
