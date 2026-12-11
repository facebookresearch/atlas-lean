/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-! # Quantitative radial homeomorphisms of convex bodies -/

public section

open Set Metric Bornology Filter
open scoped Topology Pointwise NNReal

namespace MathlibExt.Geometry.RadialConvexBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Control the whole radial map, including the origin, without bounding the derivative of
-- a reciprocal gauge near zero. The radial coefficient multiplies a vector of small norm.
private theorem radial_bound (p q : E → ℝ) (L D M B : ℝ≥0)
    (hp : LipschitzWith L p) (hq : LipschitzWith D q)
    (pn : ∀ x, 0 ≤ p x) (qn : ∀ x, 0 ≤ q x) (upper : ∀ x, p x ≤ M * q x)
    (lower : ∀ x, ‖x‖ ≤ B * q x) :
    LipschitzWith (M + B * (L + M * D)) (fun x => (p x / q x) • x) := by
  let a x := p x / q x
  have nn x : 0 ≤ a x := div_nonneg (pn x) (qn x)
  have bound x : a x ≤ M := by
    rcases (qn x).eq_or_lt with h | h
    · simp [a, ← h]
    · exact (div_le_iff₀ h).2 (upper x)
  have cancel x : a x * q x = p x := by
    by_cases h : q x = 0
    · have z := upper x; rw [h, mul_zero] at z; rw [h, mul_zero, z.antisymm (pn x)]
    · exact div_mul_cancel₀ _ h
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  change dist (a x • x) (a y • y) ≤ (M + B * (L + M * D) : ℝ≥0) * dist x y
  push_cast
  let d := dist x y
  have gp : |p x - p y| ≤ L * d := by simpa only [Real.dist_eq] using hp.dist_le_mul x y
  have gq : |q y - q x| ≤ D * d := by
    simpa only [Real.dist_eq, dist_comm y x] using hq.dist_le_mul y x
  have iden : (a x - a y) * q y = p x - p y + a x * (q y - q x) := by
    rw [← cancel x, ← cancel y]; ring
  have delta : |a x - a y| * q y ≤ (L + M * D) * d := calc
    _ = |(a x - a y) * q y| := by rw [abs_mul, abs_of_nonneg (qn y)]
    _ ≤ |p x - p y| + |a x * (q y - q x)| := iden ▸ abs_add_le ..
    _ ≤ L * d + M * (D * d) := by
      rw [abs_mul, abs_of_nonneg (nn x)]
      exact add_le_add gp (mul_le_mul (bound x) gq (abs_nonneg _) M.coe_nonneg)
    _ = _ := by ring
  have second : |a x - a y| * ‖y‖ ≤ B * ((L + M * D) * d) := calc
    _ ≤ |a x - a y| * (B * q y) := mul_le_mul_of_nonneg_left (lower y) (abs_nonneg _)
    _ = B * (|a x - a y| * q y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left delta B.coe_nonneg
  calc
    dist (a x • x) (a y • y) ≤ dist (a x • x) (a x • y) + dist (a x • y) (a y • y) :=
      dist_triangle ..
    _ = a x * d + |a x - a y| * ‖y‖ := by
      simp only [d, dist_eq_norm, ← smul_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (nn x)]
    _ ≤ M * d + B * ((L + M * D) * d) := add_le_add
      (mul_le_mul_of_nonneg_right (bound x) dist_nonneg) second
    _ = _ := by ring

/-- **Distortion bounds for the radial map of a convex body.**
Let $K$ be a closed convex subset of a real normed space. Suppose $0<r,R$, the open ball of
radius $r$ about zero lies inside $K$, and $K$ lies inside the closed ball of radius $R$ about
zero. Let $p$ be its Minkowski gauge. There is an ambient homeomorphism taking $K$ onto the
closed unit ball and its boundary onto the unit sphere. Its forward map sends $x$ to
$(p(x)/\|x\|)x$, and its inverse sends $y$ to $(\|y\|/p(y))y$, with both maps fixing zero.
They have global Lipschitz constants at most $3/r$ and $2R+R^2/r$, respectively; these are
bounds, not optimal constants. The body need not be centrally symmetric.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.7, p. 113, asks for a homeomorphism in finite-dimensional Euclidean space. Appendix D,
p. 352, proposes the forward radial map and proves a gauge estimate after translation. The two
global distortion bounds in a real normed space are derived here using the library's gauge maps. -/
theorem radial_distortion {K : Set E} (hc : Convex ℝ K) (hclosed : IsClosed K) (r R : ℝ≥0)
    (hr : 0 < r) (hR : 0 < R) (inner : ball 0 r ⊆ K) (outer : K ⊆ closedBall 0 R) :
    ∃ e : E ≃ₜ E, (∀ x, e x = (gauge K x / ‖x‖) • x) ∧
      (∀ y, e.symm y = (‖y‖ / gauge K y) • y) ∧
      e '' K = closedBall 0 1 ∧ e '' frontier K = sphere 0 1 ∧
      LipschitzWith (3 / r) e ∧ LipschitzWith (2 * R + R ^ 2 / r) e.symm := by
  let U := ball (0 : E) 1
  have h₀ : K ∈ 𝓝 0 := mem_of_superset (ball_mem_nhds _ hr) inner
  have absK := absorbent_nhds_zero (𝕜 := ℝ) h₀
  have kb := NormedSpace.isVonNBounded_of_isBounded ℝ (isBounded_closedBall.subset outer)
  have uc : Convex ℝ U := convex_ball ..
  have u₀ : U ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  have ub : IsVonNBounded ℝ U := NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_ball
  let e := gaugeRescaleHomeomorph K U hc h₀ kb uc u₀ ub
  have forward (x : E) : e x = (gauge K x / ‖x‖) • x := by
    change (gauge K x / gauge U x) • x = _; rw [gauge_unit_ball]
  have back (y : E) : e.symm y = (‖y‖ / gauge K y) • y := by
    change (gauge U y / gauge K y) • y = _; rw [gauge_unit_ball]
  have image := image_gaugeRescaleHomeomorph_closure hc h₀ kb uc u₀ ub
  change e '' closure K = closure U at image
  rw [hclosed.closure_eq] at image
  have front : e '' frontier K = frontier U := by
    rw [← closure_sdiff_interior, ← closure_sdiff_interior, image_sdiff e.injective,
      hclosed.closure_eq, image, image_gaugeRescaleHomeomorph_interior]
  have gup (x : E) : gauge K x ≤ ((r : ℝ)⁻¹) * ‖x‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ (show (0 : ℝ) < r from hr), mul_comm]
    exact mul_gauge_le_norm inner
  have gdown x : ‖x‖ ≤ R * gauge K x := by
    have h := le_gauge_of_subset_closedBall absK (show (0 : ℝ) ≤ R from R.coe_nonneg) outer (x := x)
    simpa only [mul_comm (gauge K x)] using (div_le_iff₀ (show (0 : ℝ) < R from hR)).1 h
  have hg := hc.lipschitzWith_gauge hr inner
  have normLip : LipschitzWith 1 (norm : E → ℝ) := lipschitzWith_one_norm
  refine ⟨e, forward, back, image.trans (closure_ball 0 one_ne_zero),
    front.trans (frontier_ball 0 one_ne_zero), ?_, ?_⟩
  · rw [show ⇑e = _ from funext forward]
    convert radial_bound (gauge K) norm r⁻¹ 1 r⁻¹ 1 hg normLip (gauge_nonneg) norm_nonneg
      gup (fun x => by simp) using 1
    ring
  · rw [show ⇑e.symm = _ from funext back]
    convert radial_bound norm (gauge K) 1 r⁻¹ R R normLip hg norm_nonneg (gauge_nonneg)
      gdown gdown using 1
    ring

/-- **A body containing a full-dimensional simplex is bi-Lipschitz to a closed ball.**
Let $K$ be compact and convex in real Euclidean $d$-space and suppose it contains the closed
hull of a $d$-simplex. There is an ambient homeomorphism sending $K$ onto the closed unit
ball and its boundary onto the unit sphere. Both directions have finite global Lipschitz
constants. This includes $d=0$, where the boundaries are empty.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.7, p. 113; Appendix D, p. 352. The exercise asks for a homeomorphism; the sketch
uses an interior origin, subadditivity and norm bounds of the gauge, and its radial map to
the unit ball. The bi-Lipschitz conclusion and boundary formulation here use the quantitative
estimates above and the library's ambient radial homeomorphism. -/
theorem simplex_body_to_ball {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hc : Convex ℝ K) (hk : IsCompact K) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hs : S.closedInterior ⊆ K) :
    ∃ e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d),
      e '' K = closedBall 0 1 ∧ e '' frontier K = sphere 0 1 ∧
      ∃ C D : ℝ≥0, LipschitzWith C e ∧ LipschitzWith D e.symm := by
  have full : affineSpan ℝ K = ⊤ := top_unique <| calc
    ⊤ = affineSpan ℝ (Set.range S.points) := (S.affineSpan_eq_top finrank_euclideanSpace_fin).symm
    _ ≤ affineSpan ℝ K := affineSpan_mono ℝ (by
      rintro _ ⟨i, rfl⟩; exact hs (S.point_mem_closedInterior i))
  obtain ⟨z, hz⟩ := hc.interior_nonempty_iff_affineSpan_eq_top.mpr full
  let t := Homeomorph.addLeft (-z)
  let L := (-z) +ᵥ K
  have zero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior L := by
    simpa [L, interior_vadd, mem_vadd_set_iff_neg_vadd_mem] using hz
  obtain ⟨r, hr, hin⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp zero)
  have trans : t '' K = L := rfl
  have comp : IsCompact L := trans ▸ hk.image t.continuous
  obtain ⟨b, hb⟩ := comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R := max b 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have hout := hb.trans (closedBall_subset_closedBall (le_max_left b 1))
  obtain ⟨e, _, _, img, fr, cf, cb⟩ := radial_distortion (K := L) (hc.vadd _) comp.isClosed
    ⟨r, hr.le⟩ ⟨R, hR.le⟩ hr hR hin hout
  have ft : LipschitzWith 1 t := (isometry_add_left (-z)).lipschitzWith
  have bt : LipschitzWith 1 t.symm := by
    simpa [t, Homeomorph.addLeft] using (isometry_add_left z).lipschitzWith
  refine ⟨t.trans e, ?_, ?_, _, _, cf.comp ft, bt.comp cb⟩
  · change (⇑e ∘ ⇑t) '' K = _
    rw [Set.image_comp, trans, img]
  · change (⇑e ∘ ⇑t) '' frontier K = _
    rw [Set.image_comp, t.image_frontier, trans, fr]

end MathlibExt.Geometry.RadialConvexBody
