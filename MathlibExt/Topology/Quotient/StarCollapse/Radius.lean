/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# Distance from a star-shaped set along a ray
-/

public noncomputable section
open Set Metric NormedSpace
open scoped unitInterval
namespace Topology.StarCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a : E} {A : Set E}

/-- **Distance to a star-shaped set contracts at least proportionally toward its center.**
Let $A$ be a nonempty subset of a real normed space, star-shaped about $a$. If $0\le k\le1$,
then the distance from $a+k(x-a)$ to $A$ is at most $k$ times the distance from $x$ to $A$.

Source: Derived here for the planar collapses posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.5(1–5), printed p. 120. -/
theorem distance_shrink (hs : StarConvex ℝ a A) (hne : A.Nonempty) (x : E)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) :
    infDist (a + k • (x - a)) A ≤ k * infDist x A := by
  rcases hk.eq_or_lt with rfl | hpos
  · simp [infDist_zero_of_mem (hs.mem hne)]
  · apply (div_le_iff₀' hpos).mp
    apply (le_infDist hne).mpr; intro y hy
    apply (div_le_iff₀' hpos).mpr
    have H := infDist_le_dist_of_mem (x := a + k • (x - a)) (hs.add_smul_sub_mem hy hk hk')
    convert H using 1
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hpos]

section MetricRadius
variable {M : Type*} [PseudoMetricSpace M] {a : M} {A : Set M}

-- Time zero is the original radius; time one is distance to the collapsed set.
@[expose]
def radius (a : M) (A : Set M) (t : I) (x : M) : ℝ :=
  (1 - (t : ℝ)) * dist x a + (t : ℝ) * infDist x A

lemma radius_nonneg (a : M) (A : Set M) (t : I) (x : M) : 0 ≤ radius a A t x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) dist_nonneg)
    (mul_nonneg t.property.1 infDist_nonneg)

lemma radius_le (ha : a ∈ A) (t : I) (x : M) : radius a A t x ≤ dist x a := by
  have H := mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem (x := x) ha) t.property.1
  unfold radius; linarith

lemma distance_le_radius (ha : a ∈ A) (t : I) (x : M) : infDist x A ≤ radius a A t x := by
  have H := mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem (x := x) ha) (sub_nonneg.mpr t.2.2)
  unfold radius; linarith

lemma radius_continuous (a : M) (A : Set M) : Continuous (fun p : I × M => radius a A p.1 p.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_snd.dist continuous_const)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_infDist_pt A).comp continuous_snd))

lemma radial_loss (hA : IsCompact A) (ha : a ∈ A) {R : ℝ} (hR : A ⊆ closedBall a R) (x : M) :
    dist x a - infDist x A ≤ R := by
  obtain ⟨y, hy, e⟩ := hA.exists_infDist_eq_dist ⟨a, ha⟩ x
  have H : dist y a ≤ R := hR hy
  rw [e]; linarith [dist_triangle x y a]

end MetricRadius

lemma radius_shrink (hs : StarConvex ℝ a A) (hne : A.Nonempty) (t : I) (x : E)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) :
    radius a A t (a + k • (x - a)) ≤ k * radius a A t x := by
  have H := mul_le_mul_of_nonneg_left (distance_shrink hs hne x hk hk') t.2.1
  have hdist : dist (a + k • (x - a)) a = k * dist x a := by
    simp [dist_eq_norm, norm_smul, abs_of_nonneg hk]
  unfold radius; rw [hdist]; linarith

end Topology.StarCollapse
