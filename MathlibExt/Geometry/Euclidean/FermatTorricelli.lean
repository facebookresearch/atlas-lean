/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# The Fermat–Torricelli point of a triangle

The Fermat–Torricelli problem asks for the point minimizing the sum of the distances to the
three vertices of a triangle. A compact ball contains a minimizer, and the midpoint inequality
for the sum is strict when the three vertices are not collinear.

## References

* R. A. Johnson, *Modern Geometry* (1929), §§352 and 355.
* B. S. Mordukhovich and N. M. Nam, *The Fermat–Torricelli problem and Weiszfeld's algorithm in
  the light of convex analysis* (2019), Propositions 2.3 and 2.6.
-/

public section

open EuclideanGeometry
open scoped Affine BigOperators EuclideanGeometry RealInnerProductSpace

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The sum of the distances from `p` to the three vertices of the real Euclidean triangle `s`. -/
@[expose] noncomputable def vertexDistanceSum (s : Triangle ℝ P) (p : P) : ℝ :=
  dist p (s.points 0) + dist p (s.points 1) + dist p (s.points 2)

private theorem twice_dist_midpoint (p q a : P) :
    2 * dist (midpoint ℝ p q) a = ‖(p -ᵥ a : V) + (q -ᵥ a : V)‖ := by
  rw [dist_eq_norm_vsub V, midpoint_vsub, ← smul_add, norm_smul]
  norm_num [invOf_eq_inv, Real.norm_eq_abs]
  ring

private theorem mem_line_of_norm_add_eq {p q a : P} (hpq : p ≠ q)
    (h : ‖(p -ᵥ a : V) + (q -ᵥ a : V)‖ = ‖(p -ᵥ a : V)‖ + ‖(q -ᵥ a : V)‖) :
    a ∈ line[ℝ, p, q] := by
  let u : V := p -ᵥ a
  let v : V := q -ᵥ a
  have huv : u ≠ v := fun he ↦ hpq (vsub_left_cancel he)
  have he : ‖v‖ • u = ‖u‖ • v := norm_add_eq_iff_real.mp h
  let d := ‖v‖ - ‖u‖
  have hd : d ≠ 0 := by
    intro hd
    have hnorm : ‖v‖ = ‖u‖ := sub_eq_zero.mp hd
    rw [hnorm] at he
    by_cases hu : ‖u‖ = 0
    · exact huv ((norm_eq_zero.mp hu).trans (norm_eq_zero.mp (hnorm.trans hu)).symm)
    · exact huv (smul_right_injective V hu he)
  have hs : d • u = ‖u‖ • (v - u) := by
    change (‖v‖ - ‖u‖) • u = _
    rw [sub_smul, smul_sub, he]
  have ht := congrArg (fun w : V ↦ d⁻¹ • w) hs
  change d⁻¹ • (d • u) = d⁻¹ • (‖u‖ • (v - u)) at ht
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hd, one_smul] at ht
  have hdiff : (q -ᵥ p : V) = v - u := (vsub_sub_vsub_cancel_right q p a).symm
  have ha : a = (-u) +ᵥ p := by rw [show -u = (a -ᵥ p : V) from neg_vsub_eq_vsub_rev p a, vsub_vadd]
  rw [ha]
  apply (vadd_left_mem_affineSpan_pair (k := ℝ)).mpr
  refine ⟨-(d⁻¹ * ‖u‖), ?_⟩
  rw [hdiff, neg_smul, ← ht]

private theorem twice_dist_midpoint_le (p q a : P) :
    2 * dist (midpoint ℝ p q) a ≤ dist p a + dist q a := by
  rw [twice_dist_midpoint, dist_eq_norm_vsub V, dist_eq_norm_vsub V]
  exact norm_add_le _ _

private theorem vertexDistanceSum_midpoint_lt (s : Triangle ℝ P) {p q : P} (hpq : p ≠ q) :
    2 * s.vertexDistanceSum (midpoint ℝ p q) < s.vertexDistanceSum p + s.vertexDistanceSum q := by
  have h0 := twice_dist_midpoint_le p q (s.points 0)
  have h1 := twice_dist_midpoint_le p q (s.points 1)
  have h2 := twice_dist_midpoint_le p q (s.points 2)
  unfold vertexDistanceSum
  by_contra hn
  have hm := le_of_not_gt hn
  have e0 : 2 * dist (midpoint ℝ p q) (s.points 0) = dist p (s.points 0) +
      dist q (s.points 0) := by linarith
  have e1 : 2 * dist (midpoint ℝ p q) (s.points 1) = dist p (s.points 1) +
      dist q (s.points 1) := by linarith
  have e2 : 2 * dist (midpoint ℝ p q) (s.points 2) = dist p (s.points 2) +
      dist q (s.points 2) := by linarith
  have memLine {a : P}
      (h : 2 * dist (midpoint ℝ p q) a = dist p a + dist q a) : a ∈ line[ℝ, p, q] := by
    rw [twice_dist_midpoint, dist_eq_norm_vsub V, dist_eq_norm_vsub V] at h
    exact mem_line_of_norm_add_eq hpq h
  have hs := (affineIndependent_iff_not_collinear_of_ne (k := ℝ) (p := s.points)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2)).mp s.independent
  exact hs (collinear_triple_of_mem_affineSpan_pair (memLine e0) (memLine e1) (memLine e2))

private theorem vertexDistanceSum_le_iff_minimizer_unique (s : Triangle ℝ P) {p q : P}
    (hp : ∀ x, s.vertexDistanceSum p ≤ s.vertexDistanceSum x)
    (hq : ∀ x, s.vertexDistanceSum q ≤ s.vertexDistanceSum x) : p = q := by
  by_contra hne
  have hm := vertexDistanceSum_midpoint_lt s hne
  linarith [hp (midpoint ℝ p q), hq (midpoint ℝ p q)]

/-- A nondegenerate triangle in a finite-dimensional real Euclidean affine space has a unique
point minimizing the sum of its distances to the vertices over the entire space. -/
theorem existsUnique_vertexDistanceSum_minimizer [FiniteDimensional ℝ V] (s : Triangle ℝ P) :
    ∃! p, ∀ q, s.vertexDistanceSum p ≤ s.vertexDistanceSum q := by
  let a := s.points 0
  let r := s.vertexDistanceSum a
  let e := (AffineIsometryEquiv.vaddConst ℝ a).toIsometryEquiv
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  have he : e (0 : V) = a := by simp [e]
  have hc : IsCompact (Metric.closedBall a r) := by
    rw [← he, ← e.image_closedBall]
    exact (isCompact_closedBall (0 : V) r).image e.continuous
  have hn : 0 ≤ r := by dsimp [r, vertexDistanceSum]; positivity
  have ha : a ∈ Metric.closedBall a r := by simpa using hn
  have hf : Continuous (s.vertexDistanceSum) := by
    unfold vertexDistanceSum
    fun_prop
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn ⟨a, ha⟩ hf.continuousOn
  have hpmin : ∀ q, s.vertexDistanceSum p ≤ s.vertexDistanceSum q := by
    intro q
    by_cases hq : q ∈ Metric.closedBall a r
    · exact hmin hq
    · have hdist : r < dist q a := lt_of_not_ge hq
      have hq' : dist q a ≤ s.vertexDistanceSum q := by
        change _ ≤ dist q a + dist q (s.points 1) + dist q (s.points 2)
        linarith [dist_nonneg (x := q) (y := s.points 1), dist_nonneg (x := q) (y := s.points 2)]
      exact (hmin ha).trans (hdist.le.trans hq')
  exact ⟨p, hpmin, fun q hq ↦ vertexDistanceSum_le_iff_minimizer_unique s hq hpmin⟩


private theorem hasDerivAt_norm_add_smul (u w : V) (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ‖u + t • w‖) ⟪NormedSpace.normalize u, w⟫ 0 := by
  have hg : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
    simpa only [one_smul, zero_add] using
      (hasDerivAt_const (x := (0 : ℝ)) u).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const w)
  have hne : ‖u + (0 : ℝ) • w‖ ^ 2 ≠ 0 := by
    simpa only [zero_smul, add_zero] using pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  convert hg.norm_sq.sqrt hne using 1
  · funext t
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  · rw [zero_smul, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
      NormedSpace.normalize, real_inner_smul_left]
    field_simp [norm_ne_zero_iff.mpr hu]

private theorem inner_normalize_le_norm (u z : V) (hu : u ≠ 0) :
    ⟪NormedSpace.normalize u, z⟫ ≤ ‖z‖ := by
  have hs := real_inner_le_norm (NormedSpace.normalize u) z
  simpa only [NormedSpace.norm_normalize hu, one_mul] using hs

private theorem norm_add_ge_support (u w : V) (hu : u ≠ 0) :
    ‖u‖ + ⟪NormedSpace.normalize u, w⟫ ≤ ‖u + w‖ := by
  have h := inner_normalize_le_norm u (u + w) hu
  have he : ⟪NormedSpace.normalize u, u⟫ = ‖u‖ := by
    rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hu]
  simpa only [inner_add_right, he] using h

private theorem normalize_vsub_balance (s : Triangle ℝ P) (p : P)
    (h0 : p ≠ s.points 0) (h1 : p ≠ s.points 1) (h2 : p ≠ s.points 2)
    (hmin : ∀ q, s.vertexDistanceSum p ≤ s.vertexDistanceSum q) :
    NormedSpace.normalize (p -ᵥ s.points 0 : V) + NormedSpace.normalize (p -ᵥ s.points 1 : V) +
      NormedSpace.normalize (p -ᵥ s.points 2 : V) = 0 := by
  let u : Fin 3 → V := fun i ↦ p -ᵥ s.points i
  let z := NormedSpace.normalize (u 0) + NormedSpace.normalize (u 1) + NormedSpace.normalize (u 2)
  let f : ℝ → ℝ := fun t ↦ s.vertexDistanceSum (t • z +ᵥ p)
  have hf : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa [f] using hmin (t • z +ᵥ p)
  have hd : HasDerivAt f ⟪z, z⟫ 0 := by
    have h0' := hasDerivAt_norm_add_smul (u 0) z (vsub_ne_zero.mpr h0)
    have h1' := hasDerivAt_norm_add_smul (u 1) z (vsub_ne_zero.mpr h1)
    have h2' := hasDerivAt_norm_add_smul (u 2) z (vsub_ne_zero.mpr h2)
    have hfun : (fun t : ℝ ↦ ‖u 0 + t • z‖ + ‖u 1 + t • z‖ + ‖u 2 + t • z‖) = f := by
      funext t
      simp only [f, vertexDistanceSum, dist_eq_norm_vsub V, vadd_vsub_assoc, u]
      rw [add_comm (p -ᵥ s.points 0 : V), add_comm (p -ᵥ s.points 1 : V),
        add_comm (p -ᵥ s.points 2 : V)]
    simpa only [hfun, z, inner_add_left] using (h0'.fun_add h1').fun_add h2'
  exact inner_self_eq_zero.mp (hf.hasDerivAt_eq_zero hd)

private theorem cos_two_pi_over_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

private theorem angle_eq_two_pi_over_three_of_unit_balance {x y z : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (h : x + y + z = 0) :
    InnerProductGeometry.angle x y = 2 * Real.pi / 3 := by
  have hxy : x + y = -z := eq_neg_of_add_eq_zero_left h
  have hn : ‖x + y‖ = 1 := by rw [hxy, norm_neg, hz]
  have hi : ⟪x, y⟫ = -1 / 2 := by
    have h' := norm_add_sq_real x y
    rw [hn, hx, hy] at h'
    linarith
  apply Real.strictAntiOn_cos.injOn
  · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · constructor <;> linarith [Real.pi_pos]
  · rw [InnerProductGeometry.cos_angle, hx, hy, hi, one_mul, div_one, cos_two_pi_over_three]

private theorem angle_eq_two_pi_over_three_of_nonzero_balance {u v w : V}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : NormedSpace.normalize u + NormedSpace.normalize v + NormedSpace.normalize w = 0) :
    InnerProductGeometry.angle u v = 2 * Real.pi / 3 := by
  have h' := angle_eq_two_pi_over_three_of_unit_balance (NormedSpace.norm_normalize hu)
    (NormedSpace.norm_normalize hv) (NormedSpace.norm_normalize hw) h
  rwa [InnerProductGeometry.angle_normalize_left, InnerProductGeometry.angle_normalize_right] at h'

private theorem angle_ge_two_pi_over_three_iff_norm_normalize_add_le_one {u v : V}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    2 * Real.pi / 3 ≤ InnerProductGeometry.angle u v ↔
      ‖NormedSpace.normalize u + NormedSpace.normalize v‖ ≤ 1 := by
  let x := NormedSpace.normalize u
  let y := NormedSpace.normalize v
  have hx : ‖x‖ = 1 := NormedSpace.norm_normalize hu
  have hy : ‖y‖ = 1 := NormedSpace.norm_normalize hv
  have ha : InnerProductGeometry.angle x y = InnerProductGeometry.angle u v := by
    rw [InnerProductGeometry.angle_normalize_left, InnerProductGeometry.angle_normalize_right]
  have hi : ⟪x, y⟫ = Real.cos (InnerProductGeometry.angle u v) := by
    rw [← ha, InnerProductGeometry.cos_angle, hx, hy, one_mul, div_one]
  have hn := norm_add_sq_real x y
  rw [hx, hy, hi] at hn
  change _ ↔ ‖x + y‖ ≤ 1
  have ha₀ : InnerProductGeometry.angle u v ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have ht : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  rw [← (Real.strictAntiOn_cos.le_iff_ge ha₀ ht), cos_two_pi_over_three]
  constructor
  · intro h; nlinarith [norm_nonneg (x + y)]
  · intro h; nlinarith [norm_nonneg (x + y), mul_nonneg (sub_nonneg.mpr h) (norm_nonneg (x + y))]

private theorem vertex_minimum_norm_criterion (a b c : P) (hb : a ≠ b) (hc : a ≠ c) :
    (∀ p : P, dist a a + dist a b + dist a c ≤ dist p a + dist p b + dist p c) ↔
      ‖NormedSpace.normalize (a -ᵥ b : V) + NormedSpace.normalize (a -ᵥ c : V)‖ ≤ 1 := by
  let u : V := a -ᵥ b
  let v : V := a -ᵥ c
  let z := NormedSpace.normalize u + NormedSpace.normalize v
  have hu : u ≠ 0 := vsub_ne_zero.mpr hb
  have hv : v ≠ 0 := vsub_ne_zero.mpr hc
  change _ ↔ ‖z‖ ≤ 1
  constructor
  · intro hmin
    let w := -z
    let f : ℝ → ℝ := fun t ↦ ‖t • w‖ + ‖u + t • w‖ + ‖v + t • w‖
    have he (t : ℝ) : f t = dist (t • w +ᵥ a) a + dist (t • w +ᵥ a) b +
        dist (t • w +ᵥ a) c := by
      simp only [f, dist_eq_norm_vsub V, vadd_vsub, vadd_vsub_assoc, u, v]
      rw [add_comm (a -ᵥ b : V), add_comm (a -ᵥ c : V)]
    have hm : IsMinOn f (Set.Ici 0) 0 := by
      intro t _
      change f 0 ≤ f t
      rw [he 0, he t]
      simpa using hmin (t • w +ᵥ a)
    have h₀ : HasDerivWithinAt (fun t : ℝ ↦ ‖t • w‖) ‖w‖ (Set.Ici 0) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ ‖w‖ * t) ‖w‖ 0 := hasDerivAt_const_mul _
      apply hlin.hasDerivWithinAt.congr_of_mem _ le_rfl
      intro t ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_comm]
    have hd : HasDerivWithinAt f (‖w‖ + ⟪z, w⟫) (Set.Ici 0) 0 := by
      simpa only [f, z, inner_add_left, add_assoc] using
        (h₀.fun_add (hasDerivAt_norm_add_smul u w hu).hasDerivWithinAt).fun_add
          (hasDerivAt_norm_add_smul v w hv).hasDerivWithinAt
    have hcone : (1 : ℝ) ∈ posTangentConeAt (Set.Ici 0) (0 : ℝ) := by
      have hseg := (convex_Ici (𝕜 := ℝ) (0 : ℝ)).segment_subset
        (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show (1 : ℝ) ∈ Set.Ici 0 from zero_le_one)
      simpa only [sub_zero] using sub_mem_posTangentConeAt_of_segment_subset hseg
    have h := hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hcone
    have h' : 0 ≤ ‖z‖ - ‖z‖ ^ 2 := by
      simpa [w, sub_eq_add_neg, inner_neg_right, real_inner_self_eq_norm_sq] using h
    by_contra! hn
    have hpos : 0 < ‖z‖ := lt_trans zero_lt_one hn
    nlinarith [mul_pos hpos (sub_pos.mpr hn)]
  · intro hz p
    let w : V := p -ᵥ a
    have hb' := norm_add_ge_support u w hu
    have hc' := norm_add_ge_support v w hv
    have hd := real_inner_le_norm (-z) w
    have hzw : 0 ≤ ‖w‖ + ⟪z, w⟫ := by
      rw [inner_neg_left, norm_neg] at hd
      have := mul_le_mul_of_nonneg_right hz (norm_nonneg w)
      linarith
    have eb : (p -ᵥ b : V) = u + w := by rw [add_comm, vsub_add_vsub_cancel]
    have ec : (p -ᵥ c : V) = v + w := by rw [add_comm, vsub_add_vsub_cancel]
    rw [dist_self, zero_add, dist_eq_norm_vsub V, dist_eq_norm_vsub V, dist_eq_norm_vsub V,
      dist_eq_norm_vsub V, dist_eq_norm_vsub V, eb, ec]
    change ‖u‖ + ‖v‖ ≤ ‖w‖ + ‖u + w‖ + ‖v + w‖
    dsimp only [z] at hzw
    rw [inner_add_left] at hzw
    linarith

private theorem vertex_minimum_angle_criterion (a b c : P) (hb : a ≠ b) (hc : a ≠ c) :
    (∀ p : P, dist a a + dist a b + dist a c ≤ dist p a + dist p b + dist p c) ↔
      2 * Real.pi / 3 ≤ ∠ b a c := by
  rw [vertex_minimum_norm_criterion a b c hb hc,
    ← angle_ge_two_pi_over_three_iff_norm_normalize_add_le_one
      (vsub_ne_zero.mpr hb : (a -ᵥ b : V) ≠ 0) (vsub_ne_zero.mpr hc : (a -ᵥ c : V) ≠ 0)]
  change 2 * Real.pi / 3 ≤ InnerProductGeometry.angle (a -ᵥ b : V) (a -ᵥ c : V) ↔
    2 * Real.pi / 3 ≤ InnerProductGeometry.angle (b -ᵥ a : V) (c -ᵥ a : V)
  rw [← InnerProductGeometry.angle_neg_neg (a -ᵥ b : V) (a -ᵥ c : V),
    neg_vsub_eq_vsub_rev, neg_vsub_eq_vsub_rev]

private theorem mem_interior_of_normalize_balance (s : Triangle ℝ P) (p : P)
    (hn : ∀ i, p ≠ s.points i)
    (hb : NormedSpace.normalize (p -ᵥ s.points 0 : V) +
      NormedSpace.normalize (p -ᵥ s.points 1 : V) +
      NormedSpace.normalize (p -ᵥ s.points 2 : V) = 0) : p ∈ s.interior := by
  let d : Fin 3 → V := fun i ↦ p -ᵥ s.points i
  let r : Fin 3 → ℝ := fun i ↦ ‖d i‖⁻¹
  have hr (i : Fin 3) : 0 < r i := inv_pos.mpr (norm_pos_iff.mpr (vsub_ne_zero.mpr (hn i)))
  let R := r 0 + r 1 + r 2
  have hR : 0 < R := add_pos (add_pos (hr 0) (hr 1)) (hr 2)
  let w (i : Fin 3) := R⁻¹ * r i
  have hw (i : Fin 3) : w i ∈ Set.Ioo 0 1 := by
    refine ⟨mul_pos (inv_pos.mpr hR) (hr i), ?_⟩
    have hi : r i < R := by
      have h₀ := hr 0
      have h₁ := hr 1
      have h₂ := hr 2
      fin_cases i
      · change r 0 < r 0 + r 1 + r 2
        linarith
      · change r 1 < r 0 + r 1 + r 2
        linarith
      · change r 2 < r 0 + r 1 + r 2
        linarith
    simpa only [w, inv_mul_cancel₀ hR.ne'] using mul_lt_mul_of_pos_left hi (inv_pos.mpr hR)
  have hsum : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_three]
    change R⁻¹ * r 0 + R⁻¹ * r 1 + R⁻¹ * r 2 = 1
    rw [← mul_add, ← mul_add, show r 0 + r 1 + r 2 = R from rfl, inv_mul_cancel₀ hR.ne']
  have hv : r 0 • d 0 + r 1 • d 1 + r 2 • d 2 = 0 := hb
  have hd : Finset.univ.weightedVSubOfPoint s.points p w = 0 := by
    rw [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    have hm (i : Fin 3) : (s.points i -ᵥ p : V) = -d i :=
      (neg_vsub_eq_vsub_rev p (s.points i)).symm
    rw [hm, hm, hm]
    simp only [w, smul_neg, ← neg_add, ← smul_smul, ← smul_add, hv, smul_zero, neg_zero]
  have he := Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
    (k := ℝ) (s := Finset.univ) w s.points hsum p
  rw [hd, zero_vadd] at he
  exact he ▸ (s.affineCombination_mem_interior_iff hsum).mpr hw

/-- In a real Euclidean affine space, vertex `0` of a nondegenerate
triangle minimizes the sum of distances to the vertices exactly when its angle is at least
`2π/3`. At or above that threshold, every other point has strictly greater sum. -/
theorem vertexDistanceSum_first_lt_iff_angle_ge_two_pi_over_three (s : Triangle ℝ P) :
    (∀ p : P, p ≠ s.points 0 → s.vertexDistanceSum (s.points 0) < s.vertexDistanceSum p) ↔
      2 * Real.pi / 3 ≤ ∠ (s.points 1) (s.points 0) (s.points 2) := by
  have h01 := s.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := s.independent.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  rw [← vertex_minimum_angle_criterion (s.points 0) (s.points 1) (s.points 2) h01 h02]
  change (∀ p, p ≠ s.points 0 → s.vertexDistanceSum (s.points 0) < s.vertexDistanceSum p) ↔
    (∀ p, s.vertexDistanceSum (s.points 0) ≤ s.vertexDistanceSum p)
  constructor
  · intro h p
    by_cases hp : p = s.points 0
    · rw [hp]
    · exact (h p hp).le
  · intro ha p hp
    refine lt_of_le_of_ne (ha p) fun he ↦ hp ?_
    have hpmin : ∀ q, s.vertexDistanceSum p ≤ s.vertexDistanceSum q := fun q ↦ he ▸ ha q
    exact vertexDistanceSum_le_iff_minimizer_unique s hpmin ha

/-- If vertex `i` of a nondegenerate triangle minimizes the sum of distances to the vertices,
then for the other two vertices `j` and `k` (with `i`, `j`, `k` pairwise distinct) the angle
at vertex `i` is at least `2π/3`. -/
private theorem two_pi_over_three_le_angle_of_vertex_minimizer (s : Triangle ℝ P)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hmin : ∀ q, s.vertexDistanceSum (s.points i) ≤ s.vertexDistanceSum q) :
    2 * Real.pi / 3 ≤ ∠ (s.points j) (s.points i) (s.points k) := by
  have hsum (q : P) : s.vertexDistanceSum q =
      dist q (s.points i) + dist q (s.points j) + dist q (s.points k) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [vertexDistanceSum] <;> ring
  refine (vertex_minimum_angle_criterion _ _ _ (s.independent.injective.ne hij)
    (s.independent.injective.ne hik)).mp fun q ↦ ?_
  simpa only [hsum] using hmin q

/-- If every angle of a nondegenerate triangle in a two-dimensional real Euclidean affine
space is less than `2π/3`, the sum of distances to the vertices has a unique global minimizer.
The minimizer lies in the interior and the three angles at it between the vertex rays are
all `2π/3`. -/
theorem existsUnique_fermatTorricelli_of_angles_lt [Fact (Module.finrank ℝ V = 2)]
    (s : Triangle ℝ P)
    (h0 : ∠ (s.points 1) (s.points 0) (s.points 2) < 2 * Real.pi / 3)
    (h1 : ∠ (s.points 2) (s.points 1) (s.points 0) < 2 * Real.pi / 3)
    (h2 : ∠ (s.points 0) (s.points 2) (s.points 1) < 2 * Real.pi / 3) :
    ∃! p : P, (∀ q, s.vertexDistanceSum p ≤ s.vertexDistanceSum q) ∧ p ∈ s.interior ∧
      ∠ (s.points 0) p (s.points 1) = 2 * Real.pi / 3 ∧
      ∠ (s.points 1) p (s.points 2) = 2 * Real.pi / 3 ∧
      ∠ (s.points 2) p (s.points 0) = 2 * Real.pi / 3 := by
  let _ : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ
    (Fact.out : Module.finrank ℝ V = 2)
  obtain ⟨p, hp, hu⟩ := s.existsUnique_vertexDistanceSum_minimizer
  have hn0 : p ≠ s.points 0 := fun he ↦ not_le.mpr h0
    (two_pi_over_three_le_angle_of_vertex_minimizer s (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (he ▸ hp))
  have hn1 : p ≠ s.points 1 := fun he ↦ not_le.mpr h1
    (two_pi_over_three_le_angle_of_vertex_minimizer s (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide) (he ▸ hp))
  have hn2 : p ≠ s.points 2 := fun he ↦ not_le.mpr h2
    (two_pi_over_three_le_angle_of_vertex_minimizer s (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide) (he ▸ hp))
  have hn : ∀ i, p ≠ s.points i := by intro i; fin_cases i <;> assumption
  have hb := normalize_vsub_balance s p hn0 hn1 hn2 hp
  let u : V := p -ᵥ s.points 0
  let v : V := p -ᵥ s.points 1
  let w : V := p -ᵥ s.points 2
  have hbal : NormedSpace.normalize u + NormedSpace.normalize v + NormedSpace.normalize w = 0 := hb
  have h12 : NormedSpace.normalize v + NormedSpace.normalize w + NormedSpace.normalize u = 0 := by
    rw [add_comm, ← add_assoc, hbal]
  have h20 : NormedSpace.normalize w + NormedSpace.normalize u + NormedSpace.normalize v = 0 := by
    rw [add_comm (NormedSpace.normalize w), add_assoc, add_comm (NormedSpace.normalize w),
      ← add_assoc, hbal]
  have h_ang (i j : Fin 3) : ∠ (s.points i) p (s.points j) =
      InnerProductGeometry.angle (p -ᵥ s.points i : V) (p -ᵥ s.points j : V) := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.angle_neg_neg (p -ᵥ s.points i : V)
      (p -ᵥ s.points j : V), neg_vsub_eq_vsub_rev, neg_vsub_eq_vsub_rev]
  refine ⟨p, ⟨hp, mem_interior_of_normalize_balance s p hn hb, ?_, ?_, ?_⟩, fun q hq ↦ hu q hq.1⟩
  · rw [h_ang]; exact angle_eq_two_pi_over_three_of_nonzero_balance
      (vsub_ne_zero.mpr hn0) (vsub_ne_zero.mpr hn1) (vsub_ne_zero.mpr hn2) hbal
  · rw [h_ang]; exact angle_eq_two_pi_over_three_of_nonzero_balance
      (vsub_ne_zero.mpr hn1) (vsub_ne_zero.mpr hn2) (vsub_ne_zero.mpr hn0) h12
  · rw [h_ang]; exact angle_eq_two_pi_over_three_of_nonzero_balance
      (vsub_ne_zero.mpr hn2) (vsub_ne_zero.mpr hn0) (vsub_ne_zero.mpr hn1) h20

end Affine.Simplex
