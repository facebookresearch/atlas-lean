/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.Lorentzian
public import MathlibExt.Topology.MetricSpace.GeodesicSpace
import Mathlib.Tactic.Module

/-!
# The hyperboloid model of hyperbolic space

Hyperbolic `n`-space is modelled on the upper sheet of the hyperboloid in Lorentzian space
`Minkowski n = ℝ × ℝⁿ` (time coordinate first, Lorentz form `lorentzForm` of signature
`(−, +, …, +)`):
```
Hyperboloid n = {x | lorentzForm x x = -1 ∧ 0 < x.1},
```
the sheet on which the time coordinate `x.1` is positive. Its distance is
```
dist x y = arcosh (-lorentzForm x y),
```
which is well defined because `lorentzForm x y ≤ -1` on the hyperboloid (reverse Cauchy–Schwarz).
The triangle inequality follows from the Cauchy–Schwarz inequality for the Lorentz form on the
Lorentz-orthogonal complement of the middle point, which is positive definite.

The metric space structure is built so that its topology is the subspace topology inherited from
`ℝ × ℝⁿ`; projecting to the space coordinates is a homeomorphism onto `ℝⁿ`, and closed balls are
compact, so the hyperboloid is a proper metric space. For a point `x` and a unit space-like vector
`u` Lorentz-orthogonal to `x`, the curve `t ↦ cosh t • x + sinh t • u` is an isometric embedding of
the real line, and every two distinct points lie on such a line, so the hyperboloid is a geodesic
space.

## Main declarations

* `MathlibExt.Hyperbolic.Hyperboloid n`: the upper sheet of the hyperboloid, with the coercion
  `Hyperboloid.toMinkowski` to `ℝ × ℝⁿ` (`Hyperboloid.coe_inj`) and its `MetricSpace` instance;
  `Hyperboloid.dist_eq`, `Hyperboloid.cosh_dist`, and
  `Hyperboloid.lorentzForm_le_neg_one` (`lorentzForm x y ≤ -1`, with equality iff `x = y`:
  `Hyperboloid.lorentzForm_eq_neg_one_iff`).
* `Hyperboloid.isOpen_subspace_iff_dist`, `Hyperboloid.isEmbedding_coe`: the metric topology is the
  subspace topology, so the inclusion into `ℝ × ℝⁿ` is a topological embedding.
* `Hyperboloid.spaceHomeomorph`: the hyperboloid is homeomorphic to `ℝⁿ` by forgetting the time
  coordinate; `Hyperboloid.instProperSpace`.
* `Hyperboloid.origin`, `Hyperboloid.cosh_dist_origin`: the base point `(1, 0)`, and
  `cosh (dist origin x) = x.1`.
* `Hyperboloid.geodesicLine`, `Hyperboloid.isometry_geodesicLine`: the lines
  `t ↦ cosh t • x + sinh t • u`.
* `Hyperboloid.unitTangent y x`: the unit tangent at `y` towards `x`, with
  `Hyperboloid.geodesicLine_unitTangent` (the line from `y` through `x`) and
  `Hyperboloid.sinh_mul_sinh_mul_lorentzForm_unitTangent`.
* `Hyperboloid.isGeodesicSpace`: the hyperboloid is a geodesic metric space.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Chapter 3.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open Real

namespace MathlibExt.Hyperbolic

/-- **The hyperboloid model of hyperbolic `n`-space.** The upper sheet
`{x ∈ ℝ × ℝⁿ | lorentzForm x x = -1, x.1 > 0}` of the two-sheeted hyperboloid in Lorentzian space
(time coordinate first, signature `(−, +, …, +)`). It carries the metric
`dist x y = arcosh (-lorentzForm x y)` and the subspace topology. -/
def Hyperboloid (n : ℕ) : Type := {x : Minkowski n // lorentzForm x x = -1 ∧ 0 < x.1}

namespace Hyperboloid

variable {n : ℕ}

/-- A point of the hyperboloid as a vector of Lorentzian space `ℝ × ℝⁿ`. -/
@[coe] def toMinkowski (x : Hyperboloid n) : Minkowski n := x.1

instance : CoeOut (Hyperboloid n) (Minkowski n) := ⟨toMinkowski⟩

theorem coe_injective : Function.Injective ((↑) : Hyperboloid n → Minkowski n) :=
  Subtype.val_injective

@[simp, norm_cast]
theorem coe_inj {x y : Hyperboloid n} : (x : Minkowski n) = y ↔ x = y :=
  coe_injective.eq_iff

@[ext]
theorem ext {x y : Hyperboloid n} (h : (x : Minkowski n) = y) : x = y := coe_injective h

@[simp]
theorem coe_mk (x : Minkowski n) (hx : lorentzForm x x = -1 ∧ 0 < x.1) :
    ((⟨x, hx⟩ : Hyperboloid n) : Minkowski n) = x :=
  rfl

@[simp]
theorem lorentzForm_self_eq_neg_one (x : Hyperboloid n) : lorentzForm (x : Minkowski n) x = -1 :=
  x.2.1

theorem fst_pos (x : Hyperboloid n) : 0 < (x : Minkowski n).1 := x.2.2

theorem isFutureTimelike (x : Hyperboloid n) : IsFutureTimelike (x : Minkowski n) :=
  ⟨by rw [IsTimelike, lorentzForm_self_eq_neg_one]; norm_num, fst_pos x⟩

private theorem timeNorm_eq_one (x : Hyperboloid n) : timeNorm (x : Minkowski n) = 1 := by
  rw [timeNorm, lorentzForm_self_eq_neg_one, neg_neg, Real.sqrt_one]

/-- The Lorentz product of two points of the hyperboloid is at most `-1`. -/
theorem lorentzForm_le_neg_one (x y : Hyperboloid n) :
    lorentzForm (x : Minkowski n) y ≤ -1 := by
  simpa [timeNorm_eq_one] using (isFutureTimelike x).lorentzForm_le (isFutureTimelike y)

/-- The time coordinate of a point of the hyperboloid is `√(1 + ‖x.2‖²)`. -/
theorem fst_eq (x : Hyperboloid n) : (x : Minkowski n).1 = √(1 + ‖(x : Minkowski n).2‖ ^ 2) := by
  have hs := lorentzForm_self_eq_neg_one x
  rw [MathlibExt.Hyperbolic.lorentzForm_self] at hs
  rw [show 1 + ‖(x : Minkowski n).2‖ ^ 2 = (x : Minkowski n).1 ^ 2 by linarith,
    Real.sqrt_sq (fst_pos x).le]

theorem one_le_fst (x : Hyperboloid n) : 1 ≤ (x : Minkowski n).1 := by
  rw [fst_eq]
  exact Real.one_le_sqrt.mpr (by nlinarith [norm_nonneg (x : Minkowski n).2])

theorem norm_snd_le_fst (x : Hyperboloid n) : ‖(x : Minkowski n).2‖ ≤ (x : Minkowski n).1 :=
  ((isFutureTimelike_iff _).mp (isFutureTimelike x)).le

/-! ### The distance -/

/-- The hyperbolic distance `arcosh (-lorentzForm x y)` between two points of the hyperboloid. -/
instance instDist (n : ℕ) : Dist (Hyperboloid n) :=
  ⟨fun x y => Real.arcosh (-lorentzForm (x : Minkowski n) y)⟩

/-- The hyperbolic distance on the hyperboloid is `arcosh (-lorentzForm x y)`. -/
theorem dist_eq (x y : Hyperboloid n) :
    dist x y = Real.arcosh (-lorentzForm (x : Minkowski n) y) := rfl

private theorem dist_nonneg' (x y : Hyperboloid n) : 0 ≤ dist x y :=
  Real.arcosh_nonneg (by linarith [lorentzForm_le_neg_one x y])

/-- The hyperbolic cosine of the distance between two points of the hyperboloid is minus their
Lorentz product. -/
theorem cosh_dist (x y : Hyperboloid n) :
    Real.cosh (dist x y) = -lorentzForm (x : Minkowski n) y :=
  Real.cosh_arcosh (by linarith [lorentzForm_le_neg_one x y])

protected theorem dist_comm (x y : Hyperboloid n) : dist x y = dist y x := by
  simp only [dist_eq, lorentzForm_comm (x : Minkowski n)]

protected theorem dist_self (x : Hyperboloid n) : dist x x = 0 := by
  rw [dist_eq, lorentzForm_self_eq_neg_one, neg_neg]
  simp

/-- Two points of the hyperboloid have Lorentz product `-1` iff they are equal. -/
theorem lorentzForm_eq_neg_one_iff (x y : Hyperboloid n) :
    lorentzForm (x : Minkowski n) y = -1 ↔ x = y := by
  constructor
  · intro h
    have ho : lorentzForm (x : Minkowski n) ((x : Minkowski n) - (y : Minkowski n)) = 0 := by
      rw [map_sub, lorentzForm_self_eq_neg_one, h, sub_self]
    have hs : lorentzForm ((x : Minkowski n) - (y : Minkowski n))
        ((x : Minkowski n) - (y : Minkowski n)) = 0 := by
      simp only [map_sub, LinearMap.sub_apply, lorentzForm_self_eq_neg_one, h,
        lorentzForm_comm (y : Minkowski n) x]
      ring
    exact ext (sub_eq_zero.mp ((isFutureTimelike x).1.eq_zero_of_orthogonal ho hs))
  · rintro rfl
    exact lorentzForm_self_eq_neg_one x

protected theorem dist_eq_zero_iff (x y : Hyperboloid n) : dist x y = 0 ↔ x = y := by
  rw [dist_eq, Real.arcosh_eq_zero_iff (by linarith [lorentzForm_le_neg_one x y]),
    ← lorentzForm_eq_neg_one_iff]
  constructor <;> intro h <;> linarith

/-- The component of `x` Lorentz-orthogonal to the point `y` of the hyperboloid. -/
private def tangentComponent (y x : Hyperboloid n) : Minkowski n :=
  (x : Minkowski n) + lorentzForm (x : Minkowski n) y • (y : Minkowski n)

private theorem lorentzForm_tangentComponent (y x : Hyperboloid n) :
    lorentzForm (y : Minkowski n) (tangentComponent y x) = 0 := by
  simp only [tangentComponent, map_add, map_smul, smul_eq_mul, lorentzForm_self_eq_neg_one,
    lorentzForm_comm (y : Minkowski n) x]
  ring

private theorem lorentzForm_tangentComponent_self (y x : Hyperboloid n) :
    lorentzForm (tangentComponent y x) (tangentComponent y x) = Real.sinh (dist x y) ^ 2 := by
  have hc := cosh_dist x y
  have hs := Real.cosh_sq_sub_sinh_sq (dist x y)
  simp only [tangentComponent, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, lorentzForm_self_eq_neg_one, lorentzForm_comm (y : Minkowski n) x]
  rw [hc] at hs
  nlinarith

private theorem lorentzForm_tangentComponent_tangentComponent (y x z : Hyperboloid n) :
    lorentzForm (tangentComponent y x) (tangentComponent y z) =
      lorentzForm (x : Minkowski n) z +
        lorentzForm (x : Minkowski n) y * lorentzForm (y : Minkowski n) z := by
  simp only [tangentComponent, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, lorentzForm_self_eq_neg_one, lorentzForm_comm (z : Minkowski n) y]
  ring

protected theorem dist_triangle (x y z : Hyperboloid n) : dist x z ≤ dist x y + dist y z := by
  have hc := (isFutureTimelike y).1.abs_lorentzForm_le_of_orthogonal
    (lorentzForm_tangentComponent y x) (lorentzForm_tangentComponent y z)
  rw [lorentzForm_tangentComponent_tangentComponent, lorentzForm_tangentComponent_self,
    lorentzForm_tangentComponent_self,
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (dist_nonneg' x y)),
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (dist_nonneg' z y)), Hyperboloid.dist_comm z y] at hc
  have hb := neg_abs_le (lorentzForm (x : Minkowski n) z +
    lorentzForm (x : Minkowski n) y * lorentzForm (y : Minkowski n) z)
  have hcosh : Real.cosh (dist x z) ≤ Real.cosh (dist x y + dist y z) := by
    rw [Real.cosh_add, cosh_dist, cosh_dist, cosh_dist]
    nlinarith
  have h := Real.cosh_le_cosh.mp hcosh
  rwa [abs_of_nonneg (dist_nonneg' x z),
    abs_of_nonneg (add_nonneg (dist_nonneg' x y) (dist_nonneg' y z))] at h

/-! ### The metric topology is the subspace topology -/

section Topology

/-- The subspace topology from `ℝ × ℝⁿ`, used here before the metric is defined. -/
private local instance subspaceTopology : TopologicalSpace (Hyperboloid n) :=
  instTopologicalSpaceSubtype

private theorem norm_le_of_orthogonal (x : Hyperboloid n) {v : Minkowski n}
    (ho : lorentzForm (x : Minkowski n) v = 0) :
    ‖v‖ ≤ (x : Minkowski n).1 * √(lorentzForm v v) := by
  have hx : ‖(x : Minkowski n).2‖ ^ 2 = (x : Minkowski n).1 ^ 2 - 1 := by
    have h := lorentzForm_self_eq_neg_one x
    rw [MathlibExt.Hyperbolic.lorentzForm_self] at h
    linarith
  have horth : inner ℝ (x : Minkowski n).2 v.2 = (x : Minkowski n).1 * v.1 := by
    rw [lorentzForm_apply, sub_eq_zero] at ho
    exact ho
  have hc : ((x : Minkowski n).1 * v.1) ^ 2 ≤ ‖(x : Minkowski n).2‖ ^ 2 * ‖v.2‖ ^ 2 := by
    rw [← horth]
    calc (inner ℝ (x : Minkowski n).2 v.2) ^ 2 = |inner ℝ (x : Minkowski n).2 v.2| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (‖(x : Minkowski n).2‖ * ‖v.2‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖(x : Minkowski n).2‖ ^ 2 * ‖v.2‖ ^ 2 := by ring
  rw [hx] at hc
  have hq := (isFutureTimelike x).1.lorentzForm_self_nonneg_of_orthogonal ho
  have hv := MathlibExt.Hyperbolic.lorentzForm_self v
  have hs := Real.sq_sqrt hq
  have hn : 0 ≤ (x : Minkowski n).1 * √(lorentzForm v v) :=
    mul_nonneg (fst_pos x).le (Real.sqrt_nonneg _)
  have hsq : ((x : Minkowski n).1 * √(lorentzForm v v)) ^ 2 =
      (x : Minkowski n).1 ^ 2 * lorentzForm v v := by
    rw [mul_pow, hs]
  have hone := one_le_fst x
  have htime : |v.1| ≤ (x : Minkowski n).1 * √(lorentzForm v v) := by
    nlinarith [sq_abs v.1, sq_nonneg ‖v.2‖]
  have hspace : ‖v.2‖ ≤ (x : Minkowski n).1 * √(lorentzForm v v) := by
    nlinarith [norm_nonneg v.2]
  simpa only [Prod.norm_def, Real.norm_eq_abs] using max_le htime hspace

private theorem norm_sub_le (x y : Hyperboloid n) :
    ‖(y : Minkowski n) - x‖ ≤ (x : Minkowski n).1 * Real.sinh (dist y x) +
      (Real.cosh (dist y x) - 1) * ‖(x : Minkowski n)‖ := by
  have he : (y : Minkowski n) - x = tangentComponent x y +
      (Real.cosh (dist y x) - 1) • (x : Minkowski n) := by
    rw [tangentComponent, cosh_dist, lorentzForm_comm (y : Minkowski n) x]
    module
  have ht := norm_le_of_orthogonal x (lorentzForm_tangentComponent x y)
  rw [lorentzForm_tangentComponent_self,
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (dist_nonneg' y x))] at ht
  rw [he]
  calc _ ≤ ‖tangentComponent x y‖ + ‖(Real.cosh (dist y x) - 1) • (x : Minkowski n)‖ :=
        norm_add_le _ _
    _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
        exact add_le_add ht le_rfl

private theorem exists_dist_lt_imp (x : Hyperboloid n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : Hyperboloid n, dist x y < δ → ‖(y : Minkowski n) - x‖ < ε := by
  let bound := fun t : ℝ =>
    (x : Minkowski n).1 * Real.sinh t + (Real.cosh t - 1) * ‖(x : Minkowski n)‖
  have hc : Continuous bound := by dsimp [bound]; fun_prop
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hd : dist (dist y x) (0 : ℝ) < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg' y x), Hyperboloid.dist_comm y x]
  have hb := hlocal hd
  have hz : bound 0 = 0 := by simp [bound]
  rw [hz, Real.dist_eq, sub_zero] at hb
  exact lt_of_le_of_lt (norm_sub_le x y) (lt_of_le_of_lt (le_abs_self _) hb)

private theorem continuous_dist' (x : Hyperboloid n) : Continuous (dist x) := by
  have hc : Continuous (fun y : Hyperboloid n => -lorentzForm (x : Minkowski n) y) := by
    simp only [lorentzForm_apply]
    change Continuous (fun y : {x : Minkowski n // lorentzForm x x = -1 ∧ 0 < x.1} =>
      -(inner ℝ (x : Minkowski n).2 y.1.2 - (x : Minkowski n).1 * y.1.1))
    fun_prop
  exact Real.continuousOn_arcosh.comp_continuous hc
    (fun y => show 1 ≤ -lorentzForm (x : Minkowski n) y by linarith [lorentzForm_le_neg_one x y])

/-- A set is open in the subspace topology of `ℝ × ℝⁿ` iff it contains a ball of the hyperbolic
distance around each of its points. -/
theorem isOpen_subspace_iff_dist (s : Set (Hyperboloid n)) :
    @IsOpen _ instTopologicalSpaceSubtype s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, dist x y < ε → y ∈ s := by
  change @IsOpen (Hyperboloid n) subspaceTopology s ↔ _
  constructor
  · intro hs x hx
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ht _ hx
    obtain ⟨δ, hδ, hbound⟩ := exists_dist_lt_imp x hε
    refine ⟨δ, hδ, fun y hy => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact hbound y hy
  · intro hs
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx
    have ho : IsOpen {y : Hyperboloid n | dist x y < ε} :=
      isOpen_lt (continuous_dist' x) continuous_const
    have hm : x ∈ {y : Hyperboloid n | dist x y < ε} := by
      simpa only [Set.mem_ofPred_eq, Hyperboloid.dist_self] using hε
    exact Filter.mem_of_superset (ho.mem_nhds hm) hball

end Topology

/-- **The hyperbolic metric.** The distance between two points of the hyperboloid is
`arcosh (-lorentzForm x y)` (see `Hyperboloid.dist_eq`); the topology of this metric is the
subspace topology of `ℝ × ℝⁿ` (see `Hyperboloid.isEmbedding_coe`). -/
instance instMetricSpace (n : ℕ) : MetricSpace (Hyperboloid n) :=
  @MetricSpace.ofDistTopology _ instTopologicalSpaceSubtype dist Hyperboloid.dist_self
    Hyperboloid.dist_comm Hyperboloid.dist_triangle isOpen_subspace_iff_dist
    (fun x y h => (Hyperboloid.dist_eq_zero_iff x y).mp h)

theorem sinh_dist_sq (x y : Hyperboloid n) :
    Real.sinh (dist x y) ^ 2 = lorentzForm (x : Minkowski n) y ^ 2 - 1 := by
  have h := Real.cosh_sq_sub_sinh_sq (dist x y)
  rw [cosh_dist] at h
  nlinarith

/-- The inclusion of the hyperboloid into `ℝ × ℝⁿ` is a topological embedding. -/
theorem isEmbedding_coe : Topology.IsEmbedding ((↑) : Hyperboloid n → Minkowski n) :=
  Topology.IsEmbedding.subtypeVal

theorem continuous_coe : Continuous ((↑) : Hyperboloid n → Minkowski n) :=
  isEmbedding_coe.continuous

/-! ### The space coordinates -/

/-- The point `(√(1 + ‖u‖²), u)` of the hyperboloid with space coordinates `u ∈ ℝⁿ`. -/
def ofSpace (u : EuclideanSpace ℝ (Fin n)) : Hyperboloid n :=
  ⟨(√(1 + ‖u‖ ^ 2), u), by
    rw [MathlibExt.Hyperbolic.lorentzForm_self, Real.sq_sqrt (by positivity)]
    ring, Real.sqrt_pos.mpr (by positivity)⟩

@[simp]
theorem coe_ofSpace (u : EuclideanSpace ℝ (Fin n)) :
    (ofSpace u : Minkowski n) = (√(1 + ‖u‖ ^ 2), u) := rfl

/-- **The hyperboloid is homeomorphic to `ℝⁿ`**, by forgetting the time coordinate; the inverse
is `ofSpace`. -/
def spaceHomeomorph (n : ℕ) : Hyperboloid n ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun x := (x : Minkowski n).2
  invFun := ofSpace
  left_inv x := ext (Prod.ext (fst_eq x).symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_coe
  continuous_invFun := by
    apply Continuous.subtype_mk
    change Continuous (fun u : EuclideanSpace ℝ (Fin n) => (√(1 + ‖u‖ ^ 2), u))
    fun_prop

/-- The base point `(1, 0)` of the hyperboloid. -/
def origin (n : ℕ) : Hyperboloid n := ofSpace 0

@[simp]
theorem coe_origin : (origin n : Minkowski n) = (1, 0) := by
  simp [origin]

/-- The hyperbolic cosine of the distance from the base point `(1, 0)` to `x` is the time
coordinate of `x`. -/
theorem cosh_dist_origin (x : Hyperboloid n) :
    Real.cosh (dist (origin n) x) = (x : Minkowski n).1 := by
  rw [cosh_dist, coe_origin]
  simp [lorentzForm_apply]

/-- The hyperbolic sine of the distance from the base point `(1, 0)` to `x` is the Euclidean norm of
the space coordinates of `x`. -/
theorem sinh_dist_origin (x : Hyperboloid n) :
    Real.sinh (dist (origin n) x) = ‖(x : Minkowski n).2‖ := by
  have hsq := sinh_dist_sq (origin n) x
  have hs := lorentzForm_self_eq_neg_one x
  rw [MathlibExt.Hyperbolic.lorentzForm_self] at hs
  rw [coe_origin] at hsq
  simp only [lorentzForm_apply, inner_zero_left, one_mul, zero_sub, neg_sq] at hsq
  have hnn : 0 ≤ Real.sinh (dist (origin n) x) := Real.sinh_nonneg_iff.mpr dist_nonneg
  have h : Real.sinh (dist (origin n) x) ^ 2 = ‖(x : Minkowski n).2‖ ^ 2 := by linarith
  exact (sq_eq_sq₀ hnn (norm_nonneg _)).mp h

/-- Closed balls of the hyperboloid are compact. -/
theorem isCompact_closedBall (c : Hyperboloid n) (r : ℝ) : IsCompact (Metric.closedBall c r) := by
  let e := spaceHomeomorph n
  let K : Set (EuclideanSpace ℝ (Fin n)) := e.symm ⁻¹' Metric.closedBall c r
  have hclosed : IsClosed K := Metric.isClosed_closedBall.preimage e.symm.continuous
  have hsub : K ⊆ Metric.closedBall 0 (Real.cosh (dist (origin n) c + |r|)) := by
    intro u hu
    change dist (ofSpace u) c ≤ r at hu
    rw [mem_closedBall_zero_iff]
    have hd : dist (origin n) (ofSpace u) ≤ dist (origin n) c + |r| := by
      linarith [dist_triangle (origin n) c (ofSpace u), dist_comm c (ofSpace u), le_abs_self r]
    have hcosh : Real.cosh (dist (origin n) (ofSpace u)) ≤
        Real.cosh (dist (origin n) c + |r|) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
        abs_of_nonneg (add_nonneg dist_nonneg (abs_nonneg r))]
      exact hd
    rw [cosh_dist_origin] at hcosh
    exact (norm_snd_le_fst (ofSpace u)).trans hcosh
  have hK : IsCompact K := (ProperSpace.isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  have he : e.symm '' K = Metric.closedBall c r := e.symm.image_preimage _
  rw [← he]
  exact hK.image e.symm.continuous

/-- The hyperboloid is a proper metric space. -/
instance instProperSpace (n : ℕ) : ProperSpace (Hyperboloid n) :=
  ⟨isCompact_closedBall⟩

/-! ### Geodesic lines -/

/-- The point `cosh t • x + sinh t • u` of the hyperboloid, for a point `x` and a vector `u` with
`lorentzForm x u = 0` and `lorentzForm u u = 1`. -/
def geodesicLine (x : Hyperboloid n) (u : Minkowski n) (hxu : lorentzForm (x : Minkowski n) u = 0)
    (hu : lorentzForm u u = 1) (t : ℝ) : Hyperboloid n :=
  ⟨Real.cosh t • (x : Minkowski n) + Real.sinh t • u, by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      lorentzForm_self_eq_neg_one, hu, hxu, lorentzForm_comm u (x : Minkowski n)]
    nlinarith [Real.cosh_sq_sub_sinh_sq t], by
    have ht : IsTimelike (Real.cosh t • (x : Minkowski n) + Real.sinh t • u) := by
      simp only [IsTimelike, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, lorentzForm_self_eq_neg_one, hu, hxu, lorentzForm_comm u (x : Minkowski n)]
      nlinarith [Real.cosh_sq_sub_sinh_sq t]
    refine ((isFutureTimelike x).isFutureTimelike_of_lorentzForm_neg ht ?_).2
    simp only [map_add, map_smul, smul_eq_mul, lorentzForm_self_eq_neg_one, hxu]
    linarith [Real.cosh_pos t]⟩

@[simp]
theorem coe_geodesicLine (x : Hyperboloid n) (u : Minkowski n)
    (hxu : lorentzForm (x : Minkowski n) u = 0) (hu : lorentzForm u u = 1) (t : ℝ) :
    (geodesicLine x u hxu hu t : Minkowski n) = Real.cosh t • (x : Minkowski n) + Real.sinh t • u :=
  rfl

theorem geodesicLine_zero (x : Hyperboloid n) (u : Minkowski n)
    (hxu : lorentzForm (x : Minkowski n) u = 0) (hu : lorentzForm u u = 1) :
    geodesicLine x u hxu hu 0 = x := by
  ext1
  simp

/-- The points of a geodesic line at times `s` and `t` are at distance `|s - t|`. -/
theorem dist_geodesicLine (x : Hyperboloid n) (u : Minkowski n)
    (hxu : lorentzForm (x : Minkowski n) u = 0) (hu : lorentzForm u u = 1) (s t : ℝ) :
    dist (geodesicLine x u hxu hu s) (geodesicLine x u hxu hu t) = |s - t| := by
  have hform : lorentzForm (geodesicLine x u hxu hu s : Minkowski n) (geodesicLine x u hxu hu t) =
      -Real.cosh (s - t) := by
    simp only [coe_geodesicLine, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, lorentzForm_self_eq_neg_one, hu, hxu, lorentzForm_comm u (x : Minkowski n),
      Real.cosh_sub]
    ring
  rw [dist_eq, hform, neg_neg, ← Real.cosh_abs (s - t), Real.arcosh_cosh (abs_nonneg _)]

/-- **Geodesic lines.** For a point `x` of the hyperboloid and a vector `u` with
`lorentzForm x u = 0` and `lorentzForm u u = 1`, the curve `t ↦ cosh t • x + sinh t • u` is an
isometric embedding of `ℝ` into the hyperboloid. -/
theorem isometry_geodesicLine (x : Hyperboloid n) (u : Minkowski n)
    (hxu : lorentzForm (x : Minkowski n) u = 0) (hu : lorentzForm u u = 1) :
    Isometry (geodesicLine x u hxu hu) :=
  Isometry.of_dist_eq fun s t => by rw [dist_geodesicLine, Real.dist_eq]

/-! ### Unit tangents -/

/-- **Unit tangent.** For points `y, x` of the hyperboloid, `unitTangent y x` is the unit tangent
vector at `y` pointing towards `x`: the component `x + lorentzForm x y • y` of `x`
Lorentz-orthogonal to `y`, divided by `sinh (dist y x)`. It is always Lorentz-orthogonal to `y`;
for `x ≠ y` it has Lorentz square `1`, and the geodesic line from `y` with this initial vector
reaches `x` at time `dist y x`; for `x = y` it is `0`. -/
def unitTangent (y x : Hyperboloid n) : Minkowski n :=
  (Real.sinh (dist y x))⁻¹ •
    ((x : Minkowski n) + lorentzForm (x : Minkowski n) y • (y : Minkowski n))

private theorem unitTangent_eq (y x : Hyperboloid n) :
    unitTangent y x = (Real.sinh (dist x y))⁻¹ • tangentComponent y x := by
  rw [unitTangent, tangentComponent, Hyperboloid.dist_comm]

@[simp]
theorem unitTangent_self (x : Hyperboloid n) : unitTangent x x = 0 := by
  rw [unitTangent, Hyperboloid.dist_self, Real.sinh_zero, inv_zero, zero_smul]

theorem lorentzForm_unitTangent (y x : Hyperboloid n) :
    lorentzForm (y : Minkowski n) (unitTangent y x) = 0 := by
  rw [unitTangent_eq, map_smul, lorentzForm_tangentComponent, smul_zero]

theorem lorentzForm_unitTangent_self {y x : Hyperboloid n} (hxy : x ≠ y) :
    lorentzForm (unitTangent y x) (unitTangent y x) = 1 := by
  have hs := (Real.sinh_pos_iff.mpr (dist_pos.mpr hxy)).ne'
  rw [unitTangent_eq]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, lorentzForm_tangentComponent_self]
  field_simp

/-- The Lorentz product of two unit tangents at `y`, scaled by the hyperbolic sines of the
distances, is `lorentzForm x z + lorentzForm x y * lorentzForm y z`. -/
theorem sinh_mul_sinh_mul_lorentzForm_unitTangent (y x z : Hyperboloid n) :
    Real.sinh (dist x y) * Real.sinh (dist z y) *
        lorentzForm (unitTangent y x) (unitTangent y z) =
      lorentzForm (x : Minkowski n) z +
        lorentzForm (x : Minkowski n) y * lorentzForm (y : Minkowski n) z := by
  rw [← lorentzForm_tangentComponent_tangentComponent, unitTangent_eq, unitTangent_eq]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hx : x = y
  · subst hx
    have h0 : tangentComponent x x = 0 := by
      rw [tangentComponent, lorentzForm_self_eq_neg_one, neg_one_smul, add_neg_cancel]
    rw [h0, map_zero, LinearMap.zero_apply, mul_zero, mul_zero, mul_zero]
  by_cases hz : z = y
  · subst hz
    have h0 : tangentComponent z z = 0 := by
      rw [tangentComponent, lorentzForm_self_eq_neg_one, neg_one_smul, add_neg_cancel]
    rw [h0, map_zero, mul_zero, mul_zero, mul_zero]
  have hsx := (Real.sinh_pos_iff.mpr (dist_pos.mpr hx)).ne'
  have hsz := (Real.sinh_pos_iff.mpr (dist_pos.mpr hz)).ne'
  field_simp

/-- Unit tangents at a point have Lorentz product in `[-1, 1]`. -/
theorem abs_lorentzForm_unitTangent_le (y x z : Hyperboloid n) :
    |lorentzForm (unitTangent y x) (unitTangent y z)| ≤ 1 := by
  by_cases hx : x = y
  · subst hx; simp
  by_cases hz : z = y
  · subst hz; simp
  have hc := (isFutureTimelike y).1.abs_lorentzForm_le_of_orthogonal
    (lorentzForm_unitTangent y x) (lorentzForm_unitTangent y z)
  rwa [lorentzForm_unitTangent_self hx, lorentzForm_unitTangent_self hz, Real.sqrt_one,
    one_mul] at hc

/-- The point `x` is `cosh (dist y x) • y + sinh (dist y x) • unitTangent y x`. -/
theorem cosh_smul_add_sinh_smul_unitTangent (y x : Hyperboloid n) :
    Real.cosh (dist y x) • (y : Minkowski n) + Real.sinh (dist y x) • unitTangent y x = x := by
  by_cases hxy : x = y
  · subst hxy
    simp
  have hs := (Real.sinh_pos_iff.mpr (dist_pos.mpr (Ne.symm hxy))).ne'
  rw [unitTangent, smul_smul, mul_inv_cancel₀ hs, one_smul, lorentzForm_comm (x : Minkowski n) y,
    ← neg_neg (lorentzForm (y : Minkowski n) x), ← cosh_dist, neg_smul]
  abel

/-- **The geodesic line towards a point.** For distinct points `x, y`, the geodesic line from `y`
with initial vector `unitTangent y x` reaches `x` at time `dist y x`. -/
theorem geodesicLine_unitTangent {y x : Hyperboloid n} (hxy : x ≠ y) :
    geodesicLine y (unitTangent y x) (lorentzForm_unitTangent y x)
      (lorentzForm_unitTangent_self hxy) (dist y x) = x :=
  ext (cosh_smul_add_sinh_smul_unitTangent y x)

/-- **Lines through two points.** For distinct points `x, y` of the hyperboloid there is a unit
vector `u` Lorentz-orthogonal to `x` whose geodesic line passes through `y` at time `dist x y`. -/
theorem exists_geodesicLine {x y : Hyperboloid n} (hxy : x ≠ y) :
    ∃ (u : Minkowski n) (hxu : lorentzForm (x : Minkowski n) u = 0)
      (hu : lorentzForm u u = 1), geodesicLine x u hxu hu (dist x y) = y :=
  ⟨_, _, _, geodesicLine_unitTangent (Ne.symm hxy)⟩

/-- **The hyperboloid is a geodesic metric space**: any two points are joined by a geodesic
segment (for distinct points, a piece of a geodesic line). -/
theorem isGeodesicSpace (n : ℕ) : Metric.IsGeodesicSpace (Hyperboloid n) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    refine ⟨fun _ => x, rfl, rfl, fun s hs t ht => ?_⟩
    simp only [dist_self, Set.Icc_self, Set.mem_singleton_iff] at hs ht
    simp [hs, ht]
  · obtain ⟨u, hxu, hu, hy⟩ := exists_geodesicLine hxy
    exact ⟨geodesicLine x u hxu hu, geodesicLine_zero x u hxu hu, hy,
      fun s _ t _ => dist_geodesicLine x u hxu hu s t⟩

end Hyperboloid

end MathlibExt.Hyperbolic
