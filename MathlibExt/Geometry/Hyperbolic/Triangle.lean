/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.Isometry
public import MathlibExt.Geometry.Hyperbolic.Trigonometry
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Triangles in the hyperbolic plane

In the hyperboloid model of hyperbolic space (the upper sheet `lorentzForm x x = -1, x.1 > 0` of
Lorentzian space `ℝ × ℝⁿ`, time coordinate first, signature `(−, +, …, +)`), we prove:

* angles at the base point `(1, 0)` are Euclidean angles: `angle (ofSpace u) (origin n) (ofSpace v)`
  is the angle between `u` and `v` in `ℝⁿ`;
* **existence**: for all `α, β, γ > 0` with `α + β + γ < π` there is a nondegenerate triangle in the
  hyperbolic plane `Hyperboloid 2` with angles `α, β, γ`;
* **congruence**: in the hyperbolic plane, two nondegenerate triangles with the same side lengths,
  or with the same angles, are related by an isometry mapping each vertex to the corresponding
  vertex.

A triangle `p, q, r` is nondegenerate when `p ≠ q` and `r` does not lie in the real span of `p` and
`q` (equivalently, `r` is off the geodesic line through `p` and `q`); `angle q p r` is its angle at
`p`.

## Main declarations

* `MathlibExt.Hyperbolic.Hyperboloid.unitTangent_origin_ofSpace`, `dist_origin_ofSpace`,
  `angle_ofSpace_origin_ofSpace`.
* `Hyperboloid.exists_angle_eq_of_add_lt_pi`: triangles with prescribed angles.
* `Hyperboloid.exists_isometryEquiv_of_dist_eq`: side-side-side congruence in the hyperbolic
  plane.
* `Hyperboloid.dist_eq_of_angle_eq`: in any dimension, the angles of a nondegenerate triangle
  determine its sides; `Hyperboloid.exists_isometryEquiv_of_angle_eq`: angle-angle-angle congruence
  in the hyperbolic plane.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Section 3.5.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

noncomputable section

open Module Real

namespace MathlibExt.Hyperbolic.Hyperboloid

variable {n : ℕ}

/-! ### Angles at the base point -/

/-- For `u ≠ 0`, the unit tangent at the base point `(1, 0)` towards the point with space
coordinates `u` is the purely spatial vector `(0, u / ‖u‖)`. For `u = 0` that point is the base
point itself, and both sides are `0` (`unitTangent x x = 0`, and `‖0‖⁻¹ • 0 = 0`). -/
theorem unitTangent_origin_ofSpace (u : EuclideanSpace ℝ (Fin n)) :
    unitTangent (origin n) (ofSpace u) = (0, ‖u‖⁻¹ • u) := by
  have hd : Real.sinh (dist (origin n) (ofSpace u)) = ‖u‖ := by
    rw [sinh_dist_origin, coe_ofSpace]
  rw [unitTangent, hd, coe_ofSpace, coe_origin]
  ext
  · simp [lorentzForm_apply]
  · simp

/-- The distance from the base point `(1, 0)` to the point with space coordinates `u` is
`arsinh ‖u‖`. -/
theorem dist_origin_ofSpace (u : EuclideanSpace ℝ (Fin n)) :
    dist (origin n) (ofSpace u) = Real.arsinh ‖u‖ := by
  have h := sinh_dist_origin (ofSpace u)
  rw [coe_ofSpace] at h
  rw [← h, Real.arsinh_sinh]

/-- **Angles at the base point are Euclidean angles.** For `u, v ∈ ℝⁿ`, the angle at the base point
`(1, 0)` between the points with space coordinates `u` and `v` is the Euclidean angle between `u`
and `v` (both are `π / 2` if `u = 0` or `v = 0`). -/
theorem angle_ofSpace_origin_ofSpace (u v : EuclideanSpace ℝ (Fin n)) :
    angle (ofSpace u) (origin n) (ofSpace v) = InnerProductGeometry.angle u v := by
  rw [angle, unitTangent_origin_ofSpace, unitTangent_origin_ofSpace,
    InnerProductGeometry.angle, lorentzForm_apply]
  congr 1
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu' := norm_ne_zero_iff.mpr hu
  have hv' := norm_ne_zero_iff.mpr hv
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, mul_zero, sub_zero]
  field_simp

/-! ### Triangles with prescribed angles -/

private theorem one_lt_angle_ratio {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : α + β + γ < π) :
    1 < (Real.cos α * Real.cos β + Real.cos γ) / (Real.sin α * Real.sin β) := by
  have hp := mul_pos (Real.sin_pos_of_pos_of_lt_pi hα (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi hβ (by linarith))
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ α + β by linarith)
    (show π - γ ≤ π by linarith) (show α + β < π - γ by linarith)
  rw [Real.cos_pi_sub, Real.cos_add] at hc
  rw [one_lt_div hp]
  linarith

/-- The side opposite the third angle of a triangle with angles `α, β, γ`, from the second law of
cosines. -/
private def angleSide (α β γ : ℝ) : ℝ :=
  Real.arcosh ((Real.cos α * Real.cos β + Real.cos γ) / (Real.sin α * Real.sin β))

private theorem angleSide_pos {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : α + β + γ < π) : 0 < angleSide α β γ :=
  Real.arcosh_pos (one_lt_angle_ratio hα hβ hγ hs)

private theorem cosh_angleSide {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : α + β + γ < π) :
    Real.cosh (angleSide α β γ) =
      (Real.cos α * Real.cos β + Real.cos γ) / (Real.sin α * Real.sin β) :=
  Real.cosh_arcosh (one_lt_angle_ratio hα hβ hγ hs).le

private theorem sq_sinh_angleSide_mul {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : α + β + γ < π) :
    (Real.sinh (angleSide α β γ) * Real.sin α * Real.sin β) ^ 2 =
      Real.cos α ^ 2 + Real.cos β ^ 2 + Real.cos γ ^ 2 +
        2 * Real.cos α * Real.cos β * Real.cos γ - 1 := by
  have hsa := (Real.sin_pos_of_pos_of_lt_pi hα (by linarith)).ne'
  have hsb := (Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)).ne'
  calc _ = (Real.cosh (angleSide α β γ) ^ 2 - 1) * (Real.sin α * Real.sin β) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sinh_sq]
        ring
    _ = (Real.cos α * Real.cos β + Real.cos γ) ^ 2 - (Real.sin α * Real.sin β) ^ 2 := by
        rw [cosh_angleSide hα hβ hγ hs]
        field_simp
    _ = _ := by rw [mul_pow, Real.sin_sq α, Real.sin_sq β]; ring

private theorem sinh_angleSide_relation {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : α + β + γ < π) :
    Real.sinh (angleSide α γ β) * Real.sin γ = Real.sinh (angleSide α β γ) * Real.sin β := by
  have hs' : α + γ + β < π := by linarith
  have hsa := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsb := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hsg := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have hb := Real.sinh_pos_iff.mpr (angleSide_pos hα hγ hβ hs')
  have hc := Real.sinh_pos_iff.mpr (angleSide_pos hα hβ hγ hs)
  have hq : (Real.sinh (angleSide α γ β) * Real.sin α * Real.sin γ) ^ 2 =
      (Real.sinh (angleSide α β γ) * Real.sin α * Real.sin β) ^ 2 := by
    linear_combination sq_sinh_angleSide_mul hα hγ hβ hs' - sq_sinh_angleSide_mul hα hβ hγ hs
  have he := (sq_eq_sq₀ (mul_pos (mul_pos hb hsa) hsg).le
    (mul_pos (mul_pos hc hsa) hsb).le).mp hq
  apply mul_left_cancel₀ hsa.ne'
  linear_combination he

private theorem cosh_angleSide_relation {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : α + β + γ < π) :
    Real.cosh (angleSide α γ β) * Real.sin γ =
      Real.sin α * Real.cos β + Real.cos α * Real.cosh (angleSide α β γ) * Real.sin β := by
  have hs' : α + γ + β < π := by linarith
  have hsa := (Real.sin_pos_of_pos_of_lt_pi hα (by linarith)).ne'
  have hsb := (Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)).ne'
  have hsg := (Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)).ne'
  rw [cosh_angleSide hα hγ hβ hs', cosh_angleSide hα hβ hγ hs]
  field_simp
  ring_nf
  rw [Real.sin_sq α]
  ring

/-- The point `(cosh c, sinh c • e₀)` of the hyperbolic plane. -/
private def vertexOne (c : ℝ) : Hyperboloid 2 :=
  ofSpace (Real.sinh c • EuclideanSpace.single 0 1)

/-- The point `(cosh b, sinh b • (cos α • e₀ + sin α • e₁))` of the hyperbolic plane. -/
private def vertexTwo (b α : ℝ) : Hyperboloid 2 :=
  ofSpace (Real.sinh b • (Real.cos α • EuclideanSpace.single 0 1 +
    Real.sin α • EuclideanSpace.single 1 1))

private theorem norm_cos_sin (α : ℝ) :
    ‖(Real.cos α • EuclideanSpace.single 0 1 + Real.sin α • EuclideanSpace.single 1 1 :
      EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

private theorem dist_origin_vertexOne {c : ℝ} (hc : 0 < c) : dist (origin 2) (vertexOne c) = c := by
  rw [vertexOne, dist_origin_ofSpace, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.sinh_pos_iff.mpr hc), PiLp.norm_single, norm_one, mul_one,
    Real.arsinh_sinh]

private theorem dist_origin_vertexTwo {b : ℝ} (hb : 0 < b) (α : ℝ) :
    dist (origin 2) (vertexTwo b α) = b := by
  rw [vertexTwo, dist_origin_ofSpace, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.sinh_pos_iff.mpr hb), norm_cos_sin, mul_one, Real.arsinh_sinh]

private theorem angle_vertexOne_origin_vertexTwo {b c α : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hα : 0 ≤ α) (hαπ : α ≤ π) : angle (vertexOne c) (origin 2) (vertexTwo b α) = α := by
  have hsc := Real.sinh_pos_iff.mpr hc
  have hsb := Real.sinh_pos_iff.mpr hb
  have hw := norm_cos_sin α
  rw [vertexOne, vertexTwo, angle_ofSpace_origin_ofSpace,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hsc,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hsb, InnerProductGeometry.angle,
    PiLp.norm_single, norm_one, hw, mul_one, div_one]
  simp only [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left,
    PiLp.single_apply]
  norm_num
  exact Real.arccos_cos hα hαπ

private theorem vertexTwo_not_mem_span {b c α : ℝ} (hb : 0 < b) (hα : 0 < α) (hαπ : α < π) :
    (vertexTwo b α : Minkowski 2) ∉
      Submodule.span ℝ {(origin 2 : Minkowski 2), (vertexOne c : Minkowski 2)} := by
  intro hm
  obtain ⟨a, d, he⟩ := Submodule.mem_span_pair.mp hm
  have h1 : Real.sinh b * Real.sin α = 0 := by
    simpa [vertexOne, vertexTwo, coe_origin] using (congrArg (fun v : Minkowski 2 => v.2 1) he).symm
  rcases mul_eq_zero.mp h1 with h | h
  · exact (Real.sinh_pos_iff.mpr hb).ne' h
  · exact (Real.sin_pos_of_pos_of_lt_pi hα hαπ).ne' h

private theorem angle_eq_of_cos_eq {x y z : Hyperboloid n} {θ : ℝ} (hθ : 0 ≤ θ) (hθπ : θ ≤ π)
    (h : Real.cos (angle x y z) = Real.cos θ) : angle x y z = θ :=
  Real.injOn_cos ⟨angle_nonneg x y z, angle_le_pi x y z⟩ ⟨hθ, hθπ⟩ h

/-- **Triangles with prescribed angles.** For all `α, β, γ > 0` with `α + β + γ < π` there is a
nondegenerate triangle `p, q, r` in the hyperbolic plane (`p ≠ q` and `r ∉ span {p, q}`) whose
angles at `p`, `q` and `r` are `α`, `β` and `γ`. -/
theorem exists_angle_eq_of_add_lt_pi {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : α + β + γ < π) :
    ∃ p q r : Hyperboloid 2, p ≠ q ∧
      (r : Minkowski 2) ∉ Submodule.span ℝ {(p : Minkowski 2), (q : Minkowski 2)} ∧
      angle q p r = α ∧ angle p q r = β ∧ angle p r q = γ := by
  set c := angleSide α β γ
  set b := angleSide α γ β
  have hs' : α + γ + β < π := by linarith
  have hc : 0 < c := angleSide_pos hα hβ hγ hs
  have hb : 0 < b := angleSide_pos hα hγ hβ hs'
  have hαπ : α < π := by linarith
  have hβπ : β < π := by linarith
  have hγπ : γ < π := by linarith
  set p := origin 2
  set q := vertexOne c
  set r := vertexTwo b α
  have hpq_d : dist p q = c := dist_origin_vertexOne hc
  have hpq : p ≠ q := fun h => by
    rw [h, dist_self] at hpq_d
    exact hc.ne hpq_d
  have hr : (r : Minkowski 2) ∉ Submodule.span ℝ {(p : Minkowski 2), (q : Minkowski 2)} :=
    vertexTwo_not_mem_span hb hα hαπ
  obtain ⟨-, hqr, hpr⟩ : p ≠ q ∧ q ≠ r ∧ p ≠ r := by
    refine ⟨hpq, fun h => hr ?_, fun h => hr ?_⟩
    · rw [← h]; exact Submodule.subset_span (by simp)
    · rw [← h]; exact Submodule.subset_span (by simp)
  have hpr_d : dist p r = b := dist_origin_vertexTwo hb α
  have hαeq : angle q p r = α := angle_vertexOne_origin_vertexTwo hb hc hα.le hαπ.le
  set C := Real.cosh c
  set S := Real.sinh c
  set T := Real.cosh b
  set L := Real.sinh b
  set k := S * Real.sin α / Real.sin γ
  have hS : 0 < S := Real.sinh_pos_iff.mpr hc
  have hsg := Real.sin_pos_of_pos_of_lt_pi hγ hγπ
  have hk : 0 < k := div_pos (mul_pos hS (Real.sin_pos_of_pos_of_lt_pi hα hαπ)) hsg
  have hv := sinh_angleSide_relation hα hβ hγ hs
  have ht := cosh_angleSide_relation hα hβ hγ hs
  -- the coordinates of `r` after moving `q` to the base point
  have hX : C * L * Real.cos α - S * T = -k * Real.cos β := by
    apply mul_right_cancel₀ hsg.ne'
    calc _ = C * Real.cos α * (L * Real.sin γ) - S * (T * Real.sin γ) := by ring
      _ = -(S * Real.sin α * Real.cos β) := by rw [ht, hv]; ring
      _ = _ := by simp only [k]; field_simp
  have hY : L * Real.sin α = k * Real.sin β := by
    apply mul_right_cancel₀ hsg.ne'
    calc _ = Real.sin α * (L * Real.sin γ) := by ring
      _ = Real.sin α * (S * Real.sin β) := by rw [hv]
      _ = _ := by simp only [k]; field_simp
  have hA : Real.cosh (dist q r) = C * T - S * L * Real.cos α := by
    have h := law_cos q p r
    rwa [Hyperboloid.dist_comm q p, hpq_d, hpr_d, hαeq] at h
  have hCS : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq c
  have hTL : T ^ 2 - L ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq b
  have hnorm : Real.cosh (dist q r) ^ 2 - k ^ 2 = 1 := by
    have hid : (C * T - S * L * Real.cos α) ^ 2 - (C * L * Real.cos α - S * T) ^ 2 -
        (L * Real.sin α) ^ 2 = 1 := by
      linear_combination T ^ 2 * hCS - L ^ 2 * Real.cos α ^ 2 * hCS + hTL -
        L ^ 2 * Real.sin_sq_add_cos_sq α
    rw [← hA, hX, hY] at hid
    linear_combination hid + k ^ 2 * Real.sin_sq_add_cos_sq β
  have hsinh : Real.sinh (dist q r) = k := by
    refine (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr dist_nonneg) hk.le).mp ?_
    nlinarith [hnorm, Real.cosh_sq_sub_sinh_sq (dist q r)]
  have hβeq : angle p q r = β := by
    have h := sinh_mul_sinh_mul_cos_angle p q r
    rw [hpq_d, hsinh, hpr_d, hA] at h
    refine angle_eq_of_cos_eq hβ.le hβπ.le (mul_left_cancel₀ (mul_ne_zero hS.ne' hk.ne') ?_)
    rw [h]
    linear_combination T * hCS - S * hX
  have hγeq : angle p r q = γ := by
    have h := dual_law_cos hpq hqr hpr
    rw [hαeq, hβeq, hpq_d] at h
    have hd : Real.sin α * Real.sin β * C = Real.cos α * Real.cos β + Real.cos γ := by
      simp only [C, c]
      rw [cosh_angleSide hα hβ hγ hs]
      have hsa := (Real.sin_pos_of_pos_of_lt_pi hα hαπ).ne'
      have hsb := (Real.sin_pos_of_pos_of_lt_pi hβ hβπ).ne'
      field_simp
    exact angle_eq_of_cos_eq hγ.le hγπ.le (by linarith)
  exact ⟨p, q, r, hpq, hr, hαeq, hβeq, hγeq⟩

/-! ### Congruence -/

private theorem eq_of_smul_eq' {x y : Hyperboloid n} {t : ℝ}
    (he : t • (x : Minkowski n) = y) : x = y := by
  have hq : t ^ 2 = 1 := by
    have hy := lorentzForm_self_eq_neg_one y
    rw [← he] at hy
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, lorentzForm_self_eq_neg_one] at hy
    nlinarith
  have ht : t * (x : Minkowski n).1 = (y : Minkowski n).1 := by rw [← he]; rfl
  have hp : 0 < t := by
    by_contra h
    nlinarith [fst_pos x, fst_pos y, not_lt.mp h]
  have ht1 : t = 1 := by nlinarith
  exact ext (by rw [← he, ht1, one_smul])

private theorem linearIndependent_triangle {p q r : Hyperboloid n} (hpq : p ≠ q)
    (hr : (r : Minkowski n) ∉ Submodule.span ℝ {(p : Minkowski n), (q : Minkowski n)}) :
    LinearIndependent ℝ ![(r : Minkowski n), (p : Minkowski n), (q : Minkowski n)] := by
  rw [show ![(r : Minkowski n), (p : Minkowski n), (q : Minkowski n)] =
    Fin.cons (r : Minkowski n) ![(p : Minkowski n), (q : Minkowski n)] from rfl,
    linearIndependent_finCons]
  refine ⟨LinearIndependent.pair_iff.mpr fun s t hst => ?_, by simpa [Set.pair_comm] using hr⟩
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero] at hst
    refine ⟨?_, rfl⟩
    by_contra hs
    have h1 := congrArg Prod.fst hst
    simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1
    exact (mul_ne_zero hs (fst_pos p).ne') h1
  · exfalso
    have he : (-(s / t)) • (p : Minkowski n) = q := by
      have : (q : Minkowski n) = (-(s / t)) • (p : Minkowski n) + t⁻¹ • (s • p + t • q) := by
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul]
        module
      rw [this, hst, smul_zero, add_zero]
    exact hpq (eq_of_smul_eq' he)

/-- **Side-side-side congruence in the hyperbolic plane.** If `p, q, r` is a nondegenerate triangle
in `Hyperboloid 2` and `p', q', r'` are points with the same pairwise distances, there is an
isometry of the hyperbolic plane mapping `p, q, r` to `p', q', r'`. -/
theorem exists_isometryEquiv_of_dist_eq {p q r p' q' r' : Hyperboloid 2} (hpq : p ≠ q)
    (hr : (r : Minkowski 2) ∉ Submodule.span ℝ {(p : Minkowski 2), (q : Minkowski 2)})
    (h₁ : dist p q = dist p' q') (h₂ : dist q r = dist q' r') (h₃ : dist p r = dist p' r') :
    ∃ f : Hyperboloid 2 ≃ᵢ Hyperboloid 2, f p = p' ∧ f q = q' ∧ f r = r' := by
  have hli := linearIndependent_triangle hpq hr
  let B : Basis (Fin 3) ℝ (Minkowski 2) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [finrank_minkowski, Fintype.card_fin])
  have hB : ∀ i, B i = ![(r : Minkowski 2), (p : Minkowski 2), (q : Minkowski 2)] i :=
    fun i => by simp [B]
  let target : Fin 3 → Minkowski 2 := ![(r' : Minkowski 2), (p' : Minkowski 2), (q' : Minkowski 2)]
  let F := B.constr ℝ target
  have hF : ∀ i, F (B i) = target i := fun i => by simp [F]
  have hL : IsLorentzMap F := by
    have e₁ : dist q p = dist q' p' := by
      rw [Hyperboloid.dist_comm, h₁, Hyperboloid.dist_comm]
    have e₂ : dist r q = dist r' q' := by
      rw [Hyperboloid.dist_comm, h₂, Hyperboloid.dist_comm]
    have e₃ : dist r p = dist r' p' := by
      rw [Hyperboloid.dist_comm, h₃, Hyperboloid.dist_comm]
    refine (isLorentzMap_linearMap_iff B F).mpr fun i j => ?_
    rw [hF, hF, hB, hB]
    fin_cases i <;> fin_cases j <;>
      simp [target, lorentzForm_eq_neg_cosh_dist, h₁, h₂, h₃, e₁, e₂, e₃]
  have hFp : F p = p' := by simpa [hB, target] using hF 1
  have hFq : F q = q' := by simpa [hB, target] using hF 2
  have hFr : F r = r' := by simpa [hB, target] using hF 0
  have hpos : IsPositiveLorentzMap F := by
    rcases hL.isPositive_or_isNegative with h | h
    · exact h
    · have := (h.2 _ (isFutureTimelike p)).2
      rw [hFp] at this
      exact absurd (fst_pos p') (not_lt.mpr this.le)
  exact ⟨restrictIsometryEquiv hpos, ext hFp, ext hFq, ext hFr⟩

private theorem dist_eq_of_cosh_eq {x y x' y' : Hyperboloid n}
    (h : Real.cosh (dist x y) = Real.cosh (dist x' y')) : dist x y = dist x' y' := by
  have h1 := Real.cosh_le_cosh.mp h.le
  have h2 := Real.cosh_le_cosh.mp h.ge
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h1 h2
  linarith

/-- **The angles of a hyperbolic triangle determine its sides**, in every dimension: two
nondegenerate triangles `p, q, r` and `p', q', r'` with equal angles at corresponding vertices have
equal corresponding sides. It suffices to assume `p ≠ q` and that each third vertex lies outside
the real span of its first two vertices: `p' ≠ q'` follows from equality of the angles at `r` and
`r'`. -/
theorem dist_eq_of_angle_eq {p q r p' q' r' : Hyperboloid n} (hpq : p ≠ q)
    (hr : (r : Minkowski n) ∉ Submodule.span ℝ {(p : Minkowski n), (q : Minkowski n)})
    (hr' : (r' : Minkowski n) ∉ Submodule.span ℝ {(p' : Minkowski n), (q' : Minkowski n)})
    (h₁ : angle q p r = angle q' p' r') (h₂ : angle p q r = angle p' q' r')
    (h₃ : angle p r q = angle p' r' q') :
    dist p q = dist p' q' ∧ dist q r = dist q' r' ∧ dist p r = dist p' r' := by
  have distinct : ∀ {x y z : Hyperboloid n},
      (z : Minkowski n) ∉ Submodule.span ℝ {(x : Minkowski n), (y : Minkowski n)} →
        y ≠ z ∧ x ≠ z := fun {x y z} hz =>
    ⟨fun h => hz (h ▸ Submodule.subset_span (by simp)),
      fun h => hz (h ▸ Submodule.subset_span (by simp))⟩
  obtain ⟨hqr, hpr⟩ := distinct hr
  obtain ⟨hqr', hpr'⟩ := distinct hr'
  obtain ⟨sp, sq, sr⟩ := sin_angle_pos hpq hr
  have hpq' : p' ≠ q' := by
    intro heq
    rw [← heq] at h₃
    rw [h₃, angle_self_of_ne hpr', Real.sin_zero] at sr
    exact (lt_irrefl 0) sr
  obtain ⟨sp', sq', sr'⟩ := sin_angle_pos hpq' hr'
  refine ⟨dist_eq_of_cosh_eq ?_, dist_eq_of_cosh_eq ?_, dist_eq_of_cosh_eq ?_⟩
  · rw [cosh_dist_eq_of_angles hpq hqr hpr sp.ne' sq.ne',
      cosh_dist_eq_of_angles hpq' hqr' hpr' sp'.ne' sq'.ne', h₁, h₂, h₃]
  · have e := cosh_dist_eq_of_angles hqr hpr.symm hpq.symm
      (by rw [angle_comm]; exact sq.ne') (by rw [angle_comm]; exact sr.ne')
    have e' := cosh_dist_eq_of_angles hqr' hpr'.symm hpq'.symm
      (by rw [angle_comm]; exact sq'.ne') (by rw [angle_comm]; exact sr'.ne')
    rw [e, e', angle_comm r q p, angle_comm q r p, angle_comm r' q' p', angle_comm q' r' p', h₁,
      h₂, h₃]
  · have e := cosh_dist_eq_of_angles hpr hqr.symm hpq (by rw [angle_comm]; exact sp.ne') sr.ne'
    have e' := cosh_dist_eq_of_angles hpr' hqr'.symm hpq' (by rw [angle_comm]; exact sp'.ne')
      sr'.ne'
    rw [e, e', angle_comm r p q, angle_comm r' p' q', h₁, h₂, h₃]

/-- **Angle-angle-angle congruence in the hyperbolic plane.** Two nondegenerate triangles in
`Hyperboloid 2` with equal angles at corresponding vertices are related by an isometry of the
hyperbolic plane mapping each vertex to the corresponding vertex. -/
theorem exists_isometryEquiv_of_angle_eq {p q r p' q' r' : Hyperboloid 2} (hpq : p ≠ q)
    (hr : (r : Minkowski 2) ∉ Submodule.span ℝ {(p : Minkowski 2), (q : Minkowski 2)})
    (hr' : (r' : Minkowski 2) ∉ Submodule.span ℝ {(p' : Minkowski 2), (q' : Minkowski 2)})
    (h₁ : angle q p r = angle q' p' r') (h₂ : angle p q r = angle p' q' r')
    (h₃ : angle p r q = angle p' r' q') :
    ∃ f : Hyperboloid 2 ≃ᵢ Hyperboloid 2, f p = p' ∧ f q = q' ∧ f r = r' := by
  obtain ⟨d₁, d₂, d₃⟩ := dist_eq_of_angle_eq hpq hr hr' h₁ h₂ h₃
  exact exists_isometryEquiv_of_dist_eq hpq hr d₁ d₂ d₃

end MathlibExt.Hyperbolic.Hyperboloid
