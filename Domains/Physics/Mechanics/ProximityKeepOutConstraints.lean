/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import MathlibExt.Analysis.QuaternionRotation

/-!
# Keep-out zone, docking corridor and attitude keep-out cone constraints

The three geometric constraints of spacecraft proximity operations, for a chaser with
target-relative position `r ∈ ℝ³` and body-to-inertial attitude matrix `R ∈ SO(3)`, and the
convexity facts about them.

* `losCorridor`: the line-of-sight docking corridor
  `‖(I₃ - ê ê ᵀ)(r - r_port)‖₂ ≤ tan γ · êᵀ (r - r_port)`. It is convex
  (`convex_losCorridor`), a cone with apex `r_port` (`add_smul_sub_mem_losCorridor`), and for
  `γ ∈ (0, π/2)` it forces `êᵀ (r - r_port) ≥ 0` (`dotProduct_nonneg_of_mem_losCorridor`).
* `kozFunction`, `kozEllipsoid`, `kozFeasible`: the ellipsoidal keep-out zone
  `g_koz(r) = 1 - (r - r₀)ᵀ Q (r - r₀) ≤ 0`, the complement of the open ellipsoid
  `ℰ(r₀, Q)` (`kozFeasible_eq_compl`). For `Q ≻ 0`, `g_koz` is strictly concave
  (`strictConcaveOn_kozFunction`) and the feasible set is closed (`isClosed_kozFeasible`) and not
  convex (`not_convex_kozFeasible`).
* `attitudeKeepOut`, `attitudeKeepOutQuat`: the attitude keep-out cone `n_sᵀ R n_b ≤ cos θ_ko`,
  as a set of rotation matrices and as a set of unit quaternions. It says that the angle between
  `R n_b` and `n_s` is at least `θ_ko` (`mem_attitudeKeepOut_iff_le_arccos`), that is, `R n_b`
  lies outside an open spherical cap (`mem_attitudeKeepOut_iff_notMem_openCap`); it is not
  convex in `R` (`not_convex_attitudeKeepOut`) nor in unit-quaternion coordinates
  (`not_convex_attitudeKeepOutQuat`).

Vectors of `ℝ³` are functions `Fin 3 → ℝ`, matrices act by `Matrix.mulVec`, `vᵀ w` is
`v ⬝ᵥ w`, and `‖v‖₂` is the norm of `WithLp.toLp 2 v` in `EuclideanSpace ℝ (Fin 3)`. Unit
quaternions act through `QuaternionRotation.rotMatrix`.

The sources state the corridor as `‖r - r_port‖₂ cos γ ≤ (r - r_port)ᵀ ê_dock` and the keep-out
zone as `‖H r - c‖₂ ≥ 1`; `mem_losCorridor_iff_cos` and `mem_kozFeasible_mul_self_iff` prove
these forms equivalent to the ones used here.

## References

* D. Malyuta, T. P. Reynolds, M. Szmuk, B. Açıkmeşe and M. Mesbahi, *Fast trajectory optimization
  via successive convexification for spacecraft rendezvous with integer constraints*, AIAA
  SciTech 2020 Forum, AIAA 2020-0616, doi:10.2514/6.2020-0616 (read in arXiv:1906.04857v1;
  numbering of v1), Section II.D, equation (6) (approach cone).
* D. Malyuta, T. P. Reynolds, M. Szmuk, T. Lew, R. Bonalli, M. Pavone and B. Açıkmeşe, *Convex
  optimization for trajectory generation: a tutorial on generating dynamically feasible
  trajectories reliably and efficiently*, IEEE Control Systems 42(5) (2022), 40–113,
  doi:10.1109/MCS.2022.3187542 (read in arXiv:2106.09125v1; equation (113) in the numbering of
  v1) (ellipsoidal keep-out zones).
* M. M. Nicotra, D. Liao-McPherson, L. Burlion and I. V. Kolmanovsky, *Spacecraft attitude control
  with nonconvex constraints: an explicit reference governor approach*, IEEE Transactions on
  Automatic Control 65(8) (2020), 3677–3684, doi:10.1109/TAC.2019.2951303 (read in
  arXiv:1905.00387v1; numbering of v1), Section III, equations (3) and (7) (exclusion cones).
-/

@[expose] public section

namespace Domains.Physics.Mechanics.ProximityKeepOutConstraints

open Matrix Set
open scoped Quaternion

private theorem norm_toLp_eq_sqrt (v : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (v ⬝ᵥ v) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, sq]

private theorem dotProduct_self_nonneg_three (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-! ### The line-of-sight docking corridor -/

/-- **Line-of-sight docking corridor.** For a docking-axis vector `ê_dock`, a corridor half-angle
`γ` and a docking port origin `r_port`, the set of target-relative positions `r ∈ ℝ³` with
`‖(I₃ - ê_dock ê_dockᵀ)(r - r_port)‖₂ ≤ tan γ · ê_dockᵀ (r - r_port)`. The vector
`(I₃ - ê ê ᵀ) v` is written `v - (êᵀ v) ê`, and `‖w‖₂` is the norm of `w` in
`EuclideanSpace ℝ (Fin 3)`. For a unit axis and `γ ∈ (0, π/2)` this is the approach cone
`‖r - r_port‖₂ cos γ ≤ (r - r_port)ᵀ ê_dock` of the source (`mem_losCorridor_iff_cos`).

Source: D. Malyuta, T. P. Reynolds, M. Szmuk, B. Açıkmeşe and M. Mesbahi, *Fast trajectory
optimization via successive convexification for spacecraft rendezvous with integer constraints*,
AIAA SciTech 2020 Forum, AIAA 2020-0616, doi:10.2514/6.2020-0616 (read in arXiv:1906.04857v1;
numbering of v1), Section II.D, equation (6) (approach cone, with
`γ ∈ (0, π/2)` and the docking axis in the inertial frame). -/
def losCorridor (eDock rPort : Fin 3 → ℝ) (γ : ℝ) : Set (Fin 3 → ℝ) :=
  {r | ‖(WithLp.toLp 2 ((r - rPort) - (eDock ⬝ᵥ (r - rPort)) • eDock) :
      EuclideanSpace ℝ (Fin 3))‖ ≤ Real.tan γ * (eDock ⬝ᵥ (r - rPort))}

/-- **The docking corridor is convex.** For every axis, half-angle and port, the line-of-sight
docking corridor is a convex subset of `ℝ³` (derived here). -/
theorem convex_losCorridor (eDock rPort : Fin 3 → ℝ) (γ : ℝ) :
    Convex ℝ (losCorridor eDock rPort γ) := by
  intro x hx y hy a b ha hb hab
  simp only [losCorridor, mem_ofPred_eq] at hx hy ⊢
  have hv : a • x + b • y - rPort = a • (x - rPort) + b • (y - rPort) := by
    have h1 : rPort = a • rPort + b • rPort := by rw [← add_smul, hab, one_smul]
    calc a • x + b • y - rPort = a • x + b • y - (a • rPort + b • rPort) := by rw [← h1]
      _ = _ := by module
  rw [hv, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hw : a • (x - rPort) + b • (y - rPort) -
      (a * (eDock ⬝ᵥ (x - rPort)) + b * (eDock ⬝ᵥ (y - rPort))) • eDock =
      a • ((x - rPort) - (eDock ⬝ᵥ (x - rPort)) • eDock) +
        b • ((y - rPort) - (eDock ⬝ᵥ (y - rPort)) • eDock) := by
    module
  rw [hw, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  calc ‖a • WithLp.toLp 2 ((x - rPort) - (eDock ⬝ᵥ (x - rPort)) • eDock) +
        b • WithLp.toLp 2 ((y - rPort) - (eDock ⬝ᵥ (y - rPort)) • eDock)‖
      ≤ a * ‖WithLp.toLp 2 ((x - rPort) - (eDock ⬝ᵥ (x - rPort)) • eDock)‖ +
          b * ‖WithLp.toLp 2 ((y - rPort) - (eDock ⬝ᵥ (y - rPort)) • eDock)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (Real.tan γ * (eDock ⬝ᵥ (x - rPort))) +
          b * (Real.tan γ * (eDock ⬝ᵥ (y - rPort))) := by
        gcongr
    _ = Real.tan γ * (a * (eDock ⬝ᵥ (x - rPort)) + b * (eDock ⬝ᵥ (y - rPort))) := by ring

/-- **The docking corridor is a cone with apex at the port.** Scaling `r - r_port` by any
`c ≥ 0` keeps a position of the corridor in the corridor (derived here). -/
theorem add_smul_sub_mem_losCorridor {eDock rPort : Fin 3 → ℝ} {γ : ℝ} {r : Fin 3 → ℝ}
    (hr : r ∈ losCorridor eDock rPort γ) {c : ℝ} (hc : 0 ≤ c) :
    rPort + c • (r - rPort) ∈ losCorridor eDock rPort γ := by
  simp only [losCorridor, mem_ofPred_eq] at hr ⊢
  rw [add_sub_cancel_left, dotProduct_smul, smul_eq_mul, mul_smul, ← smul_sub,
    WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc]
  calc c * ‖WithLp.toLp 2 ((r - rPort) - (eDock ⬝ᵥ (r - rPort)) • eDock)‖
      ≤ c * (Real.tan γ * (eDock ⬝ᵥ (r - rPort))) := by gcongr
    _ = Real.tan γ * (c * (eDock ⬝ᵥ (r - rPort))) := by ring

/-- **The docking corridor lies in front of the port.** For a half-angle `γ ∈ (0, π/2)`, every
position `r` of the docking corridor satisfies `ê_dockᵀ (r - r_port) ≥ 0`. -/
theorem dotProduct_nonneg_of_mem_losCorridor {eDock rPort : Fin 3 → ℝ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < Real.pi / 2) {r : Fin 3 → ℝ}
    (hr : r ∈ losCorridor eDock rPort γ) : 0 ≤ eDock ⬝ᵥ (r - rPort) := by
  have htan : 0 < Real.tan γ := Real.tan_pos_of_pos_of_lt_pi_div_two hγ₀ hγ₁
  have hn : 0 ≤ ‖(WithLp.toLp 2 ((r - rPort) - (eDock ⬝ᵥ (r - rPort)) • eDock) :
      EuclideanSpace ℝ (Fin 3))‖ := norm_nonneg _
  have h0 : 0 ≤ Real.tan γ * (eDock ⬝ᵥ (r - rPort)) := hn.trans hr
  by_contra hneg
  push Not at hneg
  linarith [mul_neg_of_pos_of_neg htan hneg]

/-- **The corridor is the source's approach cone.** For a unit docking axis `ê_dock` and
`γ ∈ (0, π/2)`, a position `r` lies in the docking corridor if and only if
`‖r - r_port‖₂ cos γ ≤ (r - r_port)ᵀ ê_dock`.

Source: D. Malyuta, T. P. Reynolds, M. Szmuk, B. Açıkmeşe and M. Mesbahi, *Fast trajectory
optimization via successive convexification for spacecraft rendezvous with integer constraints*,
AIAA SciTech 2020 Forum, AIAA 2020-0616, doi:10.2514/6.2020-0616 (read in arXiv:1906.04857v1;
numbering of v1), Section II.D, equation (6). -/
theorem mem_losCorridor_iff_cos {eDock rPort : Fin 3 → ℝ} (he : eDock ⬝ᵥ eDock = 1) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < Real.pi / 2) (r : Fin 3 → ℝ) :
    r ∈ losCorridor eDock rPort γ ↔
      ‖(WithLp.toLp 2 (r - rPort) : EuclideanSpace ℝ (Fin 3))‖ * Real.cos γ ≤
        eDock ⬝ᵥ (r - rPort) := by
  set v := r - rPort with hv
  set s := eDock ⬝ᵥ v with hs
  have hcos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ₁⟩
  have htan : Real.tan γ = Real.sin γ / Real.cos γ := Real.tan_eq_sin_div_cos γ
  have hsc : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ₀ (by linarith)
  have hPP : (v - s • eDock) ⬝ᵥ (v - s • eDock) = v ⬝ᵥ v - s ^ 2 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      he, dotProduct_comm v eDock, ← hs]
    ring
  have hvv := dotProduct_self_nonneg_three v
  have hPn := dotProduct_self_nonneg_three (v - s • eDock)
  simp only [losCorridor, mem_ofPred_eq, norm_toLp_eq_sqrt, ← hv, ← hs]
  rw [hPP] at hPn ⊢
  constructor
  · intro h
    have hs0 : 0 ≤ s := by
      by_contra hneg
      push Not at hneg
      have : Real.tan γ * s < 0 := mul_neg_of_pos_of_neg (by rw [htan]; positivity) hneg
      linarith [Real.sqrt_nonneg (v ⬝ᵥ v - s ^ 2)]
    have h2 : v ⬝ᵥ v - s ^ 2 ≤ (Real.tan γ * s) ^ 2 := by
      have := Real.sq_sqrt hPn
      nlinarith [Real.sqrt_nonneg (v ⬝ᵥ v - s ^ 2)]
    rw [htan, div_mul_eq_mul_div, div_pow] at h2
    have h3 : v ⬝ᵥ v * Real.cos γ ^ 2 ≤ s ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
    calc Real.sqrt (v ⬝ᵥ v) * Real.cos γ = Real.sqrt (v ⬝ᵥ v * Real.cos γ ^ 2) := by
          rw [Real.sqrt_mul hvv, Real.sqrt_sq hcos.le]
      _ ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt h3
      _ = s := Real.sqrt_sq hs0
  · intro h
    have hs0 : 0 ≤ s := le_trans (by positivity) h
    have h3 : v ⬝ᵥ v * Real.cos γ ^ 2 ≤ s ^ 2 := by
      have h' : Real.sqrt (v ⬝ᵥ v * Real.cos γ ^ 2) ≤ s := by
        rwa [Real.sqrt_mul hvv, Real.sqrt_sq hcos.le]
      have := Real.sq_sqrt (mul_nonneg hvv (sq_nonneg (Real.cos γ)))
      nlinarith [Real.sqrt_nonneg (v ⬝ᵥ v * Real.cos γ ^ 2)]
    have h4 : v ⬝ᵥ v - s ^ 2 ≤ (Real.tan γ * s) ^ 2 := by
      rw [htan, div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
      nlinarith
    calc Real.sqrt (v ⬝ᵥ v - s ^ 2) ≤ Real.sqrt ((Real.tan γ * s) ^ 2) := Real.sqrt_le_sqrt h4
      _ = Real.tan γ * s := Real.sqrt_sq (mul_nonneg (by rw [htan]; positivity) hs0)

/-! ### The ellipsoidal keep-out zone -/

/-- **Keep-out zone function.** For a shape matrix `Q` and an obstacle center `r₀`, the function
`g_koz(r) = 1 - (r - r₀)ᵀ Q (r - r₀)`. For `Q = H H` with `H` symmetric, `g_koz(r) ≤ 0` is the
source's ellipsoidal keep-out constraint `‖H r - c‖₂ ≥ 1` with `c = H r₀`
(`mem_kozFeasible_mul_self_iff`). For invertible `H` the excluded ellipsoid `{r : ‖H r - c‖₂ < 1}`
is centered at `H⁻¹ c = r₀`. The source calls `c_j` the center, which matches the reading
`‖H_j (r - c_j)‖₂ ≥ 1`, the case `r₀ = c_j` here.

Source: D. Malyuta, T. P. Reynolds, M. Szmuk, T. Lew, R. Bonalli, M. Pavone and B. Açıkmeşe,
*Convex optimization for trajectory generation: a tutorial on generating dynamically feasible
trajectories reliably and efficiently*, IEEE Control Systems 42(5) (2022), 40–113,
doi:10.1109/MCS.2022.3187542 (read in arXiv:2106.09125v1; equation (113) in the numbering of
v1: ellipsoidal keep-out zones `‖H_j r - c_j‖₂ ≥ 1` with `H_j` symmetric positive definite). -/
def kozFunction (Q : Matrix (Fin 3) (Fin 3) ℝ) (r₀ r : Fin 3 → ℝ) : ℝ :=
  1 - (r - r₀) ⬝ᵥ Q *ᵥ (r - r₀)

/-- **Keep-out ellipsoid.** The open ellipsoid `ℰ(r₀, Q) = {r : (r - r₀)ᵀ Q (r - r₀) < 1}`. -/
def kozEllipsoid (Q : Matrix (Fin 3) (Fin 3) ℝ) (r₀ : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {r | (r - r₀) ⬝ᵥ Q *ᵥ (r - r₀) < 1}

/-- **Keep-out zone constraint.** The positions `r` with `g_koz(r) ≤ 0`, that is, outside the
keep-out ellipsoid (`kozFeasible_eq_compl`). -/
def kozFeasible (Q : Matrix (Fin 3) (Fin 3) ℝ) (r₀ : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {r | kozFunction Q r₀ r ≤ 0}

theorem kozFeasible_eq_compl (Q : Matrix (Fin 3) (Fin 3) ℝ) (r₀ : Fin 3 → ℝ) :
    kozFeasible Q r₀ = (kozEllipsoid Q r₀)ᶜ := by
  ext r
  simp [kozFeasible, kozEllipsoid, kozFunction]

/-- **The keep-out constraint in the source's form.** For a symmetric matrix `H`, a position `r`
satisfies `g_koz(r) ≤ 0` for the shape matrix `Q = H H` if and only if `‖H r - H r₀‖₂ ≥ 1`.
Every symmetric positive-definite `Q` is `H H` for its symmetric positive-definite square root
`H`.

Source: D. Malyuta, T. P. Reynolds, M. Szmuk, T. Lew, R. Bonalli, M. Pavone and B. Açıkmeşe,
*Convex optimization for trajectory generation: a tutorial on generating dynamically feasible
trajectories reliably and efficiently*, IEEE Control Systems 42(5) (2022), 40–113,
doi:10.1109/MCS.2022.3187542 (read in arXiv:2106.09125v1; equation (113) in the numbering of
v1). -/
theorem mem_kozFeasible_mul_self_iff {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : Hᵀ = H)
    (r₀ r : Fin 3 → ℝ) :
    r ∈ kozFeasible (H * H) r₀ ↔
      1 ≤ ‖(WithLp.toLp 2 (H *ᵥ r - H *ᵥ r₀) : EuclideanSpace ℝ (Fin 3))‖ := by
  have hq : (r - r₀) ⬝ᵥ (H * H) *ᵥ (r - r₀) = (H *ᵥ r - H *ᵥ r₀) ⬝ᵥ (H *ᵥ r - H *ᵥ r₀) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hH, mulVec_sub]
  have hn := dotProduct_self_nonneg_three (H *ᵥ r - H *ᵥ r₀)
  simp only [kozFeasible, kozFunction, mem_ofPred_eq, hq, norm_toLp_eq_sqrt, sub_nonpos]
  constructor
  · intro h
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt h
  · intro h
    have := Real.sq_sqrt hn
    nlinarith [Real.sqrt_nonneg ((H *ᵥ r - H *ᵥ r₀) ⬝ᵥ (H *ᵥ r - H *ᵥ r₀))]

private theorem quad_smul_add {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ = Q)
    (u w : Fin 3 → ℝ) (a b : ℝ) :
    (a • u + b • w) ⬝ᵥ Q *ᵥ (a • u + b • w) =
      a ^ 2 * (u ⬝ᵥ Q *ᵥ u) + 2 * a * b * (u ⬝ᵥ Q *ᵥ w) + b ^ 2 * (w ⬝ᵥ Q *ᵥ w) := by
  have hsym : w ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ, dotProduct_comm]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hsym]
  ring

/-- **The keep-out zone function is strictly concave.** For a symmetric positive-definite shape
matrix `Q`, `g_koz` is strictly concave on `ℝ³`. -/
theorem strictConcaveOn_kozFunction {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.PosDef)
    (r₀ : Fin 3 → ℝ) : StrictConcaveOn ℝ univ (kozFunction Q r₀) := by
  have hsym : Qᵀ = Q := by
    have := hQ.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hv : a • x + b • y - r₀ = a • (x - r₀) + b • (y - r₀) := by
    have h1 : r₀ = a • r₀ + b • r₀ := by rw [← add_smul, hab, one_smul]
    calc a • x + b • y - r₀ = a • x + b • y - (a • r₀ + b • r₀) := by rw [← h1]
      _ = _ := by module
  have hd : x - r₀ - (y - r₀) ≠ 0 := by
    rw [sub_sub_sub_cancel_right]
    exact sub_ne_zero.mpr hxy
  have hpos := hQ.dotProduct_mulVec_pos hd
  rw [star_trivial] at hpos
  have hexp := quad_smul_add hsym (x - r₀) (-(y - r₀)) 1 1
  simp only [one_smul, ← sub_eq_add_neg, one_pow, one_mul, mulVec_neg, dotProduct_neg,
    neg_dotProduct, neg_neg, mul_one] at hexp
  simp only [kozFunction, smul_eq_mul, hv, quad_smul_add hsym]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_pos ha hb]

/-- **The keep-out constraint set is closed.** For every shape matrix `Q`, the set of positions
with `g_koz(r) ≤ 0` is closed. -/
theorem isClosed_kozFeasible (Q : Matrix (Fin 3) (Fin 3) ℝ) (r₀ : Fin 3 → ℝ) :
    IsClosed (kozFeasible Q r₀) := by
  refine isClosed_le ?_ continuous_const
  unfold kozFunction
  fun_prop

/-- **The keep-out constraint set is not convex.** For a symmetric positive-definite shape matrix
`Q`, the set of positions with `g_koz(r) ≤ 0` is not convex: it contains `r₀ ± c e₁` for a large
`c`, but not their midpoint `r₀` (derived here). -/
theorem not_convex_kozFeasible {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.PosDef)
    (r₀ : Fin 3 → ℝ) : ¬ Convex ℝ (kozFeasible Q r₀) := by
  intro hconv
  set e : Fin 3 → ℝ := Pi.single 0 1 with he
  have he0 : e ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp [he] at this
  have hq0 : 0 < e ⬝ᵥ Q *ᵥ e := by
    have := hQ.dotProduct_mulVec_pos he0
    rwa [star_trivial] at this
  set k := e ⬝ᵥ Q *ᵥ e with hk
  set c : ℝ := 1 + 1 / k with hc
  have hc1 : 1 ≤ c := by
    have : 0 < 1 / k := by positivity
    linarith
  have hck : 1 ≤ c ^ 2 * k := by
    have h1 : 1 ≤ c * k := by
      rw [hc, add_mul, one_div, inv_mul_cancel₀ hq0.ne']
      linarith
    nlinarith
  have hquad : ∀ s : ℝ, (s • e) ⬝ᵥ Q *ᵥ (s • e) = s ^ 2 * k := by
    intro s
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hk]
    ring
  have hp : r₀ + c • e ∈ kozFeasible Q r₀ := by
    simp only [kozFeasible, kozFunction, mem_ofPred_eq, add_sub_cancel_left, hquad]
    linarith
  have hm : r₀ + (-c) • e ∈ kozFeasible Q r₀ := by
    simp only [kozFeasible, kozFunction, mem_ofPred_eq, add_sub_cancel_left, hquad, neg_sq]
    linarith
  have hmid := hconv hp hm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hr : (1 / 2 : ℝ) • (r₀ + c • e) + (1 / 2 : ℝ) • (r₀ + (-c) • e) = r₀ := by
    module
  rw [hr] at hmid
  norm_num [kozFeasible, kozFunction] at hmid


/-! ### The attitude keep-out cone -/

/-- **Attitude keep-out cone.** For a body-fixed axis `n_b`, an inertial forbidden direction
`n_s` and an exclusion half-angle `θ_ko`, the body-to-inertial attitude matrices `R ∈ SO(3)` with
`n_sᵀ R n_b ≤ cos θ_ko`, as a subset of the real `3 × 3` matrices.

Source: M. M. Nicotra, D. Liao-McPherson, L. Burlion and I. V. Kolmanovsky, *Spacecraft attitude
control with nonconvex constraints: an explicit reference governor approach*, IEEE Transactions on
Automatic Control 65(8) (2020), 3677–3684, doi:10.1109/TAC.2019.2951303 (read in
arXiv:1905.00387v1; numbering of v1), Section III, equation (7) (exclusion cone
`hᵀ R(q) eᵢ ≤ cos ψᵢ` for a unit body-frame sensor axis `eᵢ`, a unit inertial heading `h` and the
body-to-inertial rotation matrix `R(q)` of equation (3)). -/
def attitudeKeepOut (nb ns : Fin 3 → ℝ) (θ : ℝ) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {R | R ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ ns ⬝ᵥ R *ᵥ nb ≤ Real.cos θ}

/-- **Attitude keep-out cone in unit-quaternion coordinates.** The unit quaternions `q` whose
rotation matrix `R(q)` (`QuaternionRotation.rotMatrix`, the matrix of `v ↦ q v q⋆`) satisfies
`n_sᵀ R(q) n_b ≤ cos θ_ko`, as a subset of the quaternions `ℍ ≅ ℝ⁴`.

Source: M. M. Nicotra, D. Liao-McPherson, L. Burlion and I. V. Kolmanovsky, *Spacecraft attitude
control with nonconvex constraints: an explicit reference governor approach*, IEEE Transactions on
Automatic Control 65(8) (2020), 3677–3684, doi:10.1109/TAC.2019.2951303 (read in
arXiv:1905.00387v1; numbering of v1), Section III, equations (3) and (7). -/
def attitudeKeepOutQuat (nb ns : Fin 3 → ℝ) (θ : ℝ) : Set ℍ :=
  {q | ‖q‖ = 1 ∧ ns ⬝ᵥ QuaternionRotation.rotMatrix q *ᵥ nb ≤ Real.cos θ}

/-- The open spherical cap `{u ∈ S² : n_sᵀ u > cos θ}` of directions at angle less than `θ` from
`n_s`. -/
def openCap (ns : Fin 3 → ℝ) (θ : ℝ) : Set (Fin 3 → ℝ) :=
  {u | u ⬝ᵥ u = 1 ∧ Real.cos θ < ns ⬝ᵥ u}

/-- The keep-out quantity in transposed form: `n_sᵀ R n_b = n_bᵀ Rᵀ n_s`. -/
theorem dotProduct_mulVec_eq_transpose (R : Matrix (Fin 3) (Fin 3) ℝ) (nb ns : Fin 3 → ℝ) :
    ns ⬝ᵥ R *ᵥ nb = nb ⬝ᵥ Rᵀ *ᵥ ns := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- An orthogonal matrix preserves dot products. -/
theorem mulVec_dotProduct_mulVec {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ orthogonalGroup (Fin 3) ℝ) (v w : Fin 3 → ℝ) :
    (R *ᵥ v) ⬝ᵥ (R *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← transpose_transpose R, mulVec_transpose, transpose_transpose,
    vecMul_vecMul, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR, vecMul_one]

/-- **The feasible attitudes are the pullback of the complement of an open cap.** For a unit
body axis `n_b` and `R ∈ SO(3)`, `R` satisfies the keep-out constraint if and only if the inertial
axis `R n_b` lies outside the open spherical cap of directions at angle less than `θ_ko` from
`n_s`. -/
theorem mem_attitudeKeepOut_iff_notMem_openCap {nb ns : Fin 3 → ℝ} (hnb : nb ⬝ᵥ nb = 1)
    (θ : ℝ) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    R ∈ attitudeKeepOut nb ns θ ↔ R *ᵥ nb ∉ openCap ns θ := by
  have hunit : (R *ᵥ nb) ⬝ᵥ (R *ᵥ nb) = 1 := by
    rw [mulVec_dotProduct_mulVec (mem_specialOrthogonalGroup_iff.mp hR).1, hnb]
  simp [attitudeKeepOut, openCap, hR, hunit]

/-- **The keep-out constraint is an angle bound.** For unit vectors `n_b`, `n_s`, `R ∈ SO(3)` and
`θ_ko ∈ [0, π]`, `n_sᵀ R n_b ≤ cos θ_ko` if and only if the angle
`arccos (n_sᵀ R n_b)` between the unit vectors `n_s` and `R n_b` is at least `θ_ko`. -/
theorem mem_attitudeKeepOut_iff_le_arccos {nb ns : Fin 3 → ℝ} (hnb : nb ⬝ᵥ nb = 1)
    (hns : ns ⬝ᵥ ns = 1) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    R ∈ attitudeKeepOut nb ns θ ↔ θ ≤ Real.arccos (ns ⬝ᵥ R *ᵥ nb) := by
  set w := R *ᵥ nb with hw
  have hunit : w ⬝ᵥ w = 1 := by
    rw [hw, mulVec_dotProduct_mulVec (mem_specialOrthogonalGroup_iff.mp hR).1, hnb]
  have h1 := dotProduct_self_nonneg_three (ns - w)
  have h2 := dotProduct_self_nonneg_three (ns + w)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, hns, hunit,
    dotProduct_comm w ns] at h1 h2
  have hlo : -1 ≤ ns ⬝ᵥ w := by linarith
  have hhi : ns ⬝ᵥ w ≤ 1 := by linarith
  simp only [attitudeKeepOut, mem_ofPred_eq, hR, true_and]
  constructor
  · intro h
    calc θ = Real.arccos (Real.cos θ) := (Real.arccos_cos hθ₀ hθπ).symm
      _ ≤ Real.arccos (ns ⬝ᵥ w) := Real.arccos_le_arccos h
  · intro h
    calc ns ⬝ᵥ w = Real.cos (Real.arccos (ns ⬝ᵥ w)) := (Real.cos_arccos hlo hhi).symm
      _ ≤ Real.cos θ := Real.cos_le_cos_of_nonneg_of_le_pi hθ₀ (Real.arccos_le_pi _) h

/-- The pure quaternion `0 + m₀ i + m₁ j + m₂ k` of a vector `m ∈ ℝ³`. -/
def pureQuat (m : Fin 3 → ℝ) : ℍ := ⟨0, m 0, m 1, m 2⟩

private theorem dotProduct_three (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

theorem norm_pureQuat {m : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1) : ‖pureQuat m‖ = 1 := by
  rw [dotProduct_three] at hm
  have h : ‖pureQuat m‖ * ‖pureQuat m‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    change (0 : ℝ) ^ 2 + m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1
    linear_combination hm
  nlinarith [norm_nonneg (pureQuat m)]

/-- The rotation matrix of a pure unit quaternion `m` is the half-turn `2 m mᵀ - I₃` about `m`. -/
theorem rotMatrix_pureQuat {m : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1) :
    QuaternionRotation.rotMatrix (pureQuat m) = 2 • vecMulVec m m - 1 := by
  rw [dotProduct_three] at hm
  have hm2 : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by linear_combination hm
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [QuaternionRotation.rotMatrix, QuaternionRotation.imCoords, QuaternionRotation.imBasis,
      pureQuat, vecMulVec] <;>
    linarith [hm2]

theorem halfTurn_mulVec (m v : Fin 3 → ℝ) :
    (2 • vecMulVec m m - 1) *ᵥ v = (2 * (m ⬝ᵥ v)) • m - v := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, vecMulVec, Fin.sum_univ_three, Matrix.one_apply] <;>
    ring

/-- For unit vectors `n_b`, `n_s` there is a unit vector `m` whose half-turn sends `n_b` to
`-n_s`. -/
theorem exists_halfTurn_eq_neg {nb ns : Fin 3 → ℝ} (hnb : nb ⬝ᵥ nb = 1) (hns : ns ⬝ᵥ ns = 1) :
    ∃ m : Fin 3 → ℝ, m ⬝ᵥ m = 1 ∧ (2 * (m ⬝ᵥ nb)) • m - nb = -ns := by
  by_cases heq : nb = ns
  · subst heq
    rw [dotProduct_three] at hnb
    by_cases hab : nb 0 ^ 2 + nb 1 ^ 2 = 0
    · have h0 : nb 0 = 0 := by nlinarith [sq_nonneg (nb 0), sq_nonneg (nb 1)]
      refine ⟨![1, 0, 0], by simp, ?_⟩
      rw [dotProduct_three]
      simp [h0]
    · have hpos : 0 < nb 0 ^ 2 + nb 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
      set c := Real.sqrt (nb 0 ^ 2 + nb 1 ^ 2) with hc
      have hc0 : c ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hcc : c * c = nb 0 ^ 2 + nb 1 ^ 2 := Real.mul_self_sqrt hpos.le
      refine ⟨![-nb 1 / c, nb 0 / c, 0], ?_, ?_⟩
      · rw [dotProduct_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp
        linarith
      · rw [dotProduct_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have : -nb 1 / c * nb 0 + nb 0 / c * nb 1 + 0 * nb 2 = 0 := by ring
        rw [this, mul_zero, zero_smul, zero_sub]
  · set d := nb - ns with hd
    have hd0 : d ≠ 0 := sub_ne_zero.mpr heq
    have hdd : 0 < d ⬝ᵥ d := by
      rw [dotProduct_three]
      by_contra hle
      push Not at hle
      apply hd0
      ext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
    set c := Real.sqrt (d ⬝ᵥ d) with hc
    have hc0 : 0 < c := Real.sqrt_pos.mpr hdd
    have hcc : c * c = d ⬝ᵥ d := Real.mul_self_sqrt hdd.le
    have hdn : d ⬝ᵥ d = 2 * (d ⬝ᵥ nb) := by
      simp only [hd, sub_dotProduct, dotProduct_sub, hnb, hns, dotProduct_comm ns nb]
      ring
    refine ⟨c⁻¹ • d, ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hcc]
      field_simp
    · rw [smul_dotProduct, smul_eq_mul, smul_smul]
      have : 2 * (c⁻¹ * (d ⬝ᵥ nb)) * c⁻¹ = 1 := by
        rw [show 2 * (c⁻¹ * (d ⬝ᵥ nb)) * c⁻¹ = (2 * (d ⬝ᵥ nb)) / (c * c) by field_simp, hcc, hdn]
        exact div_self (by linarith : (0 : ℝ) < 2 * (d ⬝ᵥ nb)).ne'
      rw [this, one_smul, hd]
      abel

private theorem eq_of_midpoint_mem_orthogonalGroup {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ orthogonalGroup (Fin 3) ℝ) (hB : B ∈ orthogonalGroup (Fin 3) ℝ)
    (hM : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B ∈ orthogonalGroup (Fin 3) ℝ) : A = B := by
  have hA' := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA
  have hB' := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hB
  have hM' := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM
  simp only [transpose_add, transpose_smul, add_mul, mul_add, smul_mul_smul_comm] at hM'
  have key : (A - B)ᵀ * (A - B) = 0 := by
    simp only [transpose_sub, sub_mul, mul_sub]
    linear_combination (norm := module) (2 : ℝ) • hA' + (2 : ℝ) • hB' - (4 : ℝ) • hM'
  have := (conjTranspose_mul_self_eq_zero (A := A - B)).mp
    (by rwa [conjTranspose_eq_transpose_of_trivial])
  exact sub_eq_zero.mp this

/-- **The attitude keep-out set is not convex in `R`.** For unit vectors `n_b`, `n_s` and every
`θ_ko`, the feasible attitudes form a nonconvex subset of the real `3 × 3` matrices: it contains
two different rotations, and no two different rotations have a rotation as their midpoint
(derived here). The nonconvexity comes from `SO(3)` itself, not from the keep-out condition: it
holds for every `θ_ko`, including `θ_ko = 0`, where the condition holds for every rotation. For
`θ_ko ∈ (0, π)` the condition does cut `SO(3)`
(`exists_mem_attitudeKeepOut_and_exists_notMem`). -/
theorem not_convex_attitudeKeepOut {nb ns : Fin 3 → ℝ} (hnb : nb ⬝ᵥ nb = 1)
    (hns : ns ⬝ᵥ ns = 1) (θ : ℝ) : ¬ Convex ℝ (attitudeKeepOut nb ns θ) := by
  intro hconv
  obtain ⟨m, hm, hmn⟩ := exists_halfTurn_eq_neg hnb hns
  set R₁ := QuaternionRotation.rotMatrix (pureQuat m) with hR₁
  set P := QuaternionRotation.rotMatrix (pureQuat nb) with hP
  have hR₁so := QuaternionRotation.rotMatrix_mem_specialOrthogonalGroup (norm_pureQuat hm)
  have hPso := QuaternionRotation.rotMatrix_mem_specialOrthogonalGroup (norm_pureQuat hnb)
  have hR₁nb : R₁ *ᵥ nb = -ns := by rw [hR₁, rotMatrix_pureQuat hm, halfTurn_mulVec, hmn]
  have hPnb : P *ᵥ nb = nb := by
    rw [hP, rotMatrix_pureQuat hnb, halfTurn_mulVec, hnb]
    module
  have hval : ns ⬝ᵥ R₁ *ᵥ nb ≤ Real.cos θ := by
    rw [hR₁nb, dotProduct_neg, hns]
    exact Real.neg_one_le_cos θ
  have h₁ : R₁ ∈ attitudeKeepOut nb ns θ := ⟨hR₁so, hval⟩
  have h₂ : R₁ * P ∈ attitudeKeepOut nb ns θ :=
    ⟨Submonoid.mul_mem _ hR₁so hPso, by rwa [← mulVec_mulVec, hPnb]⟩
  have hne : R₁ ≠ R₁ * P := by
    intro h
    have hP1 : P = 1 := by
      have hT := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hR₁so).1
      calc P = (R₁ᵀ * R₁) * P := by rw [hT, one_mul]
        _ = R₁ᵀ * (R₁ * P) := by rw [Matrix.mul_assoc]
        _ = R₁ᵀ * R₁ := by rw [← h]
        _ = 1 := hT
    rcases (QuaternionRotation.rotMatrix_eq_one_iff (norm_pureQuat hnb)).mp hP1 with h1 | h1
    · have := congrArg (fun q : ℍ ↦ q.re) h1
      simp [pureQuat] at this
    · have := congrArg (fun q : ℍ ↦ q.re) h1
      simp [pureQuat] at this
  have hmid := hconv h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  exact hne (eq_of_midpoint_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hR₁so).1
    (mem_specialOrthogonalGroup_iff.mp h₂.1).1 (mem_specialOrthogonalGroup_iff.mp hmid.1).1)

/-- **The keep-out condition cuts `SO(3)`.** For unit vectors `n_b`, `n_s` and
`θ_ko ∈ (0, π)`, some rotation satisfies the keep-out condition (one sending `n_b` to `-n_s`)
and some rotation violates it (one sending `n_b` to `n_s`) (derived here). -/
theorem exists_mem_attitudeKeepOut_and_exists_notMem {nb ns : Fin 3 → ℝ} (hnb : nb ⬝ᵥ nb = 1)
    (hns : ns ⬝ᵥ ns = 1) {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    (∃ R, R ∈ attitudeKeepOut nb ns θ) ∧
      ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, R ∉ attitudeKeepOut nb ns θ := by
  obtain ⟨m, hm, hmn⟩ := exists_halfTurn_eq_neg hnb hns
  have hns' : (-ns) ⬝ᵥ (-ns) = 1 := by rw [neg_dotProduct, dotProduct_neg, neg_neg, hns]
  obtain ⟨m', hm', hmn'⟩ := exists_halfTurn_eq_neg hnb hns'
  have hR := QuaternionRotation.rotMatrix_mem_specialOrthogonalGroup (norm_pureQuat hm)
  have hR' := QuaternionRotation.rotMatrix_mem_specialOrthogonalGroup (norm_pureQuat hm')
  refine ⟨⟨_, hR, ?_⟩, _, hR', fun h ↦ ?_⟩
  · rw [rotMatrix_pureQuat hm, halfTurn_mulVec, hmn, dotProduct_neg, hns]
    exact Real.neg_one_le_cos θ
  · have h2 := h.2
    rw [rotMatrix_pureQuat hm', halfTurn_mulVec, hmn', neg_neg, hns] at h2
    have : Real.cos θ < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ₀
    linarith

/-- **Unit quaternions and attitudes.** A unit quaternion `q` satisfies the keep-out constraint
if and only if its rotation matrix does. -/
theorem mem_attitudeKeepOutQuat_iff {nb ns : Fin 3 → ℝ} {θ : ℝ} {q : ℍ} (hq : ‖q‖ = 1) :
    q ∈ attitudeKeepOutQuat nb ns θ ↔
      QuaternionRotation.rotMatrix q ∈ attitudeKeepOut nb ns θ := by
  simp [attitudeKeepOutQuat, attitudeKeepOut, hq,
    QuaternionRotation.rotMatrix_mem_specialOrthogonalGroup hq]

/-- **The attitude keep-out set is not convex in unit-quaternion coordinates.** For unit vectors
`n_b`, `n_s` and every `θ_ko`, the feasible unit quaternions form a nonconvex subset of `ℍ`: with
`q` they contain `-q`, but not the midpoint `0` (derived here). The nonconvexity comes from the
unit sphere of `ℍ`, not from the keep-out condition: it holds for every `θ_ko`, including
`θ_ko = 0`, where the condition holds for every unit quaternion. -/
theorem not_convex_attitudeKeepOutQuat {nb ns : Fin 3 → ℝ} (hnb : nb ⬝ᵥ nb = 1)
    (hns : ns ⬝ᵥ ns = 1) (θ : ℝ) : ¬ Convex ℝ (attitudeKeepOutQuat nb ns θ) := by
  intro hconv
  obtain ⟨m, hm, hmn⟩ := exists_halfTurn_eq_neg hnb hns
  have hval : ns ⬝ᵥ QuaternionRotation.rotMatrix (pureQuat m) *ᵥ nb ≤ Real.cos θ := by
    rw [rotMatrix_pureQuat hm, halfTurn_mulVec, hmn, dotProduct_neg, hns]
    exact Real.neg_one_le_cos θ
  have h₁ : pureQuat m ∈ attitudeKeepOutQuat nb ns θ := ⟨norm_pureQuat hm, hval⟩
  have h₂ : -pureQuat m ∈ attitudeKeepOutQuat nb ns θ :=
    ⟨by rw [norm_neg, norm_pureQuat hm], by rwa [QuaternionRotation.rotMatrix_neg]⟩
  have hmid := hconv h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h0 : (1 / 2 : ℝ) • pureQuat m + (1 / 2 : ℝ) • -pureQuat m = 0 := by module
  rw [h0] at hmid
  simp [attitudeKeepOutQuat] at hmid

end Domains.Physics.Mechanics.ProximityKeepOutConstraints
