/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import MathlibExt.Analysis.Complex.ContDiffOnPi
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Holomorphic functions of several complex variables are analytic

Let `E` be a finite-dimensional complex normed space (for instance `Fin n → ℂ`) and `F` a
complex Banach space. A map `f : E → F` that is complex differentiable on an open set `s` is
analytic at every point of `s`, and its Taylor series at a point `x` converges to `f` on a ball
whose radius is controlled by the size of the closed balls around `x` contained in `s`.

The proof goes through Cauchy estimates. A first estimate bounds the derivative of a map at the
centre of a closed ball by the supremum of the map on the ball divided by the radius: it is the
one-variable Cauchy estimate applied on every complex line through the centre. Iterating it on
smaller and smaller concentric balls gives `‖D^k f(x)‖ ≤ M (k / R)^k` when `‖f‖ ≤ M` on the
closed ball of radius `R` around `x`, so the Taylor series at `x` has radius at least `R / e`.
Its sum is identified with `f` by restricting to complex lines, where the one-variable Taylor
expansion applies. The smoothness needed to iterate the derivative comes from
`Complex.contDiffOn_infty_of_differentiableOn_pi`.

The sharper estimates along complex lines, `‖D^k f(x)(y, …, y)‖ ≤ k! M` whenever `f` is bounded
by `M` on the circle `{x + t y : |t| = 1}` and holomorphic near the closed disc it bounds, are
also given, in particular on polydiscs of `Fin n → ℂ`.

## Main declarations

* `MathlibExt.SeveralComplexVariables.norm_fderiv_le_of_forall_mem_closedBall_norm_le`: the
  first-order Cauchy estimate on a ball, for maps between arbitrary complex normed spaces.
* `MathlibExt.SeveralComplexVariables.norm_iteratedFDeriv_le_of_forall_mem_closedBall_norm_le`:
  the bound `‖D^k f(x)‖ ≤ M (k / R)^k`.
* `MathlibExt.SeveralComplexVariables.hasFPowerSeriesOnBall_of_differentiableOn`: the Taylor
  series at `x` converges to `f` on the ball of radius `R / e`.
* `MathlibExt.SeveralComplexVariables.analyticAt_of_differentiableOn_of_mem_nhds`: complex
  differentiability on a neighbourhood of a point gives analyticity there.
* `MathlibExt.SeveralComplexVariables.analyticOnNhd_of_differentiableOn` and
  `MathlibExt.SeveralComplexVariables.analyticOnNhd_iff_differentiableOn_of_finiteDimensional`:
  on an open set, complex differentiability is the same as analyticity.
* `MathlibExt.SeveralComplexVariables.contDiffOn_of_differentiableOn_of_isOpen`: such maps are
  `C^ω`.
* `MathlibExt.SeveralComplexVariables.iteratedDeriv_comp_line`: for a holomorphic `f`, iterated
  derivatives along a complex line are the diagonal values of the iterated Fréchet derivatives.
* `MathlibExt.SeveralComplexVariables.norm_iteratedFDeriv_apply_diag_le` and
  `MathlibExt.SeveralComplexVariables.norm_iteratedFDeriv_apply_diag_le_of_polydisc`: Cauchy
  estimates along complex lines and on polydiscs.
* `MathlibExt.SeveralComplexVariables.norm_iteratedFDeriv_apply_le_of_polydisc`: a bound for
  all mixed iterated derivatives on a polydisc with arbitrary positive radii.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, Chapter II.
* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.1.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff Nat NNReal ENNReal

namespace MathlibExt.SeveralComplexVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### The first-order Cauchy estimate -/

/-- **Cauchy estimate for the first derivative on a ball.** If `g` is complex differentiable at
every point of the closed ball of radius `r > 0` around `x` and bounded by `M` there, then the
operator norm of its derivative at `x` is at most `M / r`. -/
theorem norm_fderiv_le_of_forall_mem_closedBall_norm_le {g : E → F} {x : E} {r M : ℝ}
    (hr : 0 < r) (hd : ∀ y ∈ closedBall x r, DifferentiableAt ℂ g y)
    (hM : ∀ y ∈ closedBall x r, ‖g y‖ ≤ M) :
    ‖fderiv ℂ g x‖ ≤ M / r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hr.le) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set R := r / ‖v‖ with hR
  have hR0 : 0 < R := div_pos hr hv'
  have hmem : ∀ t ∈ closedBall (0 : ℂ) R, x + t • v ∈ closedBall x r := by
    intro t ht
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ R * ‖v‖ := by gcongr
      _ = r := by rw [hR]; field_simp
  have hhd : ∀ t ∈ closedBall (0 : ℂ) R,
      HasDerivAt (fun t : ℂ => g (x + t • v)) (fderiv ℂ g (x + t • v) v) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℂ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (hd _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t hl
  have hdc : DiffContOnCl ℂ (fun t : ℂ => g (x + t • v)) (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR0.ne']
    exact fun t ht => (hhd t ht).differentiableAt.differentiableWithinAt
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hdc
    (fun t ht => hM _ (hmem t (sphere_subset_closedBall ht)))
  rw [(hhd 0 (mem_closedBall_self hR0.le)).deriv, zero_smul, add_zero] at hb
  calc ‖fderiv ℂ g x v‖ ≤ M / R := hb
    _ = M / r * ‖v‖ := by rw [hR]; field_simp

/-! ### Finite-dimensional domains -/

section FiniteDimensional

variable [FiniteDimensional ℂ E] [CompleteSpace F] {f : E → F} {s : Set E}

/-- A complex differentiable map on an open subset of a finite-dimensional space is `C^∞`;
transported from the case of `Fin n → ℂ`. -/
private theorem contDiffOn_infty (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hU : IsOpen (e.symm ⁻¹' s) := hs.preimage e.symm.continuous
  have hg : DifferentiableOn ℂ (f ∘ e.symm) (e.symm ⁻¹' s) :=
    hf.comp e.symm.differentiableOn fun _ hz => hz
  have h := (Complex.contDiffOn_infty_of_differentiableOn_pi hU hg).comp_continuousLinearMap
    (e : E →L[ℂ] _)
  have hfun : (f ∘ e.symm) ∘ (e : E →L[ℂ] _) = f := by
    funext z; simp
  have hset : (e : E →L[ℂ] _) ⁻¹' (e.symm ⁻¹' s) = s := by
    ext z; simp
  rwa [hfun, hset] at h

/-- Let `f` be a map on a finite-dimensional complex normed space `E`, with values in a complex
Banach space, complex differentiable on an open set containing `x`. For a continuous linear map `A`
from a complex normed space into `E`, the iterated derivative at `0` of `z ↦ f (x + A z)` is the
iterated derivative of `f` at `x` composed with `A` in every argument. -/
theorem iteratedFDeriv_comp_add_continuousLinearMap {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) {x : E} (hx : x ∈ s)
    (A : G →L[ℂ] E) (k : ℕ) :
    iteratedFDeriv ℂ k (fun z => f (x + A z)) 0 =
      (iteratedFDeriv ℂ k f x).compContinuousLinearMap fun _ => A := by
  set s' : Set E := (fun z => x + z) ⁻¹' s with hs'def
  have hs' : IsOpen s' := hs.preimage (continuous_const.add continuous_id)
  have h0 : (0 : E) ∈ s' := by simpa [hs'def] using hx
  have hh : ContDiffOn ℂ ∞ (fun z => f (x + z)) s' :=
    (contDiffOn_infty hs hf).comp (contDiff_const.add contDiff_id).contDiffOn fun _ hz => hz
  have hA : IsOpen (A ⁻¹' s') := hs'.preimage A.continuous
  have hA0 : A 0 ∈ s' := by simpa using h0
  have key := A.iteratedFDerivWithin_comp_right hh hs'.uniqueDiffOn hA.uniqueDiffOn hA0
    (i := k) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hA (by simpa using h0),
    iteratedFDerivWithin_of_isOpen k hs' hA0, map_zero, iteratedFDeriv_comp_add_left,
    add_zero] at key
  exact key

/-- Let `f` be a map on a finite-dimensional complex normed space, with values in a complex Banach
space, complex differentiable on an open set containing `x`. Then the `k`-th derivative at `t = 0`
of its restriction `t ↦ f (x + t • y)` to a complex line is the diagonal value `D^k f(x)(y, …, y)`
of the iterated Fréchet derivative. -/
theorem iteratedDeriv_comp_line (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) {x : E}
    (hx : x ∈ s) (y : E) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • y)) 0 = iteratedFDeriv ℂ k f x fun _ => y := by
  have h := iteratedFDeriv_comp_add_continuousLinearMap hs hf hx
    ((ContinuousLinearMap.id ℂ ℂ).smulRight y) k
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at h
  rw [iteratedDeriv_eq_iteratedFDeriv, h]
  simp

/-- **Cauchy estimates on a ball.** Let `f` be a map on a finite-dimensional complex normed space,
with values in a complex Banach space, complex differentiable on an open set containing the closed
ball of radius `R > 0` around `x`, with `‖f‖ ≤ M` on that ball. Then `‖D^k f(x)‖ ≤ M (k / R)^k`. -/
theorem norm_iteratedFDeriv_le_of_forall_mem_closedBall_norm_le (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) {x : E} {R M : ℝ} (hR : 0 < R) (hsub : closedBall x R ⊆ s)
    (hM : ∀ y ∈ closedBall x R, ‖f y‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℂ k f x‖ ≤ M * (k / R) ^ k := by
  have hcd := contDiffOn_infty hs hf
  have hdiff : ∀ m : ℕ, ∀ y ∈ s, DifferentiableAt ℂ (iteratedFDeriv ℂ m f) y := fun m y hy =>
    (hcd.contDiffAt (hs.mem_nhds hy)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top m)
  induction k generalizing x R M with
  | zero => simpa using hM x (mem_closedBall_self hR.le)
  | succ k ih =>
    rw [← norm_fderiv_iteratedFDeriv]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h := norm_fderiv_le_of_forall_mem_closedBall_norm_le hR
        (fun y hy => hdiff 0 y (hsub hy)) (fun y hy => by simpa using hM y hy)
      simpa [div_eq_mul_inv] using h
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkne : (k : ℝ) ≠ 0 := hk'.ne'
    have hRne : R ≠ 0 := hR.ne'
    set r := R / (k + 1) with hr
    have hr0 : 0 < r := by positivity
    have hrR : r < R := div_lt_self hR (by linarith)
    have hbound : ∀ y ∈ closedBall x r, ‖iteratedFDeriv ℂ k f y‖ ≤ M * ((k + 1) / R) ^ k := by
      intro y hy
      rw [mem_closedBall] at hy
      have hsub' : closedBall y (R - r) ⊆ closedBall x R :=
        closedBall_subset_closedBall' (by linarith)
      have h := ih (sub_pos.2 hrR) (hsub'.trans hsub) (fun z hz => hM z (hsub' hz))
      have he : (k : ℝ) / (R - r) = (k + 1) / R := by
        rw [div_eq_div_iff (sub_pos.2 hrR).ne' hR.ne', hr]
        field_simp
        ring
      rwa [he] at h
    have h := norm_fderiv_le_of_forall_mem_closedBall_norm_le hr0
      (fun y hy => hdiff k y (hsub (closedBall_subset_closedBall hrR.le hy))) hbound
    calc ‖fderiv ℂ (iteratedFDeriv ℂ k f) x‖ ≤ M * ((k + 1) / R) ^ k / r := h
      _ = M * (((k : ℝ) + 1) / R) ^ (k + 1) := by rw [hr, pow_succ]; field_simp
      _ = M * (((k + 1 : ℕ) : ℝ) / R) ^ (k + 1) := by push_cast; rfl

/-- **Cauchy estimates for Taylor coefficients.** Let `f` be a map on a finite-dimensional complex
normed space, with values in a complex Banach space, complex differentiable on an open set
containing the closed ball of radius `R > 0` around `x`, with `‖f‖ ≤ M` on that ball. Then
`‖D^k f(x)‖ / k! ≤ M (e / R)^k`. -/
theorem norm_iteratedFDeriv_div_factorial_le (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    {x : E} {R M : ℝ} (hR : 0 < R) (hsub : closedBall x R ⊆ s)
    (hM : ∀ y ∈ closedBall x R, ‖f y‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℂ k f x‖ / k ! ≤ M * (Real.exp 1 / R) ^ k := by
  have h1 := norm_iteratedFDeriv_le_of_forall_mem_closedBall_norm_le hs hf hR hsub hM k
  have h2 : (k : ℝ) ^ k / k ! ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hR.le))
  calc ‖iteratedFDeriv ℂ k f x‖ / k ! ≤ M * (k / R) ^ k / k ! := by gcongr
    _ = M * ((k : ℝ) ^ k / k !) / R ^ k := by rw [div_pow]; ring
    _ ≤ M * Real.exp 1 ^ k / R ^ k := by gcongr
    _ = M * (Real.exp 1 / R) ^ k := by rw [div_pow]; ring

/-- **The Taylor series of a holomorphic map converges to it.** Let `f` be a map on a
finite-dimensional complex normed space, with values in a complex Banach space, complex
differentiable on an open set containing the closed ball of radius `R > 0` around `x`. Then the
Taylor series `∑ₖ (k!)⁻¹ D^k f(x)` of `f` at `x` converges to `f` on the ball of radius `R / e`
around `x`. -/
theorem hasFPowerSeriesOnBall_of_differentiableOn (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    {x : E} {R : ℝ} (hR : 0 < R) (hsub : closedBall x R ⊆ s) :
    HasFPowerSeriesOnBall f (fun k => (k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k f x) x
      (ENNReal.ofReal (R / Real.exp 1)) := by
  set p : FormalMultilinearSeries ℂ E F := fun k => (k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k f x
    with hp
  have hdiffAt : ∀ y ∈ closedBall x R, DifferentiableAt ℂ f y :=
    fun y hy => (hf y (hsub hy)).differentiableAt (hs.mem_nhds (hsub hy))
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨M, hM⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
    fun y hy => (hdiffAt y hy).continuousAt.continuousWithinAt
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hρ0 : 0 < R / Real.exp 1 := div_pos hR he0
  have hρ : ((R / Real.exp 1).toNNReal : ℝ) = R / Real.exp 1 := Real.coe_toNNReal _ hρ0.le
  have hrad : ENNReal.ofReal (R / Real.exp 1) ≤ p.radius := by
    refine p.le_radius_of_bound M fun k => ?_
    rw [hρ, hp, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    calc ‖iteratedFDeriv ℂ k f x‖ / k ! * (R / Real.exp 1) ^ k
        ≤ M * (Real.exp 1 / R) ^ k * (R / Real.exp 1) ^ k := by
          gcongr; exact norm_iteratedFDeriv_div_factorial_le hs hf hR hsub hM k
      _ = M := by
          rw [mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm (Real.exp 1) R,
            div_self (mul_pos hR he0).ne', one_pow, mul_one]
  refine ⟨hrad, ENNReal.ofReal_pos.2 hρ0, fun {y} hy => ?_⟩
  rw [mem_eball, edist_zero_right, ← ofReal_norm,
    ENNReal.ofReal_lt_ofReal_iff hρ0] at hy
  have hy2 : 2 * ‖y‖ ≤ R := by
    have : R / Real.exp 1 ≤ R / 2 := div_le_div_of_nonneg_left hR.le two_pos he2.le
    linarith
  have hgd : DifferentiableOn ℂ (fun t : ℂ => f (x + t • y)) (closedBall 0 ((2 : ℝ≥0) : ℝ)) := by
    intro t ht
    rw [mem_closedBall, dist_zero_right, NNReal.coe_ofNat] at ht
    have hmem : x + t • y ∈ closedBall x R := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      nlinarith [norm_nonneg y]
    exact ((hdiffAt _ hmem).comp t (by fun_prop)).differentiableWithinAt
  have hsum := (hgd.hasFPowerSeriesOnBall two_pos).hasSum_iteratedFDeriv
    (y := (1 : ℂ)) (by simp [mem_eball, edist_zero_right])
  have hx : x ∈ s := hsub (mem_closedBall_self hR.le)
  simp only [zero_add, one_smul] at hsum
  refine hsum.congr_fun fun k => ?_
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_comp_line hs hf hx y k]
  simp [hp]

/-- A map on a finite-dimensional complex normed space, with values in a complex Banach space,
complex differentiable on a neighbourhood `s` of `x`, is analytic at `x`. -/
theorem analyticAt_of_differentiableOn_of_mem_nhds (hf : DifferentiableOn ℂ f s) {x : E}
    (hs : s ∈ 𝓝 x) : AnalyticAt ℂ f x := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hs
  exact ⟨_, _, hasFPowerSeriesOnBall_of_differentiableOn isOpen_ball (hf.mono hball)
    (half_pos hR) (closedBall_subset_ball (half_lt_self hR))⟩

/-- A map on a finite-dimensional complex normed space, with values in a complex Banach space,
complex differentiable on an open set `s`, is analytic at every point of `s`; see
`analyticAt_of_differentiableOn_of_mem_nhds` for a neighbourhood of the point instead of an open
set. -/
theorem analyticAt_of_differentiableOn (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) {x : E}
    (hx : x ∈ s) : AnalyticAt ℂ f x :=
  analyticAt_of_differentiableOn_of_mem_nhds hf (hs.mem_nhds hx)

/-- **Holomorphic maps of several complex variables are analytic.** A map on a finite-dimensional
complex normed space, with values in a complex Banach space, complex differentiable on an open set
`s`, is analytic on a neighbourhood of every point of `s`. -/
theorem analyticOnNhd_of_differentiableOn (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) :
    AnalyticOnNhd ℂ f s :=
  fun _ hx => analyticAt_of_differentiableOn hs hf hx

/-- On an open subset of a finite-dimensional complex normed space, a map with values in a complex
Banach space is analytic if and only if it is complex differentiable. -/
theorem analyticOnNhd_iff_differentiableOn_of_finiteDimensional (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s ↔ DifferentiableOn ℂ f s :=
  ⟨AnalyticOnNhd.differentiableOn, analyticOnNhd_of_differentiableOn hs⟩

/-- A map on a finite-dimensional complex normed space, with values in a complex Banach space,
complex differentiable on an open set, is `C^n` there for every `n`, including `n = ω`. -/
theorem contDiffOn_of_differentiableOn_of_isOpen (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    {n : WithTop ℕ∞} : ContDiffOn ℂ n f s :=
  (analyticOnNhd_of_differentiableOn hs hf).contDiffOn hs.uniqueDiffOn

/-! ### Cauchy estimates along complex lines and on polydiscs -/

/-- **Cauchy estimates along a complex line.** Let `f` be a map on a finite-dimensional complex
normed space, with values in a complex Banach space, complex differentiable on an open set `s`
containing the closed disc `{x + t • y : ‖t‖ ≤ 1}`, and bounded by `M` on its boundary circle. Then
`‖D^k f(x)(y, …, y)‖ ≤ k! M`. -/
theorem norm_iteratedFDeriv_apply_diag_le (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    {x y : E} {M : ℝ} (hsub : ∀ t : ℂ, ‖t‖ ≤ 1 → x + t • y ∈ s)
    (hM : ∀ t : ℂ, ‖t‖ = 1 → ‖f (x + t • y)‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℂ k f x fun _ => y‖ ≤ k ! * M := by
  have hx : x ∈ s := by simpa using hsub 0 (by simp)
  rw [← iteratedDeriv_comp_line hs hf hx y k]
  have hdc : DiffContOnCl ℂ (fun t : ℂ => f (x + t • y)) (ball 0 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ one_ne_zero]
    intro t ht
    have hts := hsub t (by simpa using ht)
    exact (((hf _ hts).differentiableAt (hs.mem_nhds hts)).comp t
      (by fun_prop)).differentiableWithinAt
  simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos hdc
    fun t ht => hM t (by simpa using ht)

end FiniteDimensional

section Polydisc

variable [CompleteSpace F] {n : ℕ} {f : (Fin n → ℂ) → F} {s : Set (Fin n → ℂ)}

/-- **Cauchy estimates on a polydisc, along complex lines.** Let `f`, with values in a complex
Banach space, be complex differentiable on an open subset of `ℂⁿ` containing the closed polydisc `P`
of centre `x` and polyradius `r`, with `‖f‖ ≤ M` on `P`. Then `‖D^k f(x)(y, …, y)‖ ≤ k! M` for every
`y` with `‖yᵢ‖ ≤ rᵢ` for all `i`. -/
theorem norm_iteratedFDeriv_apply_diag_le_of_polydisc (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) {x : Fin n → ℂ} {r : Fin n → ℝ} {M : ℝ}
    (hsub : univ.pi (fun i => closedBall (x i) (r i)) ⊆ s)
    (hM : ∀ z ∈ univ.pi (fun i => closedBall (x i) (r i)), ‖f z‖ ≤ M)
    {y : Fin n → ℂ} (hy : ∀ i, ‖y i‖ ≤ r i) (k : ℕ) :
    ‖iteratedFDeriv ℂ k f x fun _ => y‖ ≤ k ! * M := by
  have hmem : ∀ t : ℂ, ‖t‖ ≤ 1 → x + t • y ∈ univ.pi (fun i => closedBall (x i) (r i)) := by
    intro t ht i _
    rw [mem_closedBall, dist_eq_norm]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, norm_mul]
    calc ‖t‖ * ‖y i‖ ≤ 1 * r i := mul_le_mul ht (hy i) (norm_nonneg _) zero_le_one
      _ = r i := one_mul _
  exact norm_iteratedFDeriv_apply_diag_le hs hf (fun t ht => hsub (hmem t ht))
    (fun t ht => hM _ (hmem t ht.le)) k

/-- **Cauchy estimates on a polydisc, for mixed derivatives.** Let `f`, with values in a complex
Banach space, be complex differentiable on an open subset of `ℂⁿ` containing the closed polydisc `P`
of centre `x` and polyradius `r`, with every `rᵢ > 0` and `‖f‖ ≤ M` on `P`. Then for all vectors
`v₁, …, vₖ`, `‖D^k f(x)(v₁, …, vₖ)‖ ≤ M kᵏ ∏ⱼ ‖(vⱼ i / rᵢ)ᵢ‖`, where the norm on `ℂⁿ` is the sup
norm, so that each factor is `maxᵢ ‖vⱼ i‖ / rᵢ` when `n > 0` (and `0` when `n = 0`). -/
theorem norm_iteratedFDeriv_apply_le_of_polydisc (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) {x : Fin n → ℂ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) {M : ℝ}
    (hsub : univ.pi (fun i => closedBall (x i) (r i)) ⊆ s)
    (hM : ∀ z ∈ univ.pi (fun i => closedBall (x i) (r i)), ‖f z‖ ≤ M)
    (k : ℕ) (v : Fin k → Fin n → ℂ) :
    ‖iteratedFDeriv ℂ k f x v‖ ≤
      M * k ^ k * ∏ j, ‖(fun i => (r i : ℂ)⁻¹ * v j i : Fin n → ℂ)‖ := by
  -- the diagonal scaling by the polyradius, as a continuous linear map of `ℂⁿ`
  let A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun i => (r i : ℂ) • ContinuousLinearMap.proj i
  have hA : ∀ w i, A w i = r i * w i := fun w i => by simp [A]
  have hx : x ∈ s := hsub fun i _ => mem_closedBall_self (hr i).le
  set s' : Set (Fin n → ℂ) := (fun w => x + A w) ⁻¹' s with hs'def
  have hs' : IsOpen s' := hs.preimage (continuous_const.add A.continuous)
  have hg : DifferentiableOn ℂ (fun w => f (x + A w)) s' :=
    hf.comp ((differentiable_const x).add A.differentiable).differentiableOn fun _ hw => hw
  have hball : closedBall (0 : Fin n → ℂ) 1 ⊆ (fun w => x + A w) ⁻¹'
      univ.pi (fun i => closedBall (x i) (r i)) := by
    intro w hw i _
    rw [mem_closedBall, dist_zero_right] at hw
    change (x + A w) i ∈ closedBall (x i) (r i)
    rw [mem_closedBall, dist_eq_norm, Pi.add_apply, add_sub_cancel_left, hA, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hr i).le]
    calc r i * ‖w i‖ ≤ r i * 1 :=
          mul_le_mul_of_nonneg_left ((norm_le_pi_norm w i).trans hw) (hr i).le
      _ = r i := mul_one _
  have hbound := norm_iteratedFDeriv_le_of_forall_mem_closedBall_norm_le hs' hg one_pos
    (hball.trans (preimage_mono hsub)) (fun w hw => hM _ (hball hw)) k
  rw [iteratedFDeriv_comp_add_continuousLinearMap hs hf hx A k, div_one] at hbound
  -- write each `vⱼ` as `A wⱼ`
  set w : Fin k → Fin n → ℂ := fun j i => (r i : ℂ)⁻¹ * v j i with hw
  have hvw : v = fun j => A (w j) := by
    funext j i
    rw [hA, hw]
    field_simp [Complex.ofReal_ne_zero.2 (hr i).ne']
  have h := ((iteratedFDeriv ℂ k f x).compContinuousLinearMap fun _ => A).le_opNorm w
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, ← hvw] at h
  calc ‖iteratedFDeriv ℂ k f x v‖ ≤ _ := h
    _ ≤ M * k ^ k * ∏ j, ‖w j‖ := by gcongr

end Polydisc

end MathlibExt.SeveralComplexVariables
