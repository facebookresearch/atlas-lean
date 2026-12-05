/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The saddlepoint of a normal–exponential convolution

Write `v` for the Gaussian **variance** and `α` for the exponential **mean**. The cumulant
formula is used only for `θ < 1 / α`. On this interval the tilted exponential scale `q` obeys
`q' = q²`, which gives all higher cumulant derivatives. For `v > 0` and `α > 0` the smaller
quadratic root is the unique tilt with mean `x`. Substitution in the second-order tilted
formula gives the logarithm of the density approximation, not the logarithm of the exact density.

Reference: J. D. Silver, M. E. Ritchie and G. K. Smyth, *Microarray background correction:
maximum likelihood estimation for the normal–exponential convolution*, Biostatistics 10
(2009), §§2.2–2.3.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathlibExt.Probability

/-- The second-order tilted density formula at `x` for a cumulant function `K` and tilt `t`.
Its statistical interpretation requires `K' t = x` and positive curvature `H = K'' t`.
The standardized derivatives are `ρᵣ = K⁽ʳ⁾(t) / (√H)ʳ`. This expression does not assert that
it integrates to one, or put an error bound on the approximation. -/
noncomputable def secondOrderTilt (K : ℝ → ℝ) (t x : ℝ) : ℝ :=
  let H := iteratedDeriv 2 K t
  let ρ (r : ℕ) := iteratedDeriv r K t / (Real.sqrt H) ^ r
  Real.exp (K t - t * x) / Real.sqrt (2 * Real.pi * H) * Real.exp (ρ 4 / 8 - 5 * (ρ 3) ^ 2 / 24)

namespace NormalExponential

/-- Closed form of the cumulant on `θ < 1 / α` for independent normal and exponential summands. -/
noncomputable def cumulant (μ v α θ : ℝ) : ℝ :=
  μ * θ + v * θ ^ 2 / 2 - Real.log (1 - α * θ)

/-- Mean of the exponential summand after tilting, on `θ < 1 / α` with `α > 0`. -/
noncomputable def tiltedScale (α θ : ℝ) : ℝ := α / (1 - α * θ)

private theorem denom_pos {α t : ℝ} (ha : 0 < α) (ht : t < 1 / α) : 0 < 1 - α * t := by
  exact sub_pos.mpr (by simpa only [mul_comm α t] using (lt_div_iff₀ ha).mp ht)

private theorem hasDerivAt_scale {α t : ℝ} (ha : 0 < α) (ht : t < 1 / α) :
    HasDerivAt (tiltedScale α) (tiltedScale α t ^ 2) t := by
  have hd := ((hasDerivAt_id' t).const_mul α).const_sub 1
  change HasDerivAt (fun s : ℝ => α / (1 - α * s)) ((α / (1 - α * t)) ^ 2) t
  refine ((hasDerivAt_const t α).fun_div hd (denom_pos ha ht).ne').congr_deriv ?_
  rw [div_pow]
  ring

/-- The first derivative is the sum of the two tilted means. -/
theorem hasDerivAt_cumulant (μ v : ℝ) {α t : ℝ} (ha : 0 < α) (ht : t < 1 / α) :
    HasDerivAt (cumulant μ v α) (μ + v * t + tiltedScale α t) t := by
  have hd : HasDerivAt (fun s : ℝ => 1 - α * s) (-α) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul α).const_sub 1
  have houter : HasDerivAt Real.log (1 - α * t)⁻¹ (1 - α * t) :=
    Real.hasDerivAt_log (denom_pos ha ht).ne'
  have hcomp := houter.comp t hd
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - α * s)) ((1 - α * t)⁻¹ * -α) t := by
    simpa only [Function.comp_def] using hcomp
  have hp : HasDerivAt (fun s : ℝ => μ * s + v * s ^ 2 / 2) (μ + v * t) t := by
    refine (((hasDerivAt_id' t).const_mul μ).fun_add
      (((hasDerivAt_pow 2 t).const_mul v).div_const 2)).congr_deriv ?_
    ring
  change HasDerivAt (fun s : ℝ => μ * s + v * s ^ 2 / 2 - Real.log (1 - α * s))
    (μ + v * t + tiltedScale α t) t
  refine (hp.fun_sub hlog).congr_deriv ?_
  rw [tiltedScale, div_eq_mul_inv]
  ring

/-- The curvature is `v + (α / (1 - αt))²`. -/
theorem iteratedDeriv_two (μ v : ℝ) {α t : ℝ} (ha : 0 < α) (ht : t < 1 / α) :
    iteratedDeriv 2 (cumulant μ v α) t = v + tiltedScale α t ^ 2 := by
  have he : deriv (cumulant μ v α) =ᶠ[𝓝 t] fun s => μ + v * s + tiltedScale α s := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact (hasDerivAt_cumulant μ v ha hs).deriv
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  simpa only [mul_one] using
    ((((hasDerivAt_id' t).const_mul v).const_add μ).fun_add (hasDerivAt_scale ha ht)).deriv

/-- The tilted variance is strictly positive throughout the admissible interval. -/
theorem iteratedDeriv_two_pos (μ : ℝ) {v α t : ℝ} (hv : 0 < v) (ha : 0 < α) (ht : t < 1 / α) :
    0 < iteratedDeriv 2 (cumulant μ v α) t := by
  rw [iteratedDeriv_two μ v ha ht]
  exact add_pos_of_pos_of_nonneg hv (sq_nonneg _)

/-- Every derivative of order `r = n + 3` is `(r-1)!` times the `r`th power of the tilted scale. -/
theorem iteratedDeriv_add_three (n : ℕ) (μ v : ℝ) {α t : ℝ} (ha : 0 < α) (ht : t < 1 / α) :
    iteratedDeriv (n + 3) (cumulant μ v α) t =
      ((n + 2).factorial : ℝ) * tiltedScale α t ^ (n + 3) := by
  induction n generalizing t with
  | zero =>
    have he : iteratedDeriv 2 (cumulant μ v α) =ᶠ[𝓝 t] fun s => v + tiltedScale α s ^ 2 := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact iteratedDeriv_two μ v ha hs
    change iteratedDeriv (2 + 1) (cumulant μ v α) t = _
    rw [iteratedDeriv_succ, he.deriv_eq, (((hasDerivAt_scale ha ht).fun_pow 2).const_add v).deriv]
    norm_num [Nat.factorial]
    ring
  | succ n ih =>
    have he : iteratedDeriv (n + 3) (cumulant μ v α) =ᶠ[𝓝 t]
        fun s => ((n + 2).factorial : ℝ) * tiltedScale α s ^ (n + 3) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      exact ih hs
    change iteratedDeriv ((n + 3) + 1) (cumulant μ v α) t = _
    rw [iteratedDeriv_succ, he.deriv_eq,
      (((hasDerivAt_scale ha ht).fun_pow (n + 3)).const_mul ((n + 2).factorial : ℝ)).deriv]
    change _ = (((n + 2) + 1).factorial : ℝ) * tiltedScale α t ^ ((n + 2) + 2)
    rw [Nat.factorial_succ (n + 2), Nat.cast_mul, show n + 3 - 1 = n + 2 by omega,
      pow_add (tiltedScale α t) (n + 2) 2]
    ring

/-- At every observation the smaller quadratic root is the candidate saddlepoint. -/
noncomputable def saddlepoint (μ v α x : ℝ) : ℝ :=
  let y := x - μ
  (v + α * y - Real.sqrt ((v - α * y) ^ 2 + 4 * v * α ^ 2)) / (2 * v * α)

private theorem radical_bounds {v α : ℝ} (hv : 0 < v) (ha : 0 < α) (y : ℝ) :
    let d := Real.sqrt ((v - α * y) ^ 2 + 4 * v * α ^ 2)
    α * y - v < d ∧ v - α * y < d := by
  let d := Real.sqrt ((v - α * y) ^ 2 + 4 * v * α ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hsq : d ^ 2 = (v - α * y) ^ 2 + 4 * v * α ^ 2 := Real.sq_sqrt (by positivity)
  have h : ∀ z : ℝ, z ^ 2 = (v - α * y) ^ 2 → z < d := by
    intro z hz
    by_contra! hn
    have hprod := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ z + d by linarith)
    nlinarith only [hprod, hz, hsq, mul_pos hv (sq_pos_of_pos ha)]
  exact ⟨h _ (by ring), h _ rfl⟩

/-- The pole lies strictly between the two quadratic roots. -/
theorem roots_straddle_pole (μ x : ℝ) {v α : ℝ} (hv : 0 < v) (ha : 0 < α) :
    saddlepoint μ v α x < 1 / α ∧ 1 / α <
      (v + α * (x - μ) + Real.sqrt ((v - α * (x - μ)) ^ 2 + 4 * v * α ^ 2)) / (2 * v * α) := by
  obtain ⟨hm, hp⟩ := radical_bounds hv ha (x - μ)
  have hden : 0 < 2 * v * α := by positivity
  have hcancel : 1 / α * (2 * v * α) = 2 * v := by field_simp [ha.ne']
  simp only [saddlepoint, div_lt_iff₀ hden, lt_div_iff₀ hden, hcancel]
  constructor <;> linarith

/-- Rationalizing the numerator avoids subtracting two almost equal numbers at the mean.
The conjugate denominator is positive for every observation. -/
theorem saddlepoint_rationalized (μ x : ℝ) {v α : ℝ} (hv : 0 < v) (ha : 0 < α) :
    let y := x - μ
    let d := Real.sqrt ((v - α * y) ^ 2 + 4 * v * α ^ 2)
    saddlepoint μ v α x = 2 * (y - α) / (v + α * y + d) := by
  let y := x - μ
  let d := Real.sqrt ((v - α * y) ^ 2 + 4 * v * α ^ 2)
  have h : v - α * y < d := (radical_bounds hv ha y).2
  have hd : d ^ 2 = (v - α * y) ^ 2 + 4 * v * α ^ 2 := Real.sq_sqrt (by positivity)
  change (v + α * y - d) / (2 * v * α) = 2 * (y - α) / (v + α * y + d)
  have hden : 0 < 2 * v * α := by positivity
  apply (div_eq_div_iff hden.ne' (ne_of_gt (show 0 < v + α * y + d by linarith))).2
  nlinarith only [hd]

private theorem root_quadratic (μ x : ℝ) {v α : ℝ} (hv : 0 < v) (ha : 0 < α) :
    let t := saddlepoint μ v α x
    let y := x - μ
    v * α * t ^ 2 - (v + α * y) * t + (y - α) = 0 := by
  let y := x - μ
  let b := v + α * y
  let d := Real.sqrt ((v - α * y) ^ 2 + 4 * v * α ^ 2)
  let t := saddlepoint μ v α x
  have hs : 2 * v * α * t = b - d := by
    dsimp [t, saddlepoint, b, d, y]
    field_simp [hv.ne', ha.ne']
  have hd : d ^ 2 = (v - α * y) ^ 2 + 4 * v * α ^ 2 := Real.sq_sqrt (by positivity)
  have h : 4 * (v * α) * (v * α * t ^ 2 - b * t + (y - α)) = 0 := calc
    _ = (2 * v * α * t - b) ^ 2 - (b ^ 2 - 4 * (v * α) * (y - α)) := by ring
    _ = 0 := by
      rw [hs, show b - d - b = -d by ring]
      dsimp [b]
      nlinarith only [hd]
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- The derivative at the smaller root equals the specified observation. -/
theorem deriv_at_saddlepoint (μ x : ℝ) {v α : ℝ} (hv : 0 < v) (ha : 0 < α) :
    deriv (cumulant μ v α) (saddlepoint μ v α x) = x := by
  let t := saddlepoint μ v α x
  have ht : t < 1 / α := (roots_straddle_pole μ x hv ha).1
  have hp : v * α * t ^ 2 - (v + α * (x - μ)) * t + (x - μ - α) = 0 :=
    root_quadratic μ x hv ha
  have h : tiltedScale α t = x - (μ + v * t) := by
    change α / (1 - α * t) = _
    apply (div_eq_iff (denom_pos ha ht).ne').2
    nlinarith only [hp]
  rw [(hasDerivAt_cumulant μ v ha ht).deriv]
  change μ + v * t + tiltedScale α t = x
  rw [h]
  ring

/-- The tilted mean is strictly increasing on the full admissible half-line. -/
theorem strictMonoOn_deriv (μ : ℝ) {v α : ℝ} (hv : 0 < v) (ha : 0 < α) :
    StrictMonoOn (deriv (cumulant μ v α)) (Iio (1 / α)) := by
  intro s hs t ht hst
  rw [(hasDerivAt_cumulant μ v ha hs).deriv, (hasDerivAt_cumulant μ v ha ht).deriv]
  have hq : tiltedScale α s ≤ tiltedScale α t := by
    change α / (1 - α * s) ≤ α / (1 - α * t)
    apply div_le_div_of_nonneg_left ha.le (denom_pos ha ht)
    linarith [mul_lt_mul_of_pos_left hst ha]
  linarith [mul_lt_mul_of_pos_left hst hv]

/-- The inverse of the tilted mean on `(-∞,1/α)`, for every real `x`. -/
theorem saddlepoint_iff (μ x : ℝ) {v α t : ℝ} (hv : 0 < v) (ha : 0 < α) :
    (t < 1 / α ∧ deriv (cumulant μ v α) t = x) ↔ t = saddlepoint μ v α x := by
  have ht := (roots_straddle_pole μ x hv ha).1
  have hx := deriv_at_saddlepoint μ x hv ha
  constructor
  · rintro ⟨h, e⟩
    exact (strictMonoOn_deriv μ hv ha).injOn h ht (e.trans hx.symm)
  · rintro rfl
    exact ⟨ht, hx⟩

/-- Second-order tilted approximation to the normal–exponential density at `x`, for `v, α > 0`. -/
noncomputable def densityApprox (μ v α x : ℝ) : ℝ :=
  secondOrderTilt (cumulant μ v α) (saddlepoint μ v α x) x

/-- With `q` the tilted scale, `H = v + q²` and `u = q²/H`, the Edgeworth exponent is
`3u²/4 - 5u³/6`. The prefactor uses the *untilting* exponent `K(t) - tx`. -/
theorem densityApprox_eq (μ x : ℝ) {v α : ℝ} (hv : 0 < v) (ha : 0 < α) :
    let t := saddlepoint μ v α x
    let q := tiltedScale α t
    let H := v + q ^ 2
    let u := q ^ 2 / H
    densityApprox μ v α x = Real.exp (cumulant μ v α t - t * x) / Real.sqrt (2 * Real.pi * H) *
      Real.exp (3 * u ^ 2 / 4 - 5 * u ^ 3 / 6) := by
  let t := saddlepoint μ v α x
  let q := tiltedScale α t
  let H := v + q ^ 2
  have ht : t < 1 / α := (roots_straddle_pole μ x hv ha).1
  have hH : 0 < H := add_pos_of_pos_of_nonneg hv (sq_nonneg q)
  have h2 : iteratedDeriv 2 (cumulant μ v α) t = H := iteratedDeriv_two μ v ha ht
  have h3 : iteratedDeriv 3 (cumulant μ v α) t = 2 * q ^ 3 := by
    simpa [Nat.factorial] using iteratedDeriv_add_three 0 μ v ha ht
  have h4 : iteratedDeriv 4 (cumulant μ v α) t = 6 * q ^ 4 := by
    convert iteratedDeriv_add_three 1 μ v ha ht using 1
    norm_num [Nat.factorial, q]
  have hsq := Real.sq_sqrt hH.le
  have e4 : Real.sqrt H ^ 4 = H ^ 2 := calc
    _ = (Real.sqrt H ^ 2) ^ 2 := by ring
    _ = _ := by rw [hsq]
  have e6 : (Real.sqrt H ^ 3) ^ 2 = H ^ 3 := calc
    _ = (Real.sqrt H ^ 2) ^ 3 := by ring
    _ = _ := by rw [hsq]
  have hc : (6 * q ^ 4 / Real.sqrt H ^ 4) / 8 - 5 * (2 * q ^ 3 / Real.sqrt H ^ 3) ^ 2 / 24 =
      3 * (q ^ 2 / H) ^ 2 / 4 - 5 * (q ^ 2 / H) ^ 3 / 6 := by
    rw [e4, div_pow, e6]
    field_simp [hH.ne']
    ring
  change secondOrderTilt (cumulant μ v α) t x = Real.exp (cumulant μ v α t - t * x) /
    Real.sqrt (2 * Real.pi * H) * Real.exp (3 * (q ^ 2 / H) ^ 2 / 4 - 5 * (q ^ 2 / H) ^ 3 / 6)
  simp only [secondOrderTilt, h2, h3, h4, hc]

/-- The tilted approximation is strictly positive for every real observation. -/
theorem densityApprox_pos (μ x : ℝ) {v α : ℝ} (hv : 0 < v) (ha : 0 < α) :
    0 < densityApprox μ v α x := by
  rw [densityApprox_eq μ x hv ha]
  positivity

/-- The logarithm of the approximation, with no derivative operators or density evaluations. -/
theorem log_densityApprox (μ x : ℝ) {v α : ℝ} (hv : 0 < v) (ha : 0 < α) :
    let t := saddlepoint μ v α x
    let q := tiltedScale α t
    let H := v + q ^ 2
    let u := q ^ 2 / H
    Real.log (densityApprox μ v α x) = (μ - x) * t + v * t ^ 2 / 2 - Real.log (1 - α * t) -
      Real.log (2 * Real.pi * H) / 2 + 3 * u ^ 2 / 4 - 5 * u ^ 3 / 6 := by
  let t := saddlepoint μ v α x
  let H := v + tiltedScale α t ^ 2
  have hH : 0 < H := add_pos_of_pos_of_nonneg hv (sq_nonneg _)
  have hπH : 0 < 2 * Real.pi * H := by positivity
  have hs := Real.sqrt_pos.2 hπH
  dsimp only
  rw [densityApprox_eq μ x hv ha, Real.log_mul (div_pos (Real.exp_pos _) hs).ne'
    (Real.exp_pos _).ne', Real.log_div (Real.exp_pos _).ne' hs.ne', Real.log_exp, Real.log_exp,
    Real.log_sqrt hπH.le]
  unfold cumulant
  ring

end NormalExponential
end MathlibExt.Probability
