/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TuringBranches
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import MathlibExt.Analysis.ODE.ConstantInputRelaxation

/-!
# School-contact threshold for the dominant growth rate of a two-group SIR outbreak

Split a population into a schooling group `1` and a non-schooling group `2` (indices `0` and `1`
in Lean) with SIR dynamics, transmission rates `β_ij` from group `j` to group `i`, and time
measured in units of the infectious period (`sirField`). At the disease-free state `(S(0), 0)` the
infected equations linearize to `I' = (A - Id) I` (`IsLinearizedSolution`), with the reproduction
matrix `A = (β_ij S_i(0))` (`reproductionMatrix`).

With `a₁₂, a₂₁, a₂₂ > 0` fixed, the leading eigenvalue `λmax(a₁₁)` of `!![a₁₁, a₁₂; a₂₁, a₂₂]`
(`MathlibExt.Biology.Dynamics.TuringBranches.leadingEigenvalue`) is a strictly increasing,
strictly convex function of the in-school entry `a₁₁`, and its slope is a sigmoid in `a₁₁` whose
inflection is at `a₁₁ = a₂₂`. For `a₁₁ = β₁₁ S_1(0)` and `a₂₂ = β₂₂ S_2(0)` with `S_1(0) > 0`,
this is the in-school transmission rate `β₁₁ = β₂₂ S_2(0) / S_1(0)`.

## Main definitions

* `sirField`: the two-group SIR vector field.
* `reproductionMatrix`: the reproduction matrix `A = (β_ij S_i(0))`.
* `IsLinearizedSolution`: the solutions of `I' = (A - Id) I` for `t ≥ 0` with a given `I(0)`.

## Main results

* `school_contact_threshold`: let `a₁₂, a₂₁, a₂₂ > 0`. The infected equations linearize to
  `I' = (A - Id) I` at every disease-free state, and for `S_1(0) > 0` the entries of
  `A = (β_ij S_i(0))` satisfy `a₁₁ < a₂₂` iff `β₁₁ < β₂₂ S_2(0) / S_1(0)`, and likewise with `=`.
  For every real `a₁₁` the eigenvalues of `!![a₁₁, a₁₂; a₂₁, a₂₂]` are real numbers
  `λmin < λmax`, and `λmax` is given by the explicit formula. For every `I(0)`, the function
  `e^{-t} (e^{λmax t} W + e^{λmin t} V)` solves the linearized system for `t ≥ 0` and every
  solution equals it there, where `W + V = I(0)`, `A W = λmax W`, `A V = λmin V`, and both
  components of `W` are positive when `I(0) ≥ 0` and `I(0) ≠ 0`. The function `λmax` is strictly
  increasing and strictly convex, with the explicit slope `λ'max`, which is strictly increasing
  with values in `(0, 1)` and limits `0` and `1` at `-∞` and `∞`, satisfies
  `λ'max(0) < a₁₂ a₂₁ / a₂₂²` and `λ'max(2 a₂₂) > 1 - a₁₂ a₂₁ / a₂₂²`, is point-symmetric about
  `a₂₂`, is strictly convex for `a₁₁ ≤ a₂₂` and strictly concave for `a₁₁ ≥ a₂₂`, and changes
  fastest at `a₂₂`. For
  `0 < α < a₂₂ / √(a₁₂ a₂₁)` the two ratio bounds `≥ 2α / (√(4 + α²) - α)` hold. For
  `0 ≤ b < b'`, `I(0) ≥ 0` with `I(0) ≠ 0` and every `k > 0`, the deviation of the infected curve
  caused by raising `a₁₁` from `0` to `b'` eventually exceeds `k` times the deviation caused by
  raising it to `b`, in each group and in the sup norm.

## Implementation notes

The eigenvalues come from `MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_isCharRoot`
and the uniqueness of solutions from Mathlib's `ODE_solution_unique`. The source's Lemma A.1 calls
both eigenvalues positive, but `λmin > 0` holds only when `det A > 0`; nothing here uses it.

## References

* A. Gandolfi, A. Aspri, E. Beretta, K. Jamshad and M. Jiang, *A new threshold reveals the
  uncertainty about the effect of school opening on diffusion of Covid-19*, arXiv:2104.04136v2
  (2021), Methods A.2–A.5 and Appendices B–D; published in Sci. Rep. 12 (2022) 3012,
  doi:10.1038/s41598-022-06540-w, Methods and Appendices A–C.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix

namespace Domains.Biology.Epidemiology.TwoGroupSIRContactThreshold

open MathlibExt.Biology.Dynamics.TuringBranches (leadingEigenvalue)

/-- **Two-group SIR model.** For transmission rates `β = (β_ij)` from group `j` to group `i`
(`i, j ∈ Fin 2`) and time measured in units of the infectious period, the vector field of
`S_i' = -S_i ∑_j β_ij I_j`, `I_i' = S_i ∑_j β_ij I_j - I_i`, `R_i' = I_i` at the state
`x = (S, I, R)`.

Source: A. Gandolfi, A. Aspri, E. Beretta, K. Jamshad and M. Jiang, arXiv:2104.04136v2 (2021),
Methods, system (9); Sci. Rep. 12 (2022) 3012, system (9). -/
def sirField (β : Matrix (Fin 2) (Fin 2) ℝ) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (fun i => -(x.1 i * ∑ j, β i j * x.2.1 j), fun i => x.1 i * ∑ j, β i j * x.2.1 j - x.2.1 i,
    fun i => x.2.1 i)

/-- **Reproduction matrix of the two-group SIR model.** For transmission rates `β = (β_ij)` and
initial susceptible numbers `S₀ = (S_1(0), S_2(0))`, the matrix `A` with entries
`a_ij = β_ij S_i(0)`, that is `A = !![β₁₁ S_1(0), β₁₂ S_1(0); β₂₁ S_2(0), β₂₂ S_2(0)]`
(indices `0, 1` in Lean for the groups `1, 2`).

Source: A. Gandolfi, A. Aspri, E. Beretta, K. Jamshad and M. Jiang, arXiv:2104.04136v2 (2021),
Methods, Eq. (12); Sci. Rep. 12 (2022) 3012, Eq. (12). -/
def reproductionMatrix (β : Matrix (Fin 2) (Fin 2) ℝ) (S₀ : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => β i j * S₀ i

/-- **Linearized infected system of the two-group SIR model.** `I` solves `I' = (A - Id) I` for
`t ≥ 0` with `I(0) = I₀`: `I 0 = I₀`, and at every `t ≥ 0` the function `I` has derivative
`(A - 1) *ᵥ I t` within `[0, ∞)` (a right derivative at `t = 0`).

Source: A. Gandolfi, A. Aspri, E. Beretta, K. Jamshad and M. Jiang, arXiv:2104.04136v2 (2021),
Methods, Eq. (11); Sci. Rep. 12 (2022) 3012, Eq. (11). -/
def IsLinearizedSolution (A : Matrix (Fin 2) (Fin 2) ℝ) (I₀ : Fin 2 → ℝ) (I : ℝ → Fin 2 → ℝ) :
    Prop :=
  I 0 = I₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt I ((A - 1) *ᵥ I t) (Ici 0) t

/-! ### The slope as a function of `u = a₁₁ - a₂₂` -/

section Slope

variable {p : ℝ}

-- The slope `σ(u) = 1/2 + u / (2 √(u² + 4p))` of the dominant eigenvalue at `a₁₁ = a₂₂ + u`,
-- where `p = a₁₂ a₂₁`.
private noncomputable def slope (p u : ℝ) : ℝ := 1 / 2 + u / (2 * √(u ^ 2 + 4 * p))

-- Its derivative `σ'(u) = 2p / √(u² + 4p)³`.
private noncomputable def slopeDeriv (p u : ℝ) : ℝ := 2 * p / √(u ^ 2 + 4 * p) ^ 3

private theorem sqrt_disc_pos (hp : 0 < p) (u : ℝ) : 0 < √(u ^ 2 + 4 * p) :=
  Real.sqrt_pos.2 (by positivity)

private theorem sq_sqrt_disc (hp : 0 < p) (u : ℝ) : √(u ^ 2 + 4 * p) ^ 2 = u ^ 2 + 4 * p :=
  Real.sq_sqrt (by positivity)

private theorem abs_lt_sqrt_disc (hp : 0 < p) (u : ℝ) : |u| < √(u ^ 2 + 4 * p) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)

private theorem hasDerivAt_sqrt_disc (hp : 0 < p) (u : ℝ) :
    HasDerivAt (fun v => √(v ^ 2 + 4 * p)) (u / √(u ^ 2 + 4 * p)) u := by
  have h := ((hasDerivAt_pow 2 u).add_const (4 * p)).sqrt (by positivity : u ^ 2 + 4 * p ≠ 0)
  convert h using 1
  have := sqrt_disc_pos hp u
  field_simp
  norm_num
  ring

private theorem hasDerivAt_slope (hp : 0 < p) (u : ℝ) :
    HasDerivAt (slope p) (slopeDeriv p u) u := by
  have hs := sqrt_disc_pos hp u
  have h2 := sq_sqrt_disc hp u
  have hq := ((hasDerivAt_id u).div ((hasDerivAt_sqrt_disc hp u).const_mul 2)
    (by positivity)).const_add (1 / 2)
  convert hq using 1
  · funext v
    simp only [slope, Pi.div_apply, id]
  · unfold slopeDeriv
    simp only [id]
    generalize √(u ^ 2 + 4 * p) = s at hs h2 ⊢
    field_simp
    nlinarith [h2]

private theorem slope_pos (hp : 0 < p) (u : ℝ) : 0 < slope p u := by
  have hs := sqrt_disc_pos hp u
  have ha := abs_lt_sqrt_disc hp u
  have h : -√(u ^ 2 + 4 * p) < u := by linarith [neg_abs_le u]
  unfold slope
  rw [div_add_div _ _ (by norm_num) (by positivity)]
  apply div_pos _ (by positivity)
  nlinarith

private theorem slope_lt_one (hp : 0 < p) (u : ℝ) : slope p u < 1 := by
  have hs := sqrt_disc_pos hp u
  have ha := abs_lt_sqrt_disc hp u
  have h : u < √(u ^ 2 + 4 * p) := lt_of_le_of_lt (le_abs_self u) ha
  unfold slope
  rw [div_add_div _ _ (by norm_num) (by positivity), div_lt_one (by positivity)]
  nlinarith

private theorem slope_neg (p u : ℝ) : slope p (-u) = 1 - slope p u := by
  simp only [slope, neg_sq]
  ring

private theorem strictMono_slope (hp : 0 < p) : StrictMono (slope p) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_slope hp) fun u => by
    have := sqrt_disc_pos hp u
    unfold slopeDeriv
    positivity

private theorem tendsto_div_sqrt_disc (hp : 0 < p) :
    Tendsto (fun u => u / √(u ^ 2 + 4 * p)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun u : ℝ => 4 * p / u ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun u : ℝ => (√(1 + 4 * p / u ^ 2))⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1).sqrt.inv₀ (by simp)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  have e : u ^ 2 + 4 * p = u ^ 2 * (1 + 4 * p / u ^ 2) := by field_simp
  rw [e, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le]
  have : 0 < √(1 + 4 * p / u ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

private theorem tendsto_slope_atTop (hp : 0 < p) : Tendsto (slope p) atTop (𝓝 1) := by
  have h := ((tendsto_div_sqrt_disc hp).div_const 2).const_add (1 / 2)
  rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at h
  refine h.congr fun u => ?_
  simp only [slope]
  ring

private theorem tendsto_slope_atBot (hp : 0 < p) : Tendsto (slope p) atBot (𝓝 0) := by
  have h := ((tendsto_slope_atTop hp).comp tendsto_neg_atBot_atTop).const_sub 1
  rw [sub_self] at h
  refine h.congr fun u => ?_
  simp [slope_neg]

private theorem slopeDeriv_lt_of_sq_lt (hp : 0 < p) {u v : ℝ} (h : v ^ 2 < u ^ 2) :
    slopeDeriv p u < slopeDeriv p v := by
  have hv := sqrt_disc_pos hp v
  have hlt : √(v ^ 2 + 4 * p) < √(u ^ 2 + 4 * p) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (pow_lt_pow_left₀ hlt hv.le (by norm_num))

private theorem strictMonoOn_slopeDeriv (hp : 0 < p) : StrictMonoOn (slopeDeriv p) (Iio 0) :=
  fun u hu v hv huv => slopeDeriv_lt_of_sq_lt hp (by
    simp only [mem_Iio] at hu hv
    nlinarith)

private theorem strictAntiOn_slopeDeriv (hp : 0 < p) : StrictAntiOn (slopeDeriv p) (Ioi 0) :=
  fun u hu v hv huv => slopeDeriv_lt_of_sq_lt hp (by
    simp only [mem_Ioi] at hu hv
    nlinarith)

private theorem slopeDeriv_lt_zero (hp : 0 < p) {u : ℝ} (hu : u ≠ 0) :
    slopeDeriv p u < slopeDeriv p 0 :=
  slopeDeriv_lt_of_sq_lt hp (by
    rw [zero_pow two_ne_zero]
    exact lt_of_le_of_ne (sq_nonneg u) (Ne.symm (pow_ne_zero 2 hu)))

-- `σ(-a) < p / a²` for `a > 0`: the slope at `a₁₁ = 0` is small when `a₂₂² ≫ a₁₂ a₂₁`.
private theorem slope_neg_lt (hp : 0 < p) {a : ℝ} (ha : 0 < a) : slope p (-a) < p / a ^ 2 := by
  have hS := sqrt_disc_pos hp a
  have h2 := sq_sqrt_disc hp a
  have hgt : a < √(a ^ 2 + 4 * p) := by
    have := abs_lt_sqrt_disc hp a
    rwa [abs_of_pos ha] at this
  simp only [slope, neg_sq]
  rw [lt_div_iff₀ (by positivity)]
  have key : 0 < (√(a ^ 2 + 4 * p) - a) ^ 2 * (√(a ^ 2 + 4 * p) + 2 * a) :=
    mul_pos (pow_pos (sub_pos.2 hgt) 2) (by linarith)
  have e : (1 / 2 + -a / (2 * √(a ^ 2 + 4 * p))) * a ^ 2 =
      (√(a ^ 2 + 4 * p) * a ^ 2 - a ^ 3) / (2 * √(a ^ 2 + 4 * p)) := by
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith

-- The values of the slope at `±α √p`, where the source evaluates it.
private theorem slope_alpha (hp : 0 < p) {α : ℝ} (hα : 0 < α) :
    slope p (α * √p) = 1 / 2 + α / (2 * √(4 + α ^ 2)) := by
  have hc := Real.sqrt_pos.2 hp
  have hr : 0 < √(4 + α ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e : (α * √p) ^ 2 + 4 * p = p * (4 + α ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hp.le]
    ring
  rw [slope, e, Real.sqrt_mul hp.le]
  field_simp

private theorem slope_ratio (hp : 0 < p) {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hαa : α * √p < a) :
    0 < slope p (-(α * √p)) - slope p (-a) ∧ 0 < slope p a - slope p (α * √p) ∧
      2 * α / (√(4 + α ^ 2) - α) ≤
        (slope p (α * √p) - slope p (-(α * √p))) / (slope p (-(α * √p)) - slope p (-a)) ∧
      2 * α / (√(4 + α ^ 2) - α) ≤
        (slope p (α * √p) - slope p (-(α * √p))) / (slope p a - slope p (α * √p)) := by
  have hc := Real.sqrt_pos.2 hp
  have hc2 := Real.sq_sqrt hp.le
  set r := √(4 + α ^ 2) with hr_def
  set S := √(a ^ 2 + 4 * p) with hS_def
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 4 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hS : 0 < S := sqrt_disc_pos hp a
  have hS2 : S ^ 2 = a ^ 2 + 4 * p := sq_sqrt_disc hp a
  have hSa : a < S := by
    have := abs_lt_sqrt_disc hp a
    rwa [abs_of_pos ha] at this
  have hrα : α < r := by nlinarith
  have hαS : α * S < a * r := by
    have h2 : (α * S) ^ 2 < (a * r) ^ 2 := by
      have : (α * √p) ^ 2 < a ^ 2 := pow_lt_pow_left₀ hαa (by positivity) (by norm_num)
      rw [mul_pow, hc2] at this
      rw [mul_pow, mul_pow, hS2, hr2]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  have h1 : slope p (α * √p) = 1 / 2 + α / (2 * r) := slope_alpha hp hα
  have h2 : slope p (-(α * √p)) = 1 / 2 - α / (2 * r) := by
    rw [slope_neg, h1]
    ring
  have h3 : slope p a = 1 / 2 + a / (2 * S) := rfl
  have h4 : slope p (-a) = 1 / 2 - a / (2 * S) := by
    rw [slope_neg, h3]
    ring
  have hN : slope p (α * √p) - slope p (-(α * √p)) = α / r := by
    rw [h1, h2]
    field_simp
    ring
  have hD : slope p (-(α * √p)) - slope p (-a) = (a * r - α * S) / (2 * S * r) := by
    rw [h2, h4]
    field_simp
    ring
  have hD' : slope p a - slope p (α * √p) = (a * r - α * S) / (2 * S * r) := by
    rw [h1, h3]
    field_simp
    ring
  have hpos : 0 < (a * r - α * S) / (2 * S * r) := div_pos (by linarith) (by positivity)
  have hbound : 2 * α / (r - α) ≤ α / r / ((a * r - α * S) / (2 * S * r)) := by
    rw [show α / r / ((a * r - α * S) / (2 * S * r)) = 2 * α * S / (a * r - α * S) by
      field_simp]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hα hr]
  refine ⟨hD ▸ hpos, hD' ▸ hpos, ?_, ?_⟩
  · rw [hN, hD]
    exact hbound
  · rw [hN, hD']
    exact hbound

end Slope

/-! ### The dominant eigenvalue as a function of the in-school entry -/

section Growth

variable {a₁₂ a₂₁ a₂₂ : ℝ}

private theorem leadingEigenvalue_eq (x a₁₂ a₂₁ a₂₂ : ℝ) :
    leadingEigenvalue !![x, a₁₂; a₂₁, a₂₂] =
      (x + a₂₂ + √((x - a₂₂) ^ 2 + 4 * (a₁₂ * a₂₁))) / 2 := by
  rw [leadingEigenvalue, Matrix.trace_fin_two_of, Matrix.det_fin_two_of,
    show (x + a₂₂) ^ 2 - 4 * (x * a₂₂ - a₁₂ * a₂₁) = (x - a₂₂) ^ 2 + 4 * (a₁₂ * a₂₁) by ring]

private theorem sqrt_disc_eq (u p : ℝ) : √(u ^ 2 + 4 * p) = 2 * √((u / 2) ^ 2 + p) := by
  rw [show u ^ 2 + 4 * p = 2 ^ 2 * ((u / 2) ^ 2 + p) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private theorem hasDerivAt_growth (hp : 0 < a₁₂ * a₂₁) (x : ℝ) :
    HasDerivAt (fun y => leadingEigenvalue !![y, a₁₂; a₂₁, a₂₂])
      (slope (a₁₂ * a₂₁) (x - a₂₂)) x := by
  have h1 : HasDerivAt (fun y => √((y - a₂₂) ^ 2 + 4 * (a₁₂ * a₂₁)))
      ((x - a₂₂) / √((x - a₂₂) ^ 2 + 4 * (a₁₂ * a₂₁))) x := by
    exact (hasDerivAt_sqrt_disc hp (x - a₂₂)).comp_sub_const x a₂₂
  have h2 := (((hasDerivAt_id x).add_const a₂₂).add h1).div_const 2
  rw [show (fun y => leadingEigenvalue !![y, a₁₂; a₂₁, a₂₂]) =
      fun y => (y + a₂₂ + √((y - a₂₂) ^ 2 + 4 * (a₁₂ * a₂₁))) / 2 from
    funext fun y => leadingEigenvalue_eq y a₁₂ a₂₁ a₂₂]
  exact h2.congr_deriv (by simp only [slope]; ring)

private theorem deriv_growth (hp : 0 < a₁₂ * a₂₁) :
    deriv (fun y => leadingEigenvalue !![y, a₁₂; a₂₁, a₂₂]) =
      fun x => slope (a₁₂ * a₂₁) (x - a₂₂) :=
  funext fun x => (hasDerivAt_growth hp x).deriv

private theorem hasDerivAt_slope_shift {p : ℝ} (hp : 0 < p) (a x : ℝ) :
    HasDerivAt (fun y => slope p (y - a)) (slopeDeriv p (x - a)) x := by
  exact (hasDerivAt_slope hp (x - a)).comp_sub_const x a

private theorem deriv_deriv_growth (hp : 0 < a₁₂ * a₂₁) :
    deriv (deriv fun y => leadingEigenvalue !![y, a₁₂; a₂₁, a₂₂]) =
      fun x => slopeDeriv (a₁₂ * a₂₁) (x - a₂₂) := by
  rw [deriv_growth hp]
  exact funext fun x => (hasDerivAt_slope_shift hp a₂₂ x).deriv

end Growth

/-! ### Eigenvalues and eigenvectors of a `2 × 2` matrix with `a₁₂ a₂₁ > 0` -/

section Spectral

private theorem lam_mul_mu (a b c d : ℝ) (hp : 0 < b * c) :
    leadingEigenvalue !![a, b; c, d] * (a + d - leadingEigenvalue !![a, b; c, d]) =
      a * d - b * c := by
  rw [leadingEigenvalue_eq]
  linear_combination (-1 / 4 : ℝ) * sq_sqrt_disc hp (a - d)

private theorem mu_lt_lam (a b c d : ℝ) (hp : 0 < b * c) :
    a + d - leadingEigenvalue !![a, b; c, d] < leadingEigenvalue !![a, b; c, d] := by
  rw [leadingEigenvalue_eq]
  linarith [sqrt_disc_pos hp (a - d)]

private theorem spectrum_eq (a b c d : ℝ) (hp : 0 < b * c) :
    spectrum ℂ ((!![a, b; c, d]).map (algebraMap ℝ ℂ)) =
      {((leadingEigenvalue !![a, b; c, d] : ℝ) : ℂ),
        ((a + d - leadingEigenvalue !![a, b; c, d] : ℝ) : ℂ)} := by
  ext z
  rw [MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_isCharRoot,
    MathlibExt.Biology.Dynamics.PlanarStability.IsCharRoot, Matrix.trace_fin_two_of,
    Matrix.det_fin_two_of, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hlm : ((leadingEigenvalue !![a, b; c, d] : ℝ) : ℂ) *
      ((a + d - leadingEigenvalue !![a, b; c, d] : ℝ) : ℂ) = ((a * d - b * c : ℝ) : ℂ) := by
    exact_mod_cast lam_mul_mu a b c d hp
  generalize leadingEigenvalue !![a, b; c, d] = l at hlm ⊢
  push_cast at hlm ⊢
  constructor
  · intro h
    have h' : (z - l) * (z - (a + d - l)) = 0 := by linear_combination h + hlm
    rcases mul_eq_zero.1 h' with h3 | h3
    · left
      linear_combination h3
    · right
      linear_combination h3
  · rintro (rfl | rfl)
    · linear_combination (-1 : ℂ) * hlm
    · linear_combination (-1 : ℂ) * hlm

private theorem mulVec_eigen (a b c d : ℝ) (hp : 0 < b * c) (v : Fin 2 → ℝ) :
    !![a, b; c, d] *ᵥ ((!![a, b; c, d] - (a + d - leadingEigenvalue !![a, b; c, d]) • 1) *ᵥ v) =
      leadingEigenvalue !![a, b; c, d] •
        ((!![a, b; c, d] - (a + d - leadingEigenvalue !![a, b; c, d]) • 1) *ᵥ v) := by
  have hlm := lam_mul_mu a b c d hp
  generalize leadingEigenvalue !![a, b; c, d] = l at hlm ⊢
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
    linear_combination v 0 * hlm
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
    linear_combination v 1 * hlm

end Spectral

/-! ### Solutions of the linearized system -/

section Solutions

private theorem isLinearizedSolution_explicit {A : Matrix (Fin 2) (Fin 2) ℝ} {l m : ℝ}
    {W V : Fin 2 → ℝ} (hW : A *ᵥ W = l • W) (hV : A *ᵥ V = m • V) :
    IsLinearizedSolution A (W + V)
      (fun t => Real.exp (-t) • (Real.exp (l * t) • W + Real.exp (m * t) • V)) := by
  refine ⟨by simp, fun t _ => ?_⟩
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * -1) t :=
    (hasDerivAt_neg t).exp
  have hl : HasDerivAt (fun t : ℝ => Real.exp (l * t)) (Real.exp (l * t) * (l * 1)) t :=
    ((hasDerivAt_id t).const_mul l).exp
  have hm : HasDerivAt (fun t : ℝ => Real.exp (m * t)) (Real.exp (m * t) * (m * 1)) t :=
    ((hasDerivAt_id t).const_mul m).exp
  have h := hE.smul ((hl.smul_const W).add (hm.smul_const V))
  refine (h.congr_deriv ?_).hasDerivWithinAt
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, hW, hV]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem eq_of_isLinearizedSolution {A : Matrix (Fin 2) (Fin 2) ℝ} {I₀ : Fin 2 → ℝ}
    {I J : ℝ → Fin 2 → ℝ} (hI : IsLinearizedSolution A I₀ I) (hJ : IsLinearizedSolution A I₀ J)
    {t : ℝ} (ht : 0 ≤ t) : I t = J t := by
  set L := LinearMap.toContinuousLinearMap (Matrix.toLin' (A - 1))
  have hL : ⇑L = fun x : Fin 2 → ℝ => (A - 1) *ᵥ x := by
    funext x
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  have hv : ∀ _ : ℝ, LipschitzWith ‖L‖₊ (fun x : Fin 2 → ℝ => (A - 1) *ᵥ x) :=
    fun _ => hL ▸ L.lipschitzWith
  have hcont : ∀ K : ℝ → Fin 2 → ℝ, IsLinearizedSolution A I₀ K → ContinuousOn K (Icc 0 t) :=
    fun K hK s hs => ((hK.2 s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hderiv : ∀ K : ℝ → Fin 2 → ℝ, IsLinearizedSolution A I₀ K →
      ∀ s ∈ Ico 0 t, HasDerivWithinAt K ((A - 1) *ᵥ K s) (Ici s) s :=
    fun K hK s hs => (hK.2 s hs.1).mono (Ici_subset_Ici.2 hs.1)
  exact ODE_solution_unique (v := fun _ x => (A - 1) *ᵥ x) hv (hcont I hI) (hderiv I hI)
    (hcont J hJ) (hderiv J hJ) (hI.1.trans hJ.1.symm) ⟨ht, le_rfl⟩

private theorem pos_or_pos {v : Fin 2 → ℝ} (h0 : 0 ≤ v) (hv : v ≠ 0) : 0 < v 0 ∨ 0 < v 1 := by
  by_contra h
  simp only [not_or, not_lt] at h
  apply hv
  ext i
  fin_cases i
  · exact le_antisymm h.1 (h0 0)
  · exact le_antisymm h.2 (h0 1)

private theorem representation (a b c d : ℝ) (hb : 0 < b) (hc : 0 < c) (I₀ : Fin 2 → ℝ) :
    ∃ W V : Fin 2 → ℝ,
      (0 ≤ I₀ → I₀ ≠ 0 → ∀ i, 0 < W i) ∧ W + V = I₀ ∧
      !![a, b; c, d] *ᵥ W = leadingEigenvalue !![a, b; c, d] • W ∧
      !![a, b; c, d] *ᵥ V = (a + d - leadingEigenvalue !![a, b; c, d]) • V ∧
      IsLinearizedSolution !![a, b; c, d] I₀ (fun t => Real.exp (-t) •
        (Real.exp (leadingEigenvalue !![a, b; c, d] * t) • W +
          Real.exp ((a + d - leadingEigenvalue !![a, b; c, d]) * t) • V)) ∧
      ∀ I, IsLinearizedSolution !![a, b; c, d] I₀ I → ∀ t, 0 ≤ t →
        I t = Real.exp (-t) • (Real.exp (leadingEigenvalue !![a, b; c, d] * t) • W +
          Real.exp ((a + d - leadingEigenvalue !![a, b; c, d]) * t) • V) := by
  have hp : 0 < b * c := mul_pos hb hc
  have heig := mulVec_eigen a b c d hp I₀
  have hml := mu_lt_lam a b c d hp
  have hgt : a < leadingEigenvalue !![a, b; c, d] ∧ d < leadingEigenvalue !![a, b; c, d] := by
    rw [leadingEigenvalue_eq]
    have := abs_lt_sqrt_disc hp (a - d)
    constructor <;> linarith [le_abs_self (a - d), neg_abs_le (a - d)]
  set A := !![a, b; c, d] with hA
  set l := leadingEigenvalue A
  set y := (A - (a + d - l) • 1) *ᵥ I₀ with hy
  set W := (l - (a + d - l))⁻¹ • y with hW
  have hs : 0 < l - (a + d - l) := sub_pos.2 hml
  have hWy : (l - (a + d - l)) • W = y := by
    rw [hW, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hAW : A *ᵥ W = l • W := by
    rw [hW, Matrix.mulVec_smul, heig, smul_comm]
  have hAI : A *ᵥ I₀ = y + (a + d - l) • I₀ := by
    rw [hy, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  have hAV : A *ᵥ (I₀ - W) = (a + d - l) • (I₀ - W) := by
    rw [Matrix.mulVec_sub, hAI, hAW, ← hWy]
    module
  have hsol := isLinearizedSolution_explicit hAW hAV
  rw [add_sub_cancel] at hsol
  refine ⟨W, I₀ - W, fun h0 hne i => ?_, add_sub_cancel _ _, hAW, hAV, hsol,
    fun I hI t ht => eq_of_isLinearizedSolution hI hsol ht⟩
  have hy0 : y 0 = (a - (a + d - l)) * I₀ 0 + b * I₀ 1 := by
    simp [hy, hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
  have hy1 : y 1 = c * I₀ 0 + (d - (a + d - l)) * I₀ 1 := by
    simp [hy, hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
  have h00 : 0 ≤ I₀ 0 := h0 0
  have h01 : 0 ≤ I₀ 1 := h0 1
  have hpos : ∀ j, 0 < y j := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [hy0]
      rcases pos_or_pos h0 hne with h | h <;> nlinarith [hgt.2]
    · rw [hy1]
      rcases pos_or_pos h0 hne with h | h <;> nlinarith [hgt.1]
  simp only [hW, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.2 hs) (hpos i)

end Solutions

/-! ### The linearization and the deviation of the infected curve -/

section Deviation

private theorem hasFDerivAt_infected (β : Matrix (Fin 2) (Fin 2) ℝ) (S₀ R₀ : Fin 2 → ℝ) :
    ∃ L : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      HasFDerivAt (fun x => (sirField β x).2.1) L (S₀, 0, R₀) ∧
        ∀ δ, L δ = (reproductionMatrix β S₀ - 1) *ᵥ δ.2.1 := by
  let πI : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let L := (LinearMap.toContinuousLinearMap (Matrix.toLin' (reproductionMatrix β S₀ - 1))).comp πI
  refine ⟨L, ?_, fun δ => by
    simp only [L, πI, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']⟩
  rw [hasFDerivAt_pi']
  intro i
  let πS : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.fst ℝ _ _
  have hS := ((ContinuousLinearMap.proj i).comp πS).hasFDerivAt (x := (S₀, 0, R₀))
  have hI : ∀ j, HasFDerivAt (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) => x.2.1 j)
      ((ContinuousLinearMap.proj j).comp πI) (S₀, 0, R₀) :=
    fun j => ((ContinuousLinearMap.proj j).comp πI).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hI j).const_mul (β i j)
  have h := (hS.mul hsum).sub (hI i)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun δ => ?_)
  fin_cases i <;>
    simp [L, πI, πS, reproductionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

private theorem tendsto_exp_mul_atTop {r : ℝ} (hr : r < 0) :
    Tendsto (fun t => Real.exp (r * t)) atTop (𝓝 0) :=
  (MathlibExt.Biology.Biophysics.CompartmentKinetics.tendsto_exp_neg_mul (neg_pos.2 hr)).congr
    fun t => by rw [neg_neg]

private theorem exp_scale (l r t : ℝ) :
    Real.exp ((1 - l) * t) * (Real.exp (-t) * Real.exp (r * t)) = Real.exp ((r - l) * t) := by
  rw [← Real.exp_add, ← Real.exp_add]
  ring_nf

private theorem eventually_deviation {l₀ m₀ l₁ m₁ l₂ m₂ k : ℝ}
    {W₀ V₀ W₁ V₁ W₂ V₂ : Fin 2 → ℝ} {J₀ J₁ J₂ : ℝ → Fin 2 → ℝ} (hk : 0 < k)
    (hW : ∀ i, 0 < W₂ i) (h₀ : l₀ < l₂) (h₀' : m₀ < l₂) (h₁ : l₁ < l₂) (h₁' : m₁ < l₂)
    (h₂ : m₂ < l₂)
    (hJ₀ : ∀ t, 0 ≤ t → J₀ t = Real.exp (-t) • (Real.exp (l₀ * t) • W₀ + Real.exp (m₀ * t) • V₀))
    (hJ₁ : ∀ t, 0 ≤ t → J₁ t = Real.exp (-t) • (Real.exp (l₁ * t) • W₁ + Real.exp (m₁ * t) • V₁))
    (hJ₂ : ∀ t, 0 ≤ t → J₂ t = Real.exp (-t) • (Real.exp (l₂ * t) • W₂ + Real.exp (m₂ * t) • V₂)) :
    ∀ᶠ t in atTop, (∀ i, k * |J₁ t i - J₀ t i| < |J₂ t i - J₀ t i|) ∧
      k * ‖J₁ t - J₀ t‖ < ‖J₂ t - J₀ t‖ := by
  -- Scaled by `e^{(1 - λ₂) t}`, the deviation towards `b'` tends to `W₂ > 0` and the one
  -- towards `b` tends to `0`.
  have hcomp : ∀ i, ∀ᶠ t in atTop, k * |J₁ t i - J₀ t i| < |J₂ t i - J₀ t i| := by
    intro i
    set F := fun t => W₂ i + Real.exp ((m₂ - l₂) * t) * V₂ i - Real.exp ((l₀ - l₂) * t) * W₀ i -
      Real.exp ((m₀ - l₂) * t) * V₀ i
    set G := fun t => Real.exp ((l₁ - l₂) * t) * W₁ i + Real.exp ((m₁ - l₂) * t) * V₁ i -
      Real.exp ((l₀ - l₂) * t) * W₀ i - Real.exp ((m₀ - l₂) * t) * V₀ i
    have hF : Tendsto F atTop (𝓝 (W₂ i)) := by
      have := ((tendsto_const_nhds (x := W₂ i)).add
        ((tendsto_exp_mul_atTop (sub_neg.2 h₂)).mul_const (V₂ i))).sub
        (((tendsto_exp_mul_atTop (sub_neg.2 h₀)).mul_const (W₀ i)).add
          ((tendsto_exp_mul_atTop (sub_neg.2 h₀')).mul_const (V₀ i)))
      simp only [zero_mul, add_zero, sub_zero] at this
      refine this.congr fun t => ?_
      simp only [F]
      ring
    have hG : Tendsto G atTop (𝓝 0) := by
      have := (((tendsto_exp_mul_atTop (sub_neg.2 h₁)).mul_const (W₁ i)).add
        ((tendsto_exp_mul_atTop (sub_neg.2 h₁')).mul_const (V₁ i))).sub
        (((tendsto_exp_mul_atTop (sub_neg.2 h₀)).mul_const (W₀ i)).add
          ((tendsto_exp_mul_atTop (sub_neg.2 h₀')).mul_const (V₀ i)))
      simp only [zero_mul, add_zero, sub_zero] at this
      refine this.congr fun t => ?_
      simp only [G]
      ring
    have hhalf : 0 < W₂ i / 2 := half_pos (hW i)
    have hkG : Tendsto (fun t => k * |G t|) atTop (𝓝 0) := by
      simpa using (hG.abs.const_mul k)
    filter_upwards [hF.eventually (lt_mem_nhds (half_lt_self (hW i))),
      hkG.eventually (gt_mem_nhds hhalf), eventually_ge_atTop 0] with t hFt hGt ht
    have he : 0 < Real.exp ((1 - l₂) * t) := Real.exp_pos _
    have hF' : Real.exp ((1 - l₂) * t) * (J₂ t i - J₀ t i) = F t := by
      have h1 : Real.exp ((l₂ - l₂) * t) = 1 := by simp
      rw [hJ₂ t ht, hJ₀ t ht]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F]
      linear_combination W₂ i * exp_scale l₂ l₂ t + V₂ i * exp_scale l₂ m₂ t -
        W₀ i * exp_scale l₂ l₀ t - V₀ i * exp_scale l₂ m₀ t + W₂ i * h1
    have hG' : Real.exp ((1 - l₂) * t) * (J₁ t i - J₀ t i) = G t := by
      rw [hJ₁ t ht, hJ₀ t ht]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, G]
      linear_combination W₁ i * exp_scale l₂ l₁ t + V₁ i * exp_scale l₂ m₁ t -
        W₀ i * exp_scale l₂ l₀ t - V₀ i * exp_scale l₂ m₀ t
    refine lt_of_mul_lt_mul_left ?_ he.le
    calc Real.exp ((1 - l₂) * t) * (k * |J₁ t i - J₀ t i|)
        = k * |G t| := by rw [← hG', abs_mul, abs_of_pos he]; ring
      _ < W₂ i / 2 := hGt
      _ < F t := hFt
      _ ≤ |F t| := le_abs_self _
      _ = Real.exp ((1 - l₂) * t) * |J₂ t i - J₀ t i| := by
        rw [← hF', abs_mul, abs_of_pos he]
  filter_upwards [Filter.eventually_all.2 hcomp] with t ht
  refine ⟨ht, ?_⟩
  have hz : 0 < ‖J₂ t - J₀ t‖ := lt_of_le_of_lt (mul_nonneg hk.le (abs_nonneg _))
    ((ht 0).trans_le (norm_le_pi_norm (J₂ t - J₀ t) 0))
  rw [← lt_div_iff₀' hk, pi_norm_lt_iff (div_pos hz hk)]
  intro i
  rw [lt_div_iff₀' hk]
  exact (ht i).trans_le (norm_le_pi_norm (J₂ t - J₀ t) i)

end Deviation

/-! ### The theorem -/

/-- **School-contact threshold for the dominant growth rate of a two-group SIR outbreak.**
Take the two-group SIR model (`sirField`), with group `1` the schooling group (index `0` in Lean),
transmission rates `β_ij` and time in units of the infectious period, and its reproduction matrix
`A = (β_ij S_i(0))` (`reproductionMatrix`). For `a₁₂, a₂₁, a₂₂ > 0` and an in-school entry `a₁₁`,
let `A(a₁₁) = !![a₁₁, a₁₂; a₂₁, a₂₂]`, let `λmax(a₁₁)` be its leading eigenvalue
`(tr + √(tr² - 4 det)) / 2` (`leadingEigenvalue`), `λmin(a₁₁) = a₁₁ + a₂₂ - λmax(a₁₁)` and
`c = √(a₁₂ a₂₁)`. Then:

* for all `β`, `S₀` and `R₀`, the right-hand side of the infected equations has, at the
  disease-free state `(S₀, 0, R₀)`, the derivative `(δS, δI, δR) ↦ (A - Id) δI`, where
  `A = reproductionMatrix β S₀`: linearized there, the infected equations are `I' = (A - Id) I`;
* `A = !![β₁₁ S_1(0), β₁₂ S_1(0); β₂₁ S_2(0), β₂₂ S_2(0)]`, and if `S_1(0) > 0`, its entries
  `a₁₁ = β₁₁ S_1(0)` and `a₂₂ = β₂₂ S_2(0)` satisfy `a₁₁ < a₂₂` iff `β₁₁ < β₁₁*` and `a₁₁ = a₂₂`
  iff `β₁₁ = β₁₁*`, where `β₁₁* = β₂₂ S_2(0) / S_1(0)`;
* for every real `a₁₁`, the eigenvalues of `A(a₁₁)` (its complex spectrum) are exactly the real
  numbers `λmin(a₁₁) < λmax(a₁₁)`, and `λmax(a₁₁) = (a₁₁ + a₂₂)/2 + √(((a₁₁ - a₂₂)/2)² + a₁₂ a₂₁)`;
  for every `I₀` there are vectors `W` and `V` with `W + V = I₀`, `A(a₁₁) W = λmax W` and
  `A(a₁₁) V = λmin V`, both components of `W` positive if `I₀ ≥ 0` and `I₀ ≠ 0`, such that
  `t ↦ e^{-t} (e^{λmax t} W + e^{λmin t} V)` solves `I' = (A(a₁₁) - Id) I` for `t ≥ 0` with
  `I(0) = I₀` (`IsLinearizedSolution`), and every such solution equals it at every `t ≥ 0`;
* `λmax` is strictly increasing and strictly convex on `ℝ`, and at every `a₁₁` it has the
  derivative `λ'max(a₁₁) = 1/2 + (a₁₁ - a₂₂) / (2 √((a₁₁ - a₂₂)² + 4 a₁₂ a₂₁))`;
* the slope `λ'max` is a sigmoid: it is strictly increasing with values in `(0, 1)`, tends to `0`
  as `a₁₁ → -∞` and to `1` as `a₁₁ → ∞`, and on `a₁₁ ≥ 0` it rises from `λ'max(0) < a₁₂ a₂₁ / a₂₂²`
  to `λ'max(2 a₂₂) > 1 - a₁₂ a₂₁ / a₂₂²`; it is point-symmetric about `a₂₂`,
  `λ'max(a₂₂ + u) + λ'max(a₂₂ - u) = 1` for every `u`; and its inflection is at `a₂₂`: it is
  strictly convex for `a₁₁ ≤ a₂₂` and strictly concave for `a₁₁ ≥ a₂₂`, and its own derivative is
  strictly largest at `a₁₁ = a₂₂`;
* for every `α` with `0 < α < a₂₂ / c`, the differences `λ'max(a₂₂ - α c) - λ'max(0)` and
  `λ'max(2 a₂₂) - λ'max(a₂₂ + α c)` are positive, and dividing
  `λ'max(a₂₂ + α c) - λ'max(a₂₂ - α c)` by either gives at least `2α / (√(4 + α²) - α)`;
* for all `b, b'` with `0 ≤ b < b'` (for instance `b` just below and `b'` just above `a₂₂`),
  every `I₀ ≥ 0` with `I₀ ≠ 0`, all solutions `J₀`, `J₁`, `J₂` of the linearized systems for
  `a₁₁ = 0`, `b` and `b'` with initial value `I₀`, and every `k > 0`, for all sufficiently large
  `t` the deviation `J₂(t) - J₀(t)` exceeds `k` times the deviation `J₁(t) - J₀(t)`, in absolute
  value in each group and in the sup norm.

Source: A. Gandolfi, A. Aspri, E. Beretta, K. Jamshad and M. Jiang, *A new threshold reveals
the uncertainty about the effect of school opening on diffusion of Covid-19*, arXiv:2104.04136v2
(2021), Methods: the linearized system (11) with the reproduction matrix (12), Lemma A.1 (the
representation, with `W > 0`), Theorem A.2 and its proof in Appendix C (the derivative of
`λmax`, the positivity of its first two derivatives, and the ratio bounds), Corollary A.3 (the
deviation bound, there for `b = a₂₂ - α c` and `b' = a₂₂ + α c`), and the critical value `β₁₁*`;
published in Sci. Rep. 12 (2022) 3012, with the same numbering and that proof in Appendix B. -/
theorem school_contact_threshold {a₁₂ a₂₁ a₂₂ : ℝ} (h₁₂ : 0 < a₁₂) (h₂₁ : 0 < a₂₁)
    (h₂₂ : 0 < a₂₂) :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun a₁₁ => !![a₁₁, a₁₂; a₂₁, a₂₂]
    let lmax : ℝ → ℝ := fun a₁₁ => leadingEigenvalue (A a₁₁)
    let lmin : ℝ → ℝ := fun a₁₁ => a₁₁ + a₂₂ - lmax a₁₁
    let c : ℝ := √(a₁₂ * a₂₁)
    (∀ (β : Matrix (Fin 2) (Fin 2) ℝ) (S₀ R₀ : Fin 2 → ℝ),
      ∃ L : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
        HasFDerivAt (fun x => (sirField β x).2.1) L (S₀, 0, R₀) ∧
          ∀ δ, L δ = (reproductionMatrix β S₀ - 1) *ᵥ δ.2.1) ∧
    (∀ (β : Matrix (Fin 2) (Fin 2) ℝ) (S₀ : Fin 2 → ℝ),
      reproductionMatrix β S₀ = !![β 0 0 * S₀ 0, β 0 1 * S₀ 0; β 1 0 * S₀ 1, β 1 1 * S₀ 1] ∧
      (0 < S₀ 0 →
        (reproductionMatrix β S₀ 0 0 < reproductionMatrix β S₀ 1 1 ↔
          β 0 0 < β 1 1 * S₀ 1 / S₀ 0) ∧
        (reproductionMatrix β S₀ 0 0 = reproductionMatrix β S₀ 1 1 ↔
          β 0 0 = β 1 1 * S₀ 1 / S₀ 0))) ∧
    (∀ a₁₁ : ℝ,
      spectrum ℂ ((A a₁₁).map (algebraMap ℝ ℂ)) = {(lmax a₁₁ : ℂ), (lmin a₁₁ : ℂ)} ∧
      lmin a₁₁ < lmax a₁₁ ∧
      lmax a₁₁ = (a₁₁ + a₂₂) / 2 + √(((a₁₁ - a₂₂) / 2) ^ 2 + a₁₂ * a₂₁) ∧
      ∀ I₀ : Fin 2 → ℝ, ∃ W V : Fin 2 → ℝ,
        (0 ≤ I₀ → I₀ ≠ 0 → ∀ i, 0 < W i) ∧ W + V = I₀ ∧
        A a₁₁ *ᵥ W = lmax a₁₁ • W ∧ A a₁₁ *ᵥ V = lmin a₁₁ • V ∧
        IsLinearizedSolution (A a₁₁) I₀
          (fun t => Real.exp (-t) • (Real.exp (lmax a₁₁ * t) • W + Real.exp (lmin a₁₁ * t) • V)) ∧
        ∀ I, IsLinearizedSolution (A a₁₁) I₀ I → ∀ t, 0 ≤ t →
          I t = Real.exp (-t) • (Real.exp (lmax a₁₁ * t) • W + Real.exp (lmin a₁₁ * t) • V)) ∧
    StrictMono lmax ∧ StrictConvexOn ℝ univ lmax ∧
    (∀ a₁₁, HasDerivAt lmax
      (1 / 2 + (a₁₁ - a₂₂) / (2 * √((a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ * a₂₁))) a₁₁) ∧
    StrictMono (deriv lmax) ∧ (∀ a₁₁, 0 < deriv lmax a₁₁ ∧ deriv lmax a₁₁ < 1) ∧
    Tendsto (deriv lmax) atBot (𝓝 0) ∧ Tendsto (deriv lmax) atTop (𝓝 1) ∧
    deriv lmax 0 < a₁₂ * a₂₁ / a₂₂ ^ 2 ∧ 1 - a₁₂ * a₂₁ / a₂₂ ^ 2 < deriv lmax (2 * a₂₂) ∧
    (∀ u, deriv lmax (a₂₂ + u) + deriv lmax (a₂₂ - u) = 1) ∧
    StrictConvexOn ℝ (Iic a₂₂) (deriv lmax) ∧ StrictConcaveOn ℝ (Ici a₂₂) (deriv lmax) ∧
    (∀ a₁₁, a₁₁ ≠ a₂₂ → deriv (deriv lmax) a₁₁ < deriv (deriv lmax) a₂₂) ∧
    (∀ α : ℝ, 0 < α → α < a₂₂ / c →
      0 < deriv lmax (a₂₂ - α * c) - deriv lmax 0 ∧
      0 < deriv lmax (2 * a₂₂) - deriv lmax (a₂₂ + α * c) ∧
      2 * α / (√(4 + α ^ 2) - α) ≤
        (deriv lmax (a₂₂ + α * c) - deriv lmax (a₂₂ - α * c)) /
          (deriv lmax (a₂₂ - α * c) - deriv lmax 0) ∧
      2 * α / (√(4 + α ^ 2) - α) ≤
        (deriv lmax (a₂₂ + α * c) - deriv lmax (a₂₂ - α * c)) /
          (deriv lmax (2 * a₂₂) - deriv lmax (a₂₂ + α * c))) ∧
    (∀ b b' : ℝ, 0 ≤ b → b < b' → ∀ I₀ : Fin 2 → ℝ, 0 ≤ I₀ → I₀ ≠ 0 →
      ∀ J₀ J₁ J₂ : ℝ → Fin 2 → ℝ, IsLinearizedSolution (A 0) I₀ J₀ →
        IsLinearizedSolution (A b) I₀ J₁ → IsLinearizedSolution (A b') I₀ J₂ →
        ∀ k : ℝ, 0 < k → ∀ᶠ t in atTop,
          (∀ i, k * |J₁ t i - J₀ t i| < |J₂ t i - J₀ t i|) ∧
            k * ‖J₁ t - J₀ t‖ < ‖J₂ t - J₀ t‖) := by
  intro A lmax lmin c
  have hp : 0 < a₁₂ * a₂₁ := mul_pos h₁₂ h₂₁
  have hd : deriv lmax = fun x => slope (a₁₂ * a₂₁) (x - a₂₂) := deriv_growth hp
  have hdd : deriv (deriv lmax) = fun x => slopeDeriv (a₁₂ * a₂₁) (x - a₂₂) :=
    deriv_deriv_growth hp
  have hmono : StrictMono fun x => slope (a₁₂ * a₂₁) (x - a₂₂) :=
    (strictMono_slope hp).comp fun x y h => sub_lt_sub_right h a₂₂
  have hcont : Continuous (deriv lmax) := by
    rw [hd]
    exact continuous_iff_continuousAt.2 fun x => (hasDerivAt_slope_shift hp a₂₂ x).continuousAt
  have hlmax : StrictMono lmax :=
    strictMono_of_hasDerivAt_pos (hasDerivAt_growth hp) fun x => slope_pos hp _
  have hS : ∀ (β : Matrix (Fin 2) (Fin 2) ℝ) (S₀ : Fin 2 → ℝ),
      reproductionMatrix β S₀ 0 0 = β 0 0 * S₀ 0 ∧ reproductionMatrix β S₀ 1 1 = β 1 1 * S₀ 1 :=
    fun β S₀ => ⟨rfl, rfl⟩
  refine ⟨fun β S₀ R₀ => hasFDerivAt_infected β S₀ R₀, fun β S₀ => ⟨?_, fun h0 => ?_⟩, fun a₁₁ =>
    ⟨spectrum_eq _ _ _ _ hp, mu_lt_lam _ _ _ _ hp, ?_, representation _ _ _ _ h₁₂ h₂₁⟩, hlmax,
    ?_, fun a₁₁ => (hasDerivAt_growth hp a₁₁).congr_deriv (by simp only [slope, mul_assoc]),
    hd ▸ hmono, fun a₁₁ => ⟨hd ▸ slope_pos hp _, hd ▸ slope_lt_one hp _⟩, ?_, ?_, ?_, ?_,
    fun u => ?_, ?_, ?_, ?_, fun α hα hαc => ?_,
    fun b b' hb hbb' I₀ h0 hne J₀ J₁ J₂ hJ₀ hJ₁ hJ₂ k hk => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [(hS β S₀).1, (hS β S₀).2, lt_div_iff₀ h0, eq_div_iff h0.ne']
    exact ⟨Iff.rfl, Iff.rfl⟩
  · change leadingEigenvalue !![a₁₁, a₁₂; a₂₁, a₂₂] = _
    rw [leadingEigenvalue_eq, sqrt_disc_eq]
    ring
  · exact StrictMono.strictConvexOn_univ_of_deriv
      (continuous_iff_continuousAt.2 fun x => (hasDerivAt_growth hp x).continuousAt) (hd ▸ hmono)
  · rw [hd]
    exact (tendsto_slope_atBot hp).comp (by
      simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-a₂₂) tendsto_id)
  · rw [hd]
    exact (tendsto_slope_atTop hp).comp (by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a₂₂) tendsto_id)
  · rw [hd]
    simpa using slope_neg_lt hp h₂₂
  · rw [hd]
    have h := slope_neg_lt hp h₂₂
    rw [slope_neg] at h
    simp only [show 2 * a₂₂ - a₂₂ = a₂₂ by ring]
    linarith
  · rw [hd]
    simp only [show a₂₂ + u - a₂₂ = u by ring, show a₂₂ - u - a₂₂ = -u by ring, slope_neg]
    ring
  · refine StrictMonoOn.strictConvexOn_of_deriv (convex_Iic a₂₂) hcont.continuousOn ?_
    rw [interior_Iic, hdd]
    intro x hx y hy hxy
    exact strictMonoOn_slopeDeriv hp (sub_neg.2 hx) (sub_neg.2 hy) (sub_lt_sub_right hxy a₂₂)
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici a₂₂) hcont.continuousOn ?_
    rw [interior_Ici, hdd]
    intro x hx y hy hxy
    exact strictAntiOn_slopeDeriv hp (sub_pos.2 hx) (sub_pos.2 hy) (sub_lt_sub_right hxy a₂₂)
  · intro a₁₁ ha
    rw [hdd]
    simpa using slopeDeriv_lt_zero hp (sub_ne_zero.2 ha)
  · have hαa : α * √(a₁₂ * a₂₁) < a₂₂ := (lt_div_iff₀ (Real.sqrt_pos.2 hp)).1 hαc
    rw [hd]
    simp only [show a₂₂ + α * c - a₂₂ = α * √(a₁₂ * a₂₁) by ring,
      show a₂₂ - α * c - a₂₂ = -(α * √(a₁₂ * a₂₁)) by ring, show (0 : ℝ) - a₂₂ = -a₂₂ by ring,
      show 2 * a₂₂ - a₂₂ = a₂₂ by ring]
    exact slope_ratio hp h₂₂ hα hαa
  · obtain ⟨W₀, V₀, -, -, -, -, -, hU₀⟩ := representation 0 a₁₂ a₂₁ a₂₂ h₁₂ h₂₁ I₀
    obtain ⟨W₁, V₁, -, -, -, -, -, hU₁⟩ := representation b a₁₂ a₂₁ a₂₂ h₁₂ h₂₁ I₀
    obtain ⟨W₂, V₂, hW₂, -, -, -, -, hU₂⟩ := representation b' a₁₂ a₂₁ a₂₂ h₁₂ h₂₁ I₀
    have h₀ : lmax 0 < lmax b' := hlmax (hb.trans_lt hbb')
    have h₁ : lmax b < lmax b' := hlmax hbb'
    exact eventually_deviation hk (hW₂ h0 hne) h₀ ((mu_lt_lam _ _ _ _ hp).trans h₀) h₁
      ((mu_lt_lam _ _ _ _ hp).trans h₁) (mu_lt_lam _ _ _ _ hp) (hU₀ J₀ hJ₀) (hU₁ J₁ hJ₁)
      (hU₂ J₂ hJ₂)

end Domains.Biology.Epidemiology.TwoGroupSIRContactThreshold
