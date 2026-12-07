/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TaskAllocation.Allocation
public import MathlibExt.Analysis.ODE.LinearizedInstability
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Polynomial.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Colony size and task allocation for two task groups

For two task groups, the inside task `0` with mortality `μ₁` and the outside task `1` with
mortality `μ₂ > μ₁`, `s = 2` and `f(N_c(μ₂), μ₂) < 0`, Kang and Theraulaz describe the equilibria
with workers: the inside allocation `x₁*` solves the allocation equation, the colony size is one of
the two roots `N₋* < N₊*` of `r N / (b + N²) = μ₁ x₁* + μ₂ (1 - x₁*)`, the equilibrium with the
smaller colony is unstable, and the larger colony and the inside allocation depend monotonically on
the mortalities and the relative demands.

## Main results

* `ResponseThresholdColony.two_task_allocation`: the theorem.

## Implementation notes

The allocation equation, the colony sizes, the threshold and the monotonicity are proved in
`Domains.Biology.Ecology.TaskAllocation.Allocation`. The undocumented parts of the statement are
`relativeDemand` (`D̂ i = γ i / (θ i α i)`), `insideAllocation` (the root `x₁*` of the allocation
equation in `(0, 1)`), `colonySizePlus` and `colonySizeMinus` (`N±(μ)`), `allocationThreshold`
(`x̂₁`) and `twoTaskPoint` (the point with a given colony size and inside allocation and the
equilibrium demands).

**Instability.** The source argues from the signs of the Jacobian's entries; the proof here uses
Lyapunov's indirect method,
`MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt`, in the coordinates
`(N, x₁, D₁, D₂)` with `x₂ = 1 - x₁`. Near the equilibrium, where every coordinate is positive, the
reduced field is `C¹`; it is composed with a smooth map that is the identity near the equilibrium
and stays in that region, which makes it `C¹` everywhere without changing it near the
equilibrium. The Jacobian matrix `A` is not computed entry by entry: with `B` the matrix whose
columns are the directions of `N`, of the curve `x ↦ (N₋*, x, γ₁ / (α₁ x), γ₂ / (α₂ (1 - x)))` and
of `D₁` and `D₂`, the product `A B` has the block form `[[a, b, 0, 0], [c, ψ, *, *], [0, 0, d₁, 0],
[0, 0, 0, d₂]]` with `d₁, d₂ < 0` and `a ψ - b c = N Φ'(N) D̂₁ μ₂ allocationGap'(x₁*) / Σ < 0`,
where `Φ(N) = r N / (b + N²)` increases at `N₋* < √b`. So `det A = det (A B) < 0`, and the monic
characteristic polynomial of degree `4`, negative at `0`, has a positive root. Solutions of the
reduced field that escape are lifted to the model, where `x₂' = -x₁'` because the proportions keep
summing to `1`.

## References

* Y. Kang and G. Theraulaz, *Dynamical models of task organization in social insect colonies*,
  Bull. Math. Biol. 78 (2016) 879–915, <https://doi.org/10.1007/s11538-016-0165-1>; numbering of
  arXiv:1511.04769v1 (the version read): Section 3, Lemma 3.2 and Theorem 3.2.
-/

@[expose] public section

open Set Filter Topology Metric

namespace Domains.Biology.Ecology.TaskAllocation

-- The allocation-weighted mortality lies strictly between the two mortalities.
private theorem mubar_bounds {μ₁ μ₂ x : ℝ} (hμ : μ₁ < μ₂) (hx : x ∈ Ioo 0 1) :
    μ₁ < μ₁ * x + μ₂ * (1 - x) ∧ μ₁ * x + μ₂ * (1 - x) < μ₂ := by
  constructor <;> nlinarith [hx.1, hx.2]

namespace ResponseThresholdColony

variable {P : ResponseThresholdColony (Fin 2)}

-- The state with coordinates `(N, x₁, D₁, D₂)` and `x₂ = 1 - x₁`.
private def liftState (u : Fin 4 → ℝ) : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (u 0, ![u 1, 1 - u 1], ![u 2, u 3])

-- The field in the coordinates `(N, x₁, D₁, D₂)`.
private noncomputable def reducedField (P : ResponseThresholdColony (Fin 2)) (u : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  ![(P.colonyField (liftState u)).1, (P.colonyField (liftState u)).2.1 0,
    (P.colonyField (liftState u)).2.2 0,
    (P.colonyField (liftState u)).2.2 1]

private theorem reducedField_eq (hs : P.s = 2) (u : Fin 4 → ℝ) :
    P.reducedField u = ![u 0 * (P.r * u 0 / (P.b + u 0 ^ 2) - (P.μ 0 * u 1 + P.μ 1 * (1 - u 1))),
      P.r * u 0 / (P.b + u 0 ^ 2) * (u 2 / P.θ 0 / (u 2 / P.θ 0 + u 3 / P.θ 1) - u 1) +
        u 1 * (u 2 / P.θ 0 - (u 1 * (u 2 / P.θ 0) + (1 - u 1) * (u 3 / P.θ 1))) /
          (u 2 / P.θ 0 + u 3 / P.θ 1) - P.μ 0 * u 1 + u 1 * (P.μ 0 * u 1 + P.μ 1 * (1 - u 1)),
      u 0 * (P.γ 0 - P.α 0 * u 1 * u 2), u 0 * (P.γ 1 - P.α 1 * (1 - u 1) * u 3)] := by
  funext i
  fin_cases i <;>
    simp [reducedField, colonyField, liftState, totalStimulus, Fin.sum_univ_two,
      recruitment_of_two hs]

private theorem contDiffAt_reducedField (hP : P.Positive) (hs : P.s = 2) {u : Fin 4 → ℝ}
    (hW : u 2 / P.θ 0 + u 3 / P.θ 1 ≠ 0) : ContDiffAt ℝ 1 P.reducedField u := by
  obtain ⟨hr, hb, -, hμ, hθ, hγ, hα⟩ := hP
  have hθ0 := (hθ 0).ne'
  have hθ1 := (hθ 1).ne'
  have hden : P.b + u 0 ^ 2 ≠ 0 := by positivity
  rw [show P.reducedField = fun u => _ from funext (reducedField_eq hs)]
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop (disch := assumption)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop (disch := assumption)
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.isValue]
    fun_prop
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.isValue]
    fun_prop

/-! ### Directional derivatives of the reduced field at an equilibrium -/

private theorem hasDerivAt_recruitment_two (hb : 0 < P.b) (N : ℝ) :
    HasDerivAt (fun N => P.r * N / (P.b + N ^ 2))
      (P.r * (P.b - N ^ 2) / (P.b + N ^ 2) ^ 2) N := by
  have hd : P.b + N ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_id' N).const_mul P.r).div ((hasDerivAt_pow 2 N).const_add P.b) hd
  convert h using 1
  field_simp
  ring

-- Along the colony size.
private theorem hasDerivAt_col0 (hP : P.Positive) (hs : P.s = 2) {Nm xs D1 D2 : ℝ}
    (hΦ : P.r * Nm / (P.b + Nm ^ 2) = P.μ 0 * xs + P.μ 1 * (1 - xs))
    (hD1 : P.α 0 * xs * D1 = P.γ 0) (hD2 : P.α 1 * (1 - xs) * D2 = P.γ 1) :
    HasDerivAt (fun t => P.reducedField ![t, xs, D1, D2])
      ![Nm * (P.r * (P.b - Nm ^ 2) / (P.b + Nm ^ 2) ^ 2),
        P.r * (P.b - Nm ^ 2) / (P.b + Nm ^ 2) ^ 2 *
          (D1 / P.θ 0 / (D1 / P.θ 0 + D2 / P.θ 1) - xs), 0, 0] Nm := by
  have hΦ' := hasDerivAt_recruitment_two (P := P) hP.2.1 Nm
  simp only [reducedField_eq hs]
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have := (hasDerivAt_id' Nm).mul (hΦ'.sub_const (P.μ 0 * xs + P.μ 1 * (1 - xs)))
    convert this using 1
    rw [hΦ]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact (((hΦ'.mul_const _).add_const _).sub_const _).add_const _
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hD1, sub_self, mul_zero]
    exact hasDerivAt_const _ _
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hD2, sub_self, mul_zero]
    exact hasDerivAt_const _ _

-- Along the first demand, rows `0`, `2` and `3`.
private theorem hasDerivAt_col2 (hs : P.s = 2) {Nm xs D1 D2 : ℝ}
    (hD2 : P.α 1 * (1 - xs) * D2 = P.γ 1) :
    HasDerivAt (fun t => P.reducedField ![Nm, xs, t, D2] 0) 0 D1 ∧
      HasDerivAt (fun t => P.reducedField ![Nm, xs, t, D2] 2) (-(Nm * (P.α 0 * xs))) D1 ∧
      HasDerivAt (fun t => P.reducedField ![Nm, xs, t, D2] 3) 0 D1 := by
  simp only [reducedField_eq hs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine ⟨hasDerivAt_const _ _, ?_, ?_⟩
  · have := (((hasDerivAt_id' D1).const_mul (P.α 0 * xs)).const_sub (P.γ 0)).const_mul Nm
    convert this using 1
    ring
  · simp only [hD2, sub_self, mul_zero]
    exact hasDerivAt_const _ _

-- Along the second demand, rows `0`, `2` and `3`.
private theorem hasDerivAt_col3 (hs : P.s = 2) {Nm xs D1 D2 : ℝ}
    (hD1 : P.α 0 * xs * D1 = P.γ 0) :
    HasDerivAt (fun t => P.reducedField ![Nm, xs, D1, t] 0) 0 D2 ∧
      HasDerivAt (fun t => P.reducedField ![Nm, xs, D1, t] 2) 0 D2 ∧
      HasDerivAt (fun t => P.reducedField ![Nm, xs, D1, t] 3)
        (-(Nm * (P.α 1 * (1 - xs)))) D2 := by
  simp only [reducedField_eq hs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine ⟨hasDerivAt_const _ _, ?_, ?_⟩
  · simp only [hD1, sub_self, mul_zero]
    exact hasDerivAt_const _ _
  · have := (((hasDerivAt_id' D2).const_mul (P.α 1 * (1 - xs))).const_sub (P.γ 1)).const_mul Nm
    convert this using 1
    ring

-- The inside allocation at a point with the equilibrium demands, for any colony size.
private theorem colonyField_twoTaskPoint_inside_gen (hP : P.Positive) {N x : ℝ} (hx : x ∈ Ioo 0 1) :
    (P.colonyField (P.twoTaskPoint N x)).2.1 0 * P.totalStimulus (P.twoTaskPoint N x).2.2 =
      P.relativeDemand 0 * P.μ 1 *
          allocationGap (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0) x +
        (P.recruitment N - (P.μ 0 * x + P.μ 1 * (1 - x))) *
          (P.γ 0 / (P.α 0 * x) / P.θ 0 - x * P.totalStimulus (P.twoTaskPoint N x).2.2) := by
  have hP' := hP
  obtain ⟨-, -, -, hμ, hθ, hγ, hα⟩ := hP'
  have hW := totalStimulus_twoTaskPoint_pos hP (N := N) hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have hD0 : P.relativeDemand 0 = x * (P.γ 0 / (P.α 0 * x) / P.θ 0) := by
    unfold relativeDemand
    have := (hθ 0).ne'
    have := (hα 0).ne'
    field_simp
  have hD1 : P.relativeDemand 1 = (1 - x) * (P.γ 1 / (P.α 1 * (1 - x)) / P.θ 1) := by
    unfold relativeDemand
    have := (hθ 1).ne'
    have := (hα 1).ne'
    field_simp
  have hw0 : 0 < P.γ 0 / (P.α 0 * x) / P.θ 0 := by
    have := hγ 0; have := hα 0; have := hθ 0; have := hx.1
    positivity
  rw [hD0, hD1]
  simp only [colonyField, twoTaskPoint, totalStimulus, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hW ⊢
  generalize P.recruitment N = Φ
  generalize P.γ 0 / (P.α 0 * x) / P.θ 0 = w₀ at hW hw0 ⊢
  generalize P.γ 1 / (P.α 1 * (1 - x)) / P.θ 1 = w₁ at hW ⊢
  have hW' : w₀ + w₁ ≠ 0 := hW.ne'
  have hw0' : w₀ ≠ 0 := hw0.ne'
  have := (hμ 1).ne'
  unfold allocationGap
  field_simp
  ring

private theorem hasDerivAt_allocationGap {μ₁ μ₂ ρ x : ℝ} (hμ₂ : 0 < μ₂) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (allocationGap μ₁ μ₂ ρ)
      (-(1 / x ^ 2) - μ₁ * ρ / μ₂ * (1 / (1 - x) ^ 2) - (1 + ρ) / μ₂) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h1 := ((hasDerivAt_id' x).const_sub 1).div (hasDerivAt_id' x) hx0
  have h2 := ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub 1) hx1).const_mul
    (μ₁ * ρ / μ₂)
  have h3 := (((hasDerivAt_id' x).const_mul (1 + ρ)).sub_const 1).div_const μ₂
  have h := (h1.sub h2).sub h3
  convert h using 1
  · funext y
    simp only [allocationGap, Pi.div_apply, Pi.sub_apply]
  · field_simp
    ring

-- Along the equilibrium demands, row `0`.
private theorem hasDerivAt_col1_row0 (hs : P.s = 2) {Nm xs : ℝ} :
    HasDerivAt (fun x => P.reducedField ![Nm, x, P.γ 0 / (P.α 0 * x), P.γ 1 / (P.α 1 * (1 - x))] 0)
      (Nm * (P.μ 1 - P.μ 0)) xs := by
  simp only [reducedField_eq hs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have := ((((hasDerivAt_id' xs).const_mul (P.μ 0)).add (((hasDerivAt_id' xs).const_sub 1).const_mul
    (P.μ 1))).const_sub (P.r * Nm / (P.b + Nm ^ 2))).const_mul Nm
  convert this using 1
  ring

-- Along the equilibrium demands, rows `2` and `3`.
private theorem hasDerivAt_col1_row23 (hP : P.Positive) (hs : P.s = 2) {Nm xs : ℝ}
    (hxs : xs ∈ Ioo 0 1) :
    HasDerivAt (fun x => P.reducedField ![Nm, x, P.γ 0 / (P.α 0 * x), P.γ 1 / (P.α 1 * (1 - x))] 2)
      0 xs ∧
    HasDerivAt (fun x => P.reducedField ![Nm, x, P.γ 0 / (P.α 0 * x), P.γ 1 / (P.α 1 * (1 - x))] 3)
      0 xs := by
  have hα0 := (hP.2.2.2.2.2.2 0).ne'
  have hα1 := (hP.2.2.2.2.2.2 1).ne'
  simp only [reducedField_eq hs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor
  · refine (hasDerivAt_const xs (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hxs.1] with x hx
    have : x ≠ 0 := (show (0 : ℝ) < x from hx).ne'
    field_simp
    ring
  · refine (hasDerivAt_const xs (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hxs.2] with x hx
    have : 1 - x ≠ 0 := (sub_pos.2 (show x < 1 from hx)).ne'
    field_simp
    ring

-- Along the equilibrium demands, row `1`: the rate of the inside allocation.
private theorem hasDerivAt_col1_row1 (hP : P.Positive) {Nm xs : ℝ}
    (hxs : xs ∈ Ioo 0 1) (hΦ : P.recruitment Nm = P.μ 0 * xs + P.μ 1 * (1 - xs))
    (hgap : allocationGap (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0) xs = 0) :
    ∃ ψ gp, gp < 0 ∧
      HasDerivAt (fun x => P.reducedField ![Nm, x, P.γ 0 / (P.α 0 * x),
        P.γ 1 / (P.α 1 * (1 - x))] 1) ψ xs ∧
      ψ * P.totalStimulus (P.twoTaskPoint Nm xs).2.2 = P.relativeDemand 0 * P.μ 1 * gp +
        (P.μ 1 - P.μ 0) *
          (P.γ 0 / (P.α 0 * xs) / P.θ 0 - xs * P.totalStimulus (P.twoTaskPoint Nm xs).2.2) := by
  have hP' := hP
  obtain ⟨-, -, -, hμ, hθ, hγ, hα⟩ := hP'
  set ρ := P.relativeDemand 1 / P.relativeDemand 0
  have hρ : 0 < ρ := div_pos (relativeDemand_pos hP 1) (relativeDemand_pos hP 0)
  have hx0 : xs ≠ 0 := hxs.1.ne'
  have hx1 : 1 - xs ≠ 0 := (sub_pos.2 hxs.2).ne'
  -- the total stimulus along the curve
  have hWeq : ∀ x, P.totalStimulus (P.twoTaskPoint Nm x).2.2 =
      P.γ 0 / (P.α 0 * x) / P.θ 0 + P.γ 1 / (P.α 1 * (1 - x)) / P.θ 1 := fun x => by
    simp only [totalStimulus, twoTaskPoint, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hw₀ : HasDerivAt (fun x => P.γ 0 / (P.α 0 * x) / P.θ 0)
      ((0 * (P.α 0 * xs) - P.γ 0 * (P.α 0 * 1)) / (P.α 0 * xs) ^ 2 / P.θ 0) xs :=
    ((hasDerivAt_const xs (P.γ 0)).div ((hasDerivAt_id' xs).const_mul (P.α 0))
      (mul_ne_zero (hα 0).ne' hx0)).div_const _
  have hw₁ : HasDerivAt (fun x => P.γ 1 / (P.α 1 * (1 - x)) / P.θ 1)
      ((0 * (P.α 1 * (1 - xs)) - P.γ 1 * (P.α 1 * -1)) / (P.α 1 * (1 - xs)) ^ 2 / P.θ 1) xs :=
    ((hasDerivAt_const xs (P.γ 1)).div (((hasDerivAt_id' xs).const_sub 1).const_mul (P.α 1))
      (mul_ne_zero (hα 1).ne' hx1)).div_const _
  have hWpos : 0 < P.γ 0 / (P.α 0 * xs) / P.θ 0 + P.γ 1 / (P.α 1 * (1 - xs)) / P.θ 1 := by
    rw [← hWeq]
    exact totalStimulus_twoTaskPoint_pos hP hxs
  have hg := hasDerivAt_allocationGap (μ₁ := P.μ 0) (ρ := ρ) (hμ 1) hxs
  have hm : HasDerivAt (fun x => P.recruitment Nm - (P.μ 0 * x + P.μ 1 * (1 - x)))
      (-(P.μ 0 * 1 + P.μ 1 * -1)) xs :=
    (((hasDerivAt_id' xs).const_mul (P.μ 0)).add
      (((hasDerivAt_id' xs).const_sub 1).const_mul (P.μ 1))).const_sub _
  have hH := (hg.const_mul (P.relativeDemand 0 * P.μ 1)).add
    (hm.mul (hw₀.sub ((hasDerivAt_id' xs).mul (hw₀.add hw₁))))
  have hF := hH.div (hw₀.add hw₁) hWpos.ne'
  refine ⟨_, -(1 / xs ^ 2) - P.μ 0 * ρ / P.μ 1 * (1 / (1 - xs) ^ 2) - (1 + ρ) / P.μ 1, ?_,
    hF.congr_of_eventuallyEq ?_, ?_⟩
  · have h1 : 0 < 1 / xs ^ 2 := by have := hxs.1; positivity
    have h2 : 0 ≤ P.μ 0 * ρ / P.μ 1 * (1 / (1 - xs) ^ 2) := by
      have := hμ 0; have := hμ 1; positivity
    have h3 : 0 < (1 + ρ) / P.μ 1 := by have := hμ 1; positivity
    linarith
  · filter_upwards [Ioo_mem_nhds hxs.1 hxs.2] with x hx
    have h := colonyField_twoTaskPoint_inside_gen hP (N := Nm) hx
    have hW := totalStimulus_twoTaskPoint_pos hP (N := Nm) hx
    rw [hWeq] at h hW
    change (P.colonyField (P.twoTaskPoint Nm x)).2.1 0 = _
    simp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    rw [eq_div_iff hW.ne', h]
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    rw [hWeq, hgap, hΦ, sub_self]
    generalize P.γ 0 / (P.α 0 * xs) / P.θ 0 + P.γ 1 / (P.α 1 * (1 - xs)) / P.θ 1 = Wv at hWpos ⊢
    have hWv : Wv ≠ 0 := hWpos.ne'
    field_simp
    ring

/-! ### The Jacobian matrix at the smaller equilibrium -/

private theorem det_block {a b c d m₁ m₂ e f : ℝ} :
    (!![a, b, 0, 0; c, d, m₁, m₂; 0, 0, e, 0; 0, 0, 0, f] : Matrix (Fin 4) (Fin 4) ℝ).det =
      (a * d - b * c) * e * f := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

private theorem det_lower {v₂ v₃ : ℝ} :
    (!![1, 0, 0, 0; 0, 1, 0, 0; 0, v₂, 1, 0; 0, v₃, 0, 1] : Matrix (Fin 4) (Fin 4) ℝ).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix]

-- A real `4 × 4` matrix with negative determinant has a positive real eigenvalue.
private theorem exists_pos_eigenvalue {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.det < 0) :
    ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re := by
  have h0 : A.charpoly.eval 0 < 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have := Matrix.det_eq_sign_charpoly_coeff A
    simp only [Fintype.card_fin] at this
    norm_num at this
    linarith
  obtain ⟨y, hy, hy0⟩ : ∃ y, A.charpoly.IsRoot y ∧ 0 ≤ y := by
    by_contra h
    push Not at h
    have := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (P := A.charpoly) (x := 0)
      (fun y hy => h y hy) (by rw [(Matrix.charpoly_monic A).leadingCoeff]; norm_num)
    linarith
  have hypos : 0 < y := lt_of_le_of_ne hy0 fun h => by
    rw [← h] at hy
    exact absurd hy.eq_zero h0.ne
  refine ⟨(y : ℂ), ?_, by simpa using hypos⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot,
    Polynomial.eval_map]
  have : (y : ℂ) = algebraMap ℝ ℂ y := rfl
  rw [this, Polynomial.eval₂_hom, hy.eq_zero, map_zero]

-- The inside allocation and the smaller colony size of the two-task equilibria.
private noncomputable def insideStar (P : ResponseThresholdColony (Fin 2)) : ℝ :=
  insideAllocation (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0)

private noncomputable def sizeMinusStar (P : ResponseThresholdColony (Fin 2)) : ℝ :=
  colonySizeMinus P.r P.b (P.μ 0 * P.insideStar + P.μ 1 * (1 - P.insideStar))

-- The smaller equilibrium in the coordinates `(N, x₁, D₁, D₂)`.
private noncomputable def smallerEquilibrium (P : ResponseThresholdColony (Fin 2)) : Fin 4 → ℝ :=
  ![P.sizeMinusStar, P.insideStar, P.γ 0 / (P.α 0 * P.insideStar),
    P.γ 1 / (P.α 1 * (1 - P.insideStar))]

private theorem smaller_facts (hP : P.Positive) (hs : P.s = 2) (hμ : P.μ 0 < P.μ 1)
    (hH : 4 * P.b * P.μ 1 ^ 2 < P.r ^ 2) :
    P.insideStar ∈ Ioo 0 1 ∧
      allocationGap (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0) P.insideStar = 0 ∧
      0 < P.sizeMinusStar ∧
      P.recruitment P.sizeMinusStar = P.μ 0 * P.insideStar + P.μ 1 * (1 - P.insideStar) ∧
      P.sizeMinusStar ^ 2 < P.b := by
  have hP' := hP
  obtain ⟨hr, hb, -, hμp, -, -, -⟩ := hP'
  have hρ : 0 < P.relativeDemand 1 / P.relativeDemand 0 :=
    div_pos (relativeDemand_pos hP 1) (relativeDemand_pos hP 0)
  obtain ⟨hxs, hgap⟩ := insideAllocation_spec (hμp 0) (hμp 1) hρ
  have hxs' : P.insideStar ∈ Ioo 0 1 := hxs
  obtain ⟨hlo, hhi⟩ := mubar_bounds hμ hxs'
  have hμbar : 0 < P.μ 0 * P.insideStar + P.μ 1 * (1 - P.insideStar) := (hμp 0).trans hlo
  have hD : 4 * P.b * (P.μ 0 * P.insideStar + P.μ 1 * (1 - P.insideStar)) ^ 2 < P.r ^ 2 := by
    have : (P.μ 0 * P.insideStar + P.μ 1 * (1 - P.insideStar)) ^ 2 < P.μ 1 ^ 2 := by nlinarith
    nlinarith
  obtain ⟨hNm, hNlt, hiff⟩ := colonySize_spec hr hb hμbar hD
  have hprod := colonySizeMinus_mul_colonySizePlus hμbar hD
  refine ⟨hxs, hgap, hNm, ?_, ?_⟩
  · rw [recruitment_of_two hs]
    exact (hiff _ hNm).2 (Or.inl rfl)
  · unfold sizeMinusStar
    nlinarith

-- The Jacobian matrix of the reduced field at the smaller equilibrium has negative determinant.
private theorem det_jacobian_neg (hP : P.Positive) (hs : P.s = 2) (hμ : P.μ 0 < P.μ 1)
    (hH : 4 * P.b * P.μ 1 ^ 2 < P.r ^ 2) :
    (LinearMap.toMatrix' (fderiv ℝ P.reducedField P.smallerEquilibrium :
      (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)).det < 0 := by
  obtain ⟨hxs, hgap, hNm, hΦ, hNb⟩ := smaller_facts hP hs hμ hH
  have hP' := hP
  obtain ⟨hr, hb, -, hμp, hθ, hγ, hα⟩ := hP'
  set xs := P.insideStar
  set Nm := P.sizeMinusStar
  set D1 := P.γ 0 / (P.α 0 * xs)
  set D2 := P.γ 1 / (P.α 1 * (1 - xs))
  have hx0 : xs ≠ 0 := hxs.1.ne'
  have hx1 : 1 - xs ≠ 0 := (sub_pos.2 hxs.2).ne'
  have hD1 : P.α 0 * xs * D1 = P.γ 0 := by
    simp only [D1]
    have := (hα 0).ne'
    field_simp
  have hD2 : P.α 1 * (1 - xs) * D2 = P.γ 1 := by
    simp only [D2]
    have := (hα 1).ne'
    field_simp
  have hWeq : P.totalStimulus (P.twoTaskPoint Nm xs).2.2 = D1 / P.θ 0 + D2 / P.θ 1 := by
    simp only [totalStimulus, twoTaskPoint, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, D1, D2]
  have hWpos : 0 < D1 / P.θ 0 + D2 / P.θ 1 := by
    rw [← hWeq]
    exact totalStimulus_twoTaskPoint_pos hP hxs
  have hΦ2 : P.r * Nm / (P.b + Nm ^ 2) = P.μ 0 * xs + P.μ 1 * (1 - xs) := by
    rw [← recruitment_of_two hs]
    exact hΦ
  -- the derivative
  have hu : P.smallerEquilibrium = ![Nm, xs, D1, D2] := rfl
  have hF : HasFDerivAt P.reducedField (fderiv ℝ P.reducedField P.smallerEquilibrium)
      P.smallerEquilibrium :=
    ((contDiffAt_reducedField hP hs (u := P.smallerEquilibrium) hWpos.ne').differentiableAt
      one_ne_zero).hasFDerivAt
  set L := fderiv ℝ P.reducedField P.smallerEquilibrium
  -- column 0
  have hc0 : HasDerivAt (fun t => (![t, xs, D1, D2] : Fin 4 → ℝ)) ![1, 0, 0, 0] Nm := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasDerivAt_id' Nm
    all_goals exact hasDerivAt_const _ _
  have hL0 := hasDerivAt_pi.1 ((hF : HasFDerivAt P.reducedField L
    ((fun t => (![t, xs, D1, D2] : Fin 4 → ℝ)) Nm)).comp_hasDerivAt Nm hc0)
  have hE0 := hasDerivAt_pi.1 (hasDerivAt_col0 hP hs hΦ2 hD1 hD2)
  -- column 1
  set v₂ := (0 * (P.α 0 * xs) - P.γ 0 * (P.α 0 * 1)) / (P.α 0 * xs) ^ 2
  set v₃ := (0 * (P.α 1 * (1 - xs)) - P.γ 1 * (P.α 1 * -1)) / (P.α 1 * (1 - xs)) ^ 2
  have hc1 : HasDerivAt (fun x => (![Nm, x, P.γ 0 / (P.α 0 * x), P.γ 1 / (P.α 1 * (1 - x))] :
      Fin 4 → ℝ)) ![0, 1, v₂, v₃] xs := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' xs
    · exact (hasDerivAt_const xs (P.γ 0)).div ((hasDerivAt_id' xs).const_mul (P.α 0))
        (mul_ne_zero (hα 0).ne' hx0)
    · exact (hasDerivAt_const xs (P.γ 1)).div (((hasDerivAt_id' xs).const_sub 1).const_mul (P.α 1))
        (mul_ne_zero (hα 1).ne' hx1)
  have hL1 := hasDerivAt_pi.1 ((hF : HasFDerivAt P.reducedField L
    ((fun x => (![Nm, x, P.γ 0 / (P.α 0 * x), P.γ 1 / (P.α 1 * (1 - x))] : Fin 4 → ℝ))
      xs)).comp_hasDerivAt xs hc1)
  obtain ⟨ψ, gp, hgp, hψ, hψW⟩ := hasDerivAt_col1_row1 hP hxs hΦ hgap
  -- columns 2 and 3
  have hc2 : HasDerivAt (fun t => (![Nm, xs, t, D2] : Fin 4 → ℝ)) ![0, 0, 1, 0] D1 := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' D1
    · exact hasDerivAt_const _ _
  have hc3 : HasDerivAt (fun t => (![Nm, xs, D1, t] : Fin 4 → ℝ)) ![0, 0, 0, 1] D2 := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' D2
  have hL2 := hasDerivAt_pi.1 ((hF : HasFDerivAt P.reducedField L
    ((fun t => (![Nm, xs, t, D2] : Fin 4 → ℝ)) D1)).comp_hasDerivAt D1 hc2)
  have hL3 := hasDerivAt_pi.1 ((hF : HasFDerivAt P.reducedField L
    ((fun t => (![Nm, xs, D1, t] : Fin 4 → ℝ)) D2)).comp_hasDerivAt D2 hc3)
  obtain ⟨h20, h22, h23⟩ := hasDerivAt_col2 (Nm := Nm) (D1 := D1) hs hD2
  obtain ⟨h30, h32, h33⟩ := hasDerivAt_col3 (Nm := Nm) (D2 := D2) hs hD1
  obtain ⟨h12, h13⟩ := hasDerivAt_col1_row23 (Nm := Nm) hP hs hxs
  have h10 := hasDerivAt_col1_row0 (P := P) (Nm := Nm) (xs := xs) hs
  -- the entries
  have e00 := (hL0 0).unique (hE0 0)
  have e01 := (hL0 1).unique (hE0 1)
  have e02 := (hL0 2).unique (hE0 2)
  have e03 := (hL0 3).unique (hE0 3)
  have e10 := (hL1 0).unique h10
  have e11 := (hL1 1).unique hψ
  have e12 := (hL1 2).unique h12
  have e13 := (hL1 3).unique h13
  have e20 := (hL2 0).unique h20
  have e22 := (hL2 2).unique h22
  have e23 := (hL2 3).unique h23
  have e30 := (hL3 0).unique h30
  have e32 := (hL3 2).unique h32
  have e33 := (hL3 3).unique h33
  -- the matrix `A B`, with `B` the columns of the four directions
  set A := LinearMap.toMatrix' (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)
  set B : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, v₂, 1, 0; 0, v₃, 0, 1]
  have hAB : ∀ i k, (A * B) i k = L (fun j => B j k) i := fun i k => by
    rw [Matrix.mul_apply]
    have := congrFun (LinearMap.toMatrix'_mulVec (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)
      (fun j => B j k)) i
    change ∑ j, A i j * B j k = (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (fun j => B j k) i
    rw [← this]
    rfl
  have hcol0 : (fun j => B j 0) = ![1, 0, 0, 0] := by
    funext j
    fin_cases j <;> rfl
  have hcol1 : (fun j => B j 1) = ![0, 1, v₂, v₃] := by
    funext j
    fin_cases j <;> rfl
  have hcol2 : (fun j => B j 2) = ![0, 0, 1, 0] := by
    funext j
    fin_cases j <;> rfl
  have hcol3 : (fun j => B j 3) = ![0, 0, 0, 1] := by
    funext j
    fin_cases j <;> rfl
  set Φ' := P.r * (P.b - Nm ^ 2) / (P.b + Nm ^ 2) ^ 2
  set W := D1 / P.θ 0 + D2 / P.θ 1
  have hM : A * B = !![Nm * Φ', Nm * (P.μ 1 - P.μ 0), 0, 0;
      Φ' * (D1 / P.θ 0 / W - xs), ψ, (A * B) 1 2, (A * B) 1 3;
      0, 0, -(Nm * (P.α 0 * xs)), 0; 0, 0, 0, -(Nm * (P.α 1 * (1 - xs)))] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one] <;>
      first
      | (rw [hAB, hcol0]; first | exact e00 | exact e01 | exact e02 | exact e03)
      | (rw [hAB, hcol1]; first | exact e10 | exact e11 | exact e12 | exact e13)
      | (rw [hAB, hcol2]; first | exact e20 | exact e22 | exact e23)
      | (rw [hAB, hcol3]; first | exact e30 | exact e32 | exact e33)
  have hdet : A.det = (Nm * Φ' * ψ - Nm * (P.μ 1 - P.μ 0) * (Φ' * (D1 / P.θ 0 / W - xs))) *
      -(Nm * (P.α 0 * xs)) * -(Nm * (P.α 1 * (1 - xs))) := by
    have h1 : (A * B).det = A.det * B.det := Matrix.det_mul A B
    rw [det_lower, mul_one] at h1
    rw [← h1, hM, det_block]
  -- the sign
  rw [hWeq] at hψW
  have hΦ'pos : 0 < Φ' := by
    have : 0 < P.b - Nm ^ 2 := by linarith
    positivity
  have hψW' : ψ * W = P.relativeDemand 0 * P.μ 1 * gp + (P.μ 1 - P.μ 0) * (D1 / P.θ 0 - xs * W) :=
    hψW
  have hW0 : W ≠ 0 := hWpos.ne'
  have hsplit : (D1 / P.θ 0 / W - xs) * W = D1 / P.θ 0 - xs * W := by
    field_simp
  have hkey : (Nm * Φ' * ψ - Nm * (P.μ 1 - P.μ 0) * (Φ' * (D1 / P.θ 0 / W - xs))) * W =
      Nm * Φ' * (P.relativeDemand 0 * P.μ 1 * gp) := by
    calc (Nm * Φ' * ψ - Nm * (P.μ 1 - P.μ 0) * (Φ' * (D1 / P.θ 0 / W - xs))) * W =
          Nm * Φ' * (ψ * W) - Nm * (P.μ 1 - P.μ 0) * Φ' * ((D1 / P.θ 0 / W - xs) * W) := by
          ring
      _ = Nm * Φ' * (P.relativeDemand 0 * P.μ 1 * gp + (P.μ 1 - P.μ 0) * (D1 / P.θ 0 - xs * W)) -
          Nm * (P.μ 1 - P.μ 0) * Φ' * (D1 / P.θ 0 - xs * W) := by rw [hψW', hsplit]
      _ = Nm * Φ' * (P.relativeDemand 0 * P.μ 1 * gp) := by ring
  have hneg : Nm * Φ' * (P.relativeDemand 0 * P.μ 1 * gp) < 0 := by
    have := relativeDemand_pos hP 0
    have := hμp 1
    have h1 : 0 < Nm * Φ' * (P.relativeDemand 0 * P.μ 1) := by positivity
    have e : Nm * Φ' * (P.relativeDemand 0 * P.μ 1 * gp) =
        Nm * Φ' * (P.relativeDemand 0 * P.μ 1) * gp := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg h1 hgp
  have hbr : Nm * Φ' * ψ - Nm * (P.μ 1 - P.μ 0) * (Φ' * (D1 / P.θ 0 / W - xs)) < 0 := by
    by_contra h
    push Not at h
    have := mul_nonneg h hWpos.le
    linarith
  rw [hdet]
  have hd1 : 0 < Nm * (P.α 0 * xs) := by have := hα 0; have := hxs.1; positivity
  have hd2 : 0 < Nm * (P.α 1 * (1 - xs)) := by
    have := hα 1
    have := sub_pos.2 hxs.2
    positivity
  have h3 : 0 < -(Nm * (P.α 0 * xs)) * -(Nm * (P.α 1 * (1 - xs))) := by
    rw [neg_mul_neg]
    exact mul_pos hd1 hd2
  rw [mul_assoc]
  exact mul_neg_of_neg_of_pos hbr h3

/-! ### Instability -/

private theorem norm_liftState_sub (u v : Fin 4 → ℝ) :
    ‖liftState u - liftState v‖ = ‖u - v‖ := by
  apply le_antisymm
  · have h : ∀ i, |u i - v i| ≤ ‖u - v‖ := fun i => by
      have := norm_le_pi_norm (u - v) i
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    rw [norm_prod_le_iff, norm_prod_le_iff]
    refine ⟨?_, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_,
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_⟩
    · simpa [liftState, Real.norm_eq_abs] using h 0
    · fin_cases i
      · simpa [liftState, Real.norm_eq_abs] using h 1
      · have := h 1
        simp only [liftState, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Fin.mk_one, Fin.isValue,
          Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs]
        rw [show 1 - u 1 - (1 - v 1) = -(u 1 - v 1) by ring, abs_neg]
        exact this
    · fin_cases i
      · simpa [liftState, Real.norm_eq_abs] using h 2
      · simpa [liftState, Real.norm_eq_abs] using h 3
  · have k0 : ‖(u - v) 0‖ ≤ ‖liftState u - liftState v‖ :=
      calc ‖(u - v) 0‖ = ‖(liftState u - liftState v).1‖ := rfl
        _ ≤ _ := norm_fst_le _
    have k1 : ‖(u - v) 1‖ ≤ ‖liftState u - liftState v‖ :=
      calc ‖(u - v) 1‖ = ‖(liftState u - liftState v).2.1 0‖ := rfl
        _ ≤ ‖(liftState u - liftState v).2.1‖ := norm_le_pi_norm _ 0
        _ ≤ ‖(liftState u - liftState v).2‖ := norm_fst_le _
        _ ≤ _ := norm_snd_le _
    have k2 : ‖(u - v) 2‖ ≤ ‖liftState u - liftState v‖ :=
      calc ‖(u - v) 2‖ = ‖(liftState u - liftState v).2.2 0‖ := rfl
        _ ≤ ‖(liftState u - liftState v).2.2‖ := norm_le_pi_norm _ 0
        _ ≤ ‖(liftState u - liftState v).2‖ := norm_snd_le _
        _ ≤ _ := norm_snd_le _
    have k3 : ‖(u - v) 3‖ ≤ ‖liftState u - liftState v‖ :=
      calc ‖(u - v) 3‖ = ‖(liftState u - liftState v).2.2 1‖ := rfl
        _ ≤ ‖(liftState u - liftState v).2.2‖ := norm_le_pi_norm _ 1
        _ ≤ ‖(liftState u - liftState v).2‖ := norm_snd_le _
        _ ≤ _ := norm_snd_le _
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    fin_cases i
    exacts [k0, k1, k2, k3]

-- The lift of a solution of the reduced field near the smaller equilibrium solves the model.
private theorem hasDerivAt_liftState {x : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P.reducedField (x t)) t) (hW : 0 < x t 2 / P.θ 0 + x t 3 / P.θ 1) :
    HasDerivAt (fun t => liftState (x t)) (P.colonyField (liftState (x t))) t := by
  have hsum := sum_colonyField_x (P := P) (N := x t 0) (x := ![x t 1, 1 - x t 1])
    (D := ![x t 2, x t 3]) (by
      simp only [totalStimulus, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hW.ne')
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel,
    sub_self, mul_zero, neg_zero] at hsum
  have hx1 : (P.colonyField (liftState (x t))).2.1 1 =
      -(P.colonyField (liftState (x t))).2.1 0 := by
    have : (P.colonyField (liftState (x t))).2.1 0 +
        (P.colonyField (liftState (x t))).2.1 1 = 0 := hsum
    linarith
  have hc := hasDerivAt_pi.1 hx
  refine (hc 0).prodMk ((hasDerivAt_pi.2 fun i => ?_).prodMk (hasDerivAt_pi.2 fun i => ?_))
  · fin_cases i
    · exact hc 1
    · change HasDerivAt (fun s => 1 - x s 1) ((P.colonyField (liftState (x t))).2.1 1) t
      rw [hx1]
      exact (hc 1).const_sub 1
  · fin_cases i
    · exact hc 2
    · exact hc 3

-- The smaller equilibrium is unstable: solutions from initial points arbitrarily close to it,
-- in the state space, reach a fixed distance from it.
private theorem smallerEquilibrium_unstable (hP : P.Positive) (hs : P.s = 2) (hμ : P.μ 0 < P.μ 1)
    (hH : 4 * P.b * P.μ 1 ^ 2 < P.r ^ 2) :
    ∃ ε > 0, ∀ δ > 0, ∃ z₀ ∈ stateSpace (Fin 2),
      ‖z₀ - P.twoTaskPoint P.sizeMinusStar P.insideStar‖ < δ ∧ ∃ T, 0 ≤ T ∧
        ∃ z : ℝ → ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ), z 0 = z₀ ∧
          (∀ t ∈ Icc 0 T, HasDerivAt z (P.colonyField (z t)) t) ∧
          ε ≤ ‖z T - P.twoTaskPoint P.sizeMinusStar P.insideStar‖ := by
  obtain ⟨hxs, hgap, hNm, hΦ, hNb⟩ := smaller_facts hP hs hμ hH
  have hP' := hP
  obtain ⟨hr, hb, -, hμp, hθ, hγ, hα⟩ := hP'
  set us := P.smallerEquilibrium
  have hlift : liftState us = P.twoTaskPoint P.sizeMinusStar P.insideStar := rfl
  -- a ball around the equilibrium in the interior of the state space
  set r₀ := min (min P.sizeMinusStar P.insideStar) (min (1 - P.insideStar)
    (min (P.γ 0 / (P.α 0 * P.insideStar)) (P.γ 1 / (P.α 1 * (1 - P.insideStar)))))
  have hD1 : 0 < P.γ 0 / (P.α 0 * P.insideStar) := by
    have := hγ 0; have := hα 0; have := hxs.1; positivity
  have hD2 : 0 < P.γ 1 / (P.α 1 * (1 - P.insideStar)) := by
    have := hγ 1; have := hα 1; have := sub_pos.2 hxs.2; positivity
  have hr₀ : 0 < r₀ := lt_min (lt_min hNm hxs.1) (lt_min (sub_pos.2 hxs.2) (lt_min hD1 hD2))
  have hgood : ∀ u : Fin 4 → ℝ, ‖u - us‖ < r₀ →
      0 < u 0 ∧ 0 < u 1 ∧ u 1 < 1 ∧ 0 < u 2 ∧ 0 < u 3 := fun u hu => by
    have h : ∀ i, |u i - us i| < r₀ := fun i => by
      have := norm_le_pi_norm (u - us) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      linarith
    have h0 := abs_lt.1 (h 0)
    have h1 := abs_lt.1 (h 1)
    have h2 := abs_lt.1 (h 2)
    have h3 := abs_lt.1 (h 3)
    have m1 : r₀ ≤ P.sizeMinusStar := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : r₀ ≤ P.insideStar := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : r₀ ≤ 1 - P.insideStar := (min_le_right _ _).trans (min_le_left _ _)
    have m4 : r₀ ≤ P.γ 0 / (P.α 0 * P.insideStar) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have m5 : r₀ ≤ P.γ 1 / (P.α 1 * (1 - P.insideStar)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    simp only [us, smallerEquilibrium, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hW : ∀ u : Fin 4 → ℝ, ‖u - us‖ < r₀ → 0 < u 2 / P.θ 0 + u 3 / P.θ 1 := fun u hu => by
    obtain ⟨-, -, -, h2, h3⟩ := hgood u hu
    have := hθ 0
    have := hθ 1
    positivity
  -- a smooth map that is the identity near the equilibrium and stays in the ball
  let χ : ContDiffBump us := ⟨r₀ / 4, r₀ / 2, by positivity, by linarith⟩
  let φ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun u => us + χ u • (u - us)
  have hφ : ContDiff ℝ 1 φ := contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
  have hφr : ∀ u, ‖φ u - us‖ < r₀ := fun u => by
    have e : φ u - us = χ u • (u - us) := by simp only [φ, add_sub_cancel_left]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
    by_cases hu : ‖u - us‖ < r₀ / 2
    · calc χ u * ‖u - us‖ ≤ 1 * ‖u - us‖ := mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)
        _ < r₀ := by linarith
    · push Not at hu
      rw [χ.zero_of_le_dist (by rw [dist_eq_norm]; exact hu), zero_mul]
      exact hr₀
  have hφid : ∀ u, ‖u - us‖ ≤ r₀ / 4 → φ u = u := fun u hu => by
    have h1 : χ u = 1 := χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_eq_norm]; exact hu)
    simp only [φ, h1, one_smul, add_sub_cancel]
  -- the modified field
  set f : (Fin 4 → ℝ) → Fin 4 → ℝ := fun u => P.reducedField (φ u)
  have hfC1 : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro u
    exact (contDiffAt_reducedField hP hs (hW _ (hφr u)).ne').comp u hφ.contDiffAt
  have hus : φ us = us := hφid us (by simp only [sub_self, norm_zero]; positivity)
  have hf0 : f us = 0 := by
    simp only [f, hus]
    have hE := colonyField_twoTaskPoint_eq_zero hP hxs hΦ hgap (N := P.sizeMinusStar)
    rw [← hlift] at hE
    funext i
    fin_cases i
    · exact congrArg Prod.fst hE
    · exact congrFun (congrArg (fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.2.1) hE) 0
    · exact congrFun (congrArg (fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.2.2) hE) 0
    · exact congrFun (congrArg (fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => z.2.2) hE) 1
  have hF : HasFDerivAt P.reducedField (fderiv ℝ P.reducedField us) us :=
    ((contDiffAt_reducedField hP hs (hW us (by simpa using hr₀)).ne').differentiableAt
      one_ne_zero).hasFDerivAt
  have hfA : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin'
      (LinearMap.toMatrix' (fderiv ℝ P.reducedField us : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)))) us := by
    rw [Matrix.toLin'_toMatrix']
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds us (by positivity : (0 : ℝ) < r₀ / 4)] with u hu
    rw [mem_ball, dist_eq_norm] at hu
    simp only [f, hφid u hu.le]
  obtain ⟨ε₀, hε₀, hinst⟩ :=
    MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt
      hf0 hfC1 hfA (exists_pos_eigenvalue (det_jacobian_neg hP hs hμ hH))
  -- the escape radius
  refine ⟨min ε₀ (r₀ / 4), lt_min hε₀ (by positivity), fun δ hδ => ?_⟩
  set ε := min ε₀ (r₀ / 4)
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  obtain ⟨x₀, hx₀, T, hT, x, hx0, hxd, hxT⟩ := hinst (min δ ε) (lt_min hδ hε)
  have hx₀ε : ‖x₀ - us‖ < ε := hx₀.trans_le (min_le_right _ _)
  have hx₀δ : ‖x₀ - us‖ < δ := hx₀.trans_le (min_le_left _ _)
  -- the first time the solution is at distance `ε`
  have hxc : ContinuousOn (fun t => ‖x t - us‖) (Icc 0 T) := fun t ht =>
    ((hxd t ht).continuousAt.sub continuousAt_const).norm.continuousWithinAt
  set S := {t ∈ Icc 0 T | ε ≤ ‖x t - us‖}
  have hSc : IsClosed S := hxc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, (min_le_left _ _).trans hxT⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hτS : sInf S ∈ S := hSc.csInf_mem hSne hSbdd
  obtain ⟨⟨hτ0, hτT⟩, hτε⟩ := hτS
  have hbefore : ∀ t ∈ Ico 0 (sInf S), ‖x t - us‖ < ε := fun t ht => by
    by_contra h
    push Not at h
    exact absurd (csInf_le hSbdd ⟨⟨ht.1, ht.2.le.trans hτT⟩, h⟩) (not_le.2 ht.2)
  have hτpos : 0 < sInf S := by
    rcases eq_or_lt_of_le hτ0 with h | h
    · rw [← h, hx0] at hτε
      linarith
    · exact h
  have hin : ∀ t ∈ Icc 0 (sInf S), ‖x t - us‖ ≤ ε := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]
      have hc' : ContinuousWithinAt (fun t => ‖x t - us‖) (Iio (sInf S)) (sInf S) :=
        ((hxd _ ⟨hτ0, hτT⟩).continuousAt.sub continuousAt_const).norm.continuousWithinAt
      refine le_of_tendsto hc' ?_
      filter_upwards [Ioo_mem_nhdsLT hτpos] with s hs using (hbefore s ⟨hs.1.le, hs.2⟩).le
    · exact (hbefore t ⟨ht.1, h⟩).le
  -- the lifted solution
  refine ⟨liftState x₀, ?_, ?_, sInf S, hτ0, fun t => liftState (x t), congrArg liftState hx0,
    fun t ht => ?_, ?_⟩
  · obtain ⟨h0, h1, h1', h2, h3⟩ := hgood x₀ (hx₀ε.trans_le (min_le_right _ _) |>.trans
      (by linarith))
    refine ⟨h0.le, fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i
      · exact h1.le
      · change 0 ≤ 1 - x₀ 1
        linarith
    · simp [liftState, Fin.sum_univ_two]
    · fin_cases i
      · exact h2.le
      · exact h3.le
  · rw [← hlift, norm_liftState_sub]
    exact hx₀δ
  · have hball : ‖x t - us‖ ≤ r₀ / 4 := (hin t ht).trans (min_le_right _ _)
    have hd := hxd t ⟨ht.1, ht.2.trans hτT⟩
    simp only [f, hφid _ hball] at hd
    exact hasDerivAt_liftState hd (hW _ (by linarith))
  · rw [← hlift, norm_liftState_sub]
    exact hτε

/-! ### The theorem -/

/-- **Colony size and task allocation for two task groups.** Let all parameters be positive,
`s = 2`, `μ₁ < μ₂` and `f(N_c(μ₂), μ₂) < 0`, and let `ρ = D̂₂ / D̂₁` with `D̂ i = γ i / (θ i α i)`.
Let `x₁* ∈ (0, 1)` be the inside allocation, `μ = μ₁ x₁* + μ₂ (1 - x₁*)` and
`N±(μ) = (r ± √(r² - 4 b μ²)) / (2 μ)`. Then:

1. `x₁*` is the only solution in `(0, 1)` of
   `(1 - x)² = μ₁ ρ x² / μ₂ + x (1 - x) ((1 + ρ) x - 1) / μ₂`;
2. the equilibria in the state space with `N ≠ 0` are exactly the two points with inside
   allocation `x₁*`, demands `D i = γ i / (α i x i*)` and colony sizes `0 < N₋* < N₊*`, where
   `N±* = N±(μ)`;
3. the equilibrium with `N₋*` is unstable: for some `ε > 0`, arbitrarily close to it there are
   initial points in the state space whose solutions reach distance `ε` from it;
4. `N₊(μ₂) < N₊* < N₊(μ₁)`; `N₊(μ₁ x + μ₂ (1 - x))` increases with the inside allocation `x` and
   decreases with the outside allocation; and `N₊*` decreases with `μ₁ ∈ (0, μ₂)` and with `ρ`;
5. the threshold `x̂₁ = (ρ (1 + μ₁) + 2 - √(ρ² (1 + μ₁)² + 4 ρ μ₁)) / (2 (1 + ρ))` is the smaller
   positive root of `x² - (ρ (1 + μ₁) + 2) x / (1 + ρ) + 1 / (1 + ρ)`, with
   `0 < x̂₁ < 1 / (1 + ρ)` and `x̂₁ < x₁*`;
6. `x₁*` increases with `D̂₁ / D̂₂` and with `μ₂`, and decreases with `μ₁`.

Source: Y. Kang and G. Theraulaz, Bull. Math. Biol. 78 (2016) 879–915, numbering of
arXiv:1511.04769v1 (the version read): Section 3, Theorem 3.2.

Source's version: Theorem 3.2 assumes Condition H, which also asks `N(0) > Nₘ⁻` of a solution. -/
theorem two_task_allocation (hP : P.Positive) (hs : P.s = 2) (hμ : P.μ 0 < P.μ 1)
    (hH : P.alleeGap (P.μ 1) (P.criticalSize (P.μ 1)) < 0) :
    let ρ := P.relativeDemand 1 / P.relativeDemand 0
    let x₁ := insideAllocation (P.μ 0) (P.μ 1) ρ
    let μ := P.μ 0 * x₁ + P.μ 1 * (1 - x₁)
    let xc := allocationThreshold (P.μ 0) ρ
    (x₁ ∈ Ioo 0 1 ∧ ∀ x ∈ Ioo (0 : ℝ) 1,
      (1 - x) ^ 2 = P.μ 0 * ρ / P.μ 1 * x ^ 2 + x * (1 - x) / P.μ 1 * ((1 + ρ) * x - 1) ↔
        x = x₁) ∧
    (0 < colonySizeMinus P.r P.b μ ∧ colonySizeMinus P.r P.b μ < colonySizePlus P.r P.b μ ∧
      ∀ w ∈ stateSpace (Fin 2), w.1 ≠ 0 → (P.colonyField w = 0 ↔
        w = P.twoTaskPoint (colonySizePlus P.r P.b μ) x₁ ∨
          w = P.twoTaskPoint (colonySizeMinus P.r P.b μ) x₁)) ∧
    (∃ ε > 0, ∀ δ > 0, ∃ z₀ ∈ stateSpace (Fin 2),
      ‖z₀ - P.twoTaskPoint (colonySizeMinus P.r P.b μ) x₁‖ < δ ∧ ∃ T, 0 ≤ T ∧
        ∃ z : ℝ → ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ), z 0 = z₀ ∧
          (∀ t ∈ Icc 0 T, HasDerivAt z (P.colonyField (z t)) t) ∧
          ε ≤ ‖z T - P.twoTaskPoint (colonySizeMinus P.r P.b μ) x₁‖) ∧
    (colonySizePlus P.r P.b (P.μ 1) < colonySizePlus P.r P.b μ ∧
      colonySizePlus P.r P.b μ < colonySizePlus P.r P.b (P.μ 0) ∧
      StrictMonoOn (fun x => colonySizePlus P.r P.b (P.μ 0 * x + P.μ 1 * (1 - x))) (Icc 0 1) ∧
      StrictAntiOn (fun x => colonySizePlus P.r P.b (P.μ 0 * (1 - x) + P.μ 1 * x)) (Icc 0 1) ∧
      StrictAntiOn (fun m => colonySizePlus P.r P.b
        (m * insideAllocation m (P.μ 1) ρ + P.μ 1 * (1 - insideAllocation m (P.μ 1) ρ)))
        (Ioo 0 (P.μ 1)) ∧
      StrictAntiOn (fun σ => colonySizePlus P.r P.b (P.μ 0 * insideAllocation (P.μ 0) (P.μ 1) σ +
        P.μ 1 * (1 - insideAllocation (P.μ 0) (P.μ 1) σ))) (Ioi 0)) ∧
    (xc ^ 2 - (ρ * (1 + P.μ 0) + 2) / (1 + ρ) * xc + 1 / (1 + ρ) = 0 ∧
      (∀ y, y ^ 2 - (ρ * (1 + P.μ 0) + 2) / (1 + ρ) * y + 1 / (1 + ρ) = 0 → xc ≤ y) ∧
      0 < xc ∧ xc < 1 / (1 + ρ) ∧ xc < x₁) ∧
    (StrictMonoOn (fun σ => insideAllocation (P.μ 0) (P.μ 1) σ⁻¹) (Ioi 0) ∧
      StrictMonoOn (fun m => insideAllocation (P.μ 0) m ρ) (Ioi 0) ∧
      StrictAntiOn (fun m => insideAllocation m (P.μ 1) ρ) (Ioi 0)) := by
  intro ρ x₁ μ xc
  have hP' := hP
  obtain ⟨hr, hb, -, hμp, -, -, -⟩ := hP'
  have hH' : 4 * P.b * P.μ 1 ^ 2 < P.r ^ 2 := (alleeGap_criticalSize_neg_iff hs (hμp 1)).1 hH
  have hρ : 0 < ρ := div_pos (relativeDemand_pos hP 1) (relativeDemand_pos hP 0)
  obtain ⟨hxs, hgap⟩ := insideAllocation_spec (hμp 0) (hμp 1) hρ
  obtain ⟨hlo, hhi⟩ := mubar_bounds hμ hxs
  have hμpos : 0 < μ := (hμp 0).trans hlo
  have hD : 4 * P.b * μ ^ 2 < P.r ^ 2 := by
    have : μ ^ 2 < P.μ 1 ^ 2 := by nlinarith
    nlinarith
  obtain ⟨hNm, hNlt, -⟩ := colonySize_spec hr hb hμpos hD
  refine ⟨⟨hxs, fun x hx => ?_⟩,
    ⟨hNm, hNlt, fun w hw hN => colonyField_eq_zero_iff hP hs hμ hH' hw hN⟩,
    smallerEquilibrium_unstable hP hs hμ hH', ⟨?_, ?_, colonySizePlus_strictMonoOn_inside hr hb
      (hμp 0) hμ hH', colonySizePlus_strictAntiOn_outside hr hb (hμp 0) hμ hH',
      colonySizePlus_strictAntiOn_mortality_inside hr hb (hμp 1) hρ hH',
      colonySizePlus_strictAntiOn_ratio hr hb (hμp 0) hμ hH'⟩,
    ⟨(allocationThreshold_spec (hμp 0) hρ).1, (allocationThreshold_spec (hμp 0) hρ).2.1,
      (allocationThreshold_spec (hμp 0) hρ).2.2.1, (allocationThreshold_spec (hμp 0) hρ).2.2.2,
      allocationThreshold_lt_insideAllocation (hμp 0) hμ.le hρ⟩,
    ⟨fun σ hσ σ' hσ' hlt => ?_, insideAllocation_strictMonoOn_mortality_outside (hμp 0) hρ,
      insideAllocation_strictAntiOn_mortality_inside (hμp 1) hρ⟩⟩
  · rw [← allocationGap_eq_zero_iff (hμp 1) hx]
    exact ⟨fun h => eq_insideAllocation (hμp 0) (hμp 1) hρ hx h, fun h => h ▸ hgap⟩
  · have hdom : ∀ m, 0 < m → m ≤ P.μ 1 → m ∈ {μ | 0 < μ ∧ 4 * P.b * μ ^ 2 ≤ P.r ^ 2} :=
      fun m hm hm' => ⟨hm, by
        have : m ^ 2 ≤ P.μ 1 ^ 2 := pow_le_pow_left₀ hm.le hm' 2
        nlinarith⟩
    exact colonySizePlus_strictAntiOn hr hb (hdom μ hμpos hhi.le) (hdom _ (hμp 1) le_rfl) hhi
  · have hdom : ∀ m, 0 < m → m ≤ P.μ 1 → m ∈ {μ | 0 < μ ∧ 4 * P.b * μ ^ 2 ≤ P.r ^ 2} :=
      fun m hm hm' => ⟨hm, by
        have : m ^ 2 ≤ P.μ 1 ^ 2 := pow_le_pow_left₀ hm.le hm' 2
        nlinarith⟩
    exact colonySizePlus_strictAntiOn hr hb (hdom _ (hμp 0) hμ.le) (hdom μ hμpos hhi.le) hlo
  · have hσ0 : (0 : ℝ) < σ := hσ
    have hσ'0 : (0 : ℝ) < σ' := hσ'
    exact insideAllocation_strictAntiOn_ratio (hμp 0) (hμp 1) (inv_pos.2 hσ'0) (inv_pos.2 hσ0)
      (inv_strictAnti₀ hσ0 hlt)

end ResponseThresholdColony

end Domains.Biology.Ecology.TaskAllocation
