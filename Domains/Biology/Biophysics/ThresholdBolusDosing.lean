/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.ODE.LinearStability

/-!
# Per-cycle tumor growth exponent under periodic bolus dosing

A hybrid model of drug effects on tumor growth (Li, Qian, Bittner and Dougherty, 2012).
Proliferating tumor cells `x₁` grow at rate `β₁` and are damaged by the drug at rate `γ(u)`,
where `u(t)` is the drug concentration; damaged cells pass through a chain of transit
compartments at rate `k₁`:

  `x₁' = β₁ x₁ - γ(u) x₁`,  `x₂' = γ(u) x₁ - k₁ x₂`,  `xⱼ' = k₁ (xⱼ₋₁ - xⱼ)` for `j = 3, …, n`.

The effect `γ = thresholdEffect q θlo θhi` is the piecewise-linear threshold (hybrid)
approximation of a sigmoidal `E_max` curve, and a bolus every `τ` without accumulation gives the
concentration `u = periodicBolusConcentration ζ lam τ`, the one-compartment washout
`MathlibExt.Biology.Biophysics.CompartmentKinetics.amount lam 0 ζ` restarted at every multiple of
`τ`. For a frozen concentration the system is `x' = A x` with `A = tumorMatrix n β₁ k₁ γ(u)`.

`per_cycle_tumor_growth_exponent` states the source's Theorem 1 (the matrix is lower triangular,
its eigenvalues are `β₁ - γ(u)` and `-k₁` repeated `n - 1` times, every solution decays when
`γ(u) > β₁`, and the tumor grows exponentially when `γ(u) < β₁`) and the per-cycle growth law
`x₁((k + 1)τ) = x₁(kτ) e^Ψ` with `Ψ = cycleExponent β₁ q θlo θhi ζ lam τ`, together with the
closed forms of `Ψ` when the concentration has fallen to the lower threshold by the end of each
cycle.

The decay statement is the repository's `linear_ode_asymptotic_stability` applied to the
tumor matrix, whose complex eigenvalues are its diagonal entries (`Matrix.charpoly` of a lower
triangular matrix); the per-cycle law integrates the scalar linear equation of `x₁` on one cycle.

## References

* X. Li, L. Qian, M. L. Bittner and E. R. Dougherty, *A systems biology approach in therapeutic
  response study for different dosing regimens: a modeling study of drug effects on tumor
  growth using hybrid systems*, Cancer Informatics 11 (2012), 41–60, Eqs. (1)–(15) and
  (16)–(40), and Theorem 1 of Appendix A.
-/

@[expose] public section

open Real Set Filter Topology
open scoped Matrix
open Polynomial (X C)
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount amount_bolus)

namespace Domains.Biology.Biophysics.ThresholdBolusDosing

/-- **Threshold pharmacodynamic effect.** The piecewise-linear (hybrid) drug effect $\gamma(u)$
at concentration $u$, with lower threshold `θlo` ($\underline\theta$, the minimum effective
concentration), upper threshold `θhi` ($\overline\theta$, the maximum effective concentration)
and slope $q$: it is $0$ if $u < \underline\theta$, otherwise $q (u - \underline\theta)$ if
$u < \overline\theta$, and otherwise the maximal effect $q (\overline\theta - \underline\theta)$.

Source: X. Li, L. Qian, M. L. Bittner and E. R. Dougherty, *A systems biology approach in
therapeutic response study for different dosing regimens: a modeling study of drug effects on
tumor growth using hybrid systems*, Cancer Informatics 11 (2012), 41–60, Eq. (12). -/
noncomputable def thresholdEffect (q θlo θhi u : ℝ) : ℝ :=
  if u < θlo then 0 else if u < θhi then q * (u - θlo) else q * (θhi - θlo)

/-- **Periodic bolus concentration without accumulation.** The drug concentration $u(t)$ when a
bolus every $\tau$ resets it to $\zeta$, after which it is eliminated at rate `lam`
($\lambda_d$): the solution `amount lam 0 ζ` of the one-compartment washout equation
$u' = -\lambda_d u$ with $u(0) = \zeta$, evaluated at $t - \tau \lfloor t / \tau \rfloor$, which for
$\tau > 0$ is the time elapsed since the last multiple of $\tau$. With the convention $x / 0 = 0$,
at $\tau = 0$ it is `amount lam 0 ζ t`.

Source: X. Li, L. Qian, M. L. Bittner and E. R. Dougherty, *A systems biology approach in
therapeutic response study for different dosing regimens: a modeling study of drug effects on
tumor growth using hybrid systems*, Cancer Informatics 11 (2012), 41–60, Eq. (15) and Fig. 1. -/
noncomputable def periodicBolusConcentration (ζ lam τ t : ℝ) : ℝ :=
  amount lam 0 ζ (t - τ * ⌊t / τ⌋)

/-- **Tumor compartment matrix under a frozen drug effect.** The matrix `A` of the linear system
`x' = A x` whose state lists the proliferating cells `x₁` and the transit compartments
`x₂, …, xₙ` as `x 0, …, x (n - 1)`, at proliferation rate `β₁`, transit rate `k₁` and drug
effect `g`: `A 0 0 = β₁ - g`, `A 1 0 = g`, `A i i = -k₁` for `i ≥ 1`, `A (i + 1) i = k₁` for
`i ≥ 1`, and every other entry is `0`.

Source: X. Li, L. Qian, M. L. Bittner and E. R. Dougherty, *A systems biology approach in
therapeutic response study for different dosing regimens: a modeling study of drug effects on
tumor growth using hybrid systems*, Cancer Informatics 11 (2012), 41–60, Eqs. (3)–(7) and the
matrix (43) of Appendix A. -/
noncomputable def tumorMatrix (n : ℕ) (β₁ k₁ g : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then (if (i : ℕ) = 0 then β₁ - g else -k₁)
    else if (i : ℕ) = j + 1 then (if (j : ℕ) = 0 then g else k₁) else 0

/-- **Growth exponent over one cycle of threshold bolus dosing.** The net proliferation rate
$\beta_1 - \gamma(u)$ of the proliferating cells, $\gamma$ = `thresholdEffect q θlo θhi`,
integrated over one dosing cycle of length $\tau$ along the concentration
$\zeta e^{-\lambda_d s}$ at time $s$ after the bolus, with `lam` for $\lambda_d$:
$\Psi = \beta_1 \tau - \int_0^\tau \gamma(\zeta e^{-\lambda_d s})\,ds$, an oriented interval
integral (`∫ s in 0..τ`).

Source: X. Li, L. Qian, M. L. Bittner and E. R. Dougherty, *A systems biology approach in
therapeutic response study for different dosing regimens: a modeling study of drug effects on
tumor growth using hybrid systems*, Cancer Informatics 11 (2012), 41–60, the exponent $\Psi$ of
Eqs. (30) and (39), from the solutions (16), (20), (23), (32) and (34). -/
noncomputable def cycleExponent (β₁ q θlo θhi ζ lam τ : ℝ) : ℝ :=
  β₁ * τ - ∫ s in (0 : ℝ)..τ, thresholdEffect q θlo θhi (ζ * exp (-lam * s))

variable {q θlo θhi : ℝ}

/-! ### The threshold effect -/

-- For `θlo ≤ θhi`, the effect is `q` times the excess over `θlo` of the concentration clamped to
-- `[θlo, θhi]`.
private theorem thresholdEffect_eq_clamp (hθ : θlo ≤ θhi) (u : ℝ) :
    thresholdEffect q θlo θhi u = q * (max θlo (min θhi u) - θlo) := by
  unfold thresholdEffect
  split_ifs with h1 h2
  · rw [min_eq_right (h1.le.trans hθ), max_eq_left h1.le, sub_self, mul_zero]
  · rw [min_eq_right h2.le, max_eq_right (not_lt.mp h1)]
  · rw [min_eq_left (not_lt.mp h2), max_eq_right hθ]

private theorem continuous_thresholdEffect (hθ : θlo ≤ θhi) :
    Continuous (thresholdEffect q θlo θhi) := by
  simp_rw [funext (thresholdEffect_eq_clamp (q := q) hθ)]
  fun_prop

private theorem thresholdEffect_nonneg (hq : 0 ≤ q) (hθ : θlo ≤ θhi) (u : ℝ) :
    0 ≤ thresholdEffect q θlo θhi u := by
  rw [thresholdEffect_eq_clamp hθ]
  exact mul_nonneg hq (sub_nonneg.mpr (le_max_left _ _))

private theorem thresholdEffect_of_le_lo (hθ : θlo ≤ θhi) {u : ℝ} (hu : u ≤ θlo) :
    thresholdEffect q θlo θhi u = 0 := by
  rw [thresholdEffect_eq_clamp hθ, min_eq_right (hu.trans hθ), max_eq_left hu, sub_self,
    mul_zero]

private theorem thresholdEffect_of_mem {u : ℝ} (hlo : θlo ≤ u) (hhi : u ≤ θhi) :
    thresholdEffect q θlo θhi u = q * (u - θlo) := by
  rw [thresholdEffect_eq_clamp (hlo.trans hhi), min_eq_right hhi, max_eq_right hlo]

private theorem thresholdEffect_of_hi_le (hθ : θlo ≤ θhi) {u : ℝ} (hu : θhi ≤ u) :
    thresholdEffect q θlo θhi u = q * (θhi - θlo) := by
  rw [thresholdEffect_eq_clamp hθ, min_eq_left hu, max_eq_right hθ]

/-! ### The dosing profile -/

-- On the `k`-th cycle the concentration is the washout from `ζ` started at `k τ`.
private theorem periodicBolusConcentration_of_mem {ζ lam τ : ℝ} (hτ : 0 < τ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ico (k * τ) ((k + 1) * τ)) :
    periodicBolusConcentration ζ lam τ t = ζ * exp (-lam * (t - k * τ)) := by
  have hfl : ⌊t / τ⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff, le_div_iff₀ hτ, div_lt_iff₀ hτ]
    push_cast
    exact ht
  rw [periodicBolusConcentration, hfl, amount_bolus, Int.cast_natCast, mul_comm τ]

/-! ### The tumor matrix -/

variable {n : ℕ} {β₁ k₁ g : ℝ}

private theorem tumorMatrix_isLowerTriangular : (tumorMatrix n β₁ k₁ g).IsLowerTriangular := by
  intro i j hij
  have hlt : (i : ℕ) < j := OrderDual.toDual_lt_toDual.mp hij
  simp only [tumorMatrix, Matrix.of_apply]
  rw [ite_eq_right (Fin.ne_of_lt hlt), ite_eq_right (by omega)]

private theorem charpoly_tumorMatrix [NeZero n] :
    (tumorMatrix n β₁ k₁ g).charpoly = (X - C (β₁ - g)) * (X + C k₁) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  rw [Matrix.charpoly, Matrix.det_of_isLowerTriangular _ tumorMatrix_isLowerTriangular.charmatrix,
    Fin.prod_univ_succ]
  simp only [Matrix.charmatrix_apply_eq, tumorMatrix, Matrix.of_apply, ite_true, Fin.val_zero,
    Fin.val_succ, Nat.add_one_ne_zero, ite_false, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, Polynomial.C_neg, sub_neg_eq_add]

-- The complex eigenvalues of the tumor matrix are `β₁ - g` and `-k₁`.
private theorem eigenvalue_tumorMatrix [NeZero n] {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((tumorMatrix n β₁ k₁ g).map (algebraMap ℝ ℂ)))
      μ) : μ = ((β₁ - g : ℝ) : ℂ) ∨ μ = ((-k₁ : ℝ) : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, charpoly_tumorMatrix] at hμ
  simp only [Polynomial.IsRoot, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero] at hμ
  rcases hμ with h | h
  · left
    simpa [sub_eq_zero] using h
  · right
    have h' := eq_zero_of_pow_eq_zero h
    rw [add_eq_zero_iff_eq_neg] at h'
    simpa using h'

-- The first row: `(A v) 0 = (β₁ - g) v 0`.
private theorem tumorMatrix_mulVec_zero [NeZero n] (v : Fin n → ℝ) :
    (tumorMatrix n β₁ k₁ g *ᵥ v) 0 = (β₁ - g) * v 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_eq_single 0]
  · simp [tumorMatrix]
  · intro j hj
    simp [tumorMatrix, Ne.symm hj]

-- Row `i + 1`: `(A v) (i + 1) = c v i - k₁ v (i + 1)`, with `c = g` for `i = 0` and `k₁` after.
private theorem tumorMatrix_mulVec_succ (v : Fin n → ℝ) {i : ℕ} (hi : i + 1 < n) :
    (tumorMatrix n β₁ k₁ g *ᵥ v) ⟨i + 1, hi⟩ =
      (if i = 0 then g else k₁) * v ⟨i, by omega⟩ - k₁ * v ⟨i + 1, hi⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_eq_add ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [Fin.ext_iff])]
  · simp [tumorMatrix, Fin.ext_iff]
    ring
  · rintro j ⟨hj1, hj2⟩
    have h1 : (j : ℕ) ≠ i := fun h => hj1 (Fin.ext h)
    have h2 : (j : ℕ) ≠ i + 1 := fun h => hj2 (Fin.ext h)
    simp only [tumorMatrix, Matrix.of_apply]
    rw [ite_eq_right (fun h => h2 (by rw [← h])), ite_eq_right (by omega), zero_mul]

-- The column sums are at most `β₁` in column `0` and `0` after, so for `v ≥ 0` the total rate
-- `∑ⱼ (A v) j` is at most `β₁ v 0`.
private theorem sum_tumorMatrix_mulVec_le [NeZero n] (hg : 0 ≤ g) (hk₁ : 0 ≤ k₁) {v : Fin n → ℝ}
    (hv : 0 ≤ v) : ∑ j, (tumorMatrix n β₁ k₁ g *ᵥ v) j ≤ β₁ * v 0 := by
  have hcol : ∀ l : Fin n, ∑ j, tumorMatrix n β₁ k₁ g j l ≤ if l = 0 then β₁ else 0 := by
    intro l
    have hdiag : tumorMatrix n β₁ k₁ g l l = if (l : ℕ) = 0 then β₁ - g else -k₁ := by
      simp [tumorMatrix]
    by_cases hl : (l : ℕ) + 1 < n
    · have hne : l ≠ ⟨l + 1, hl⟩ := fun h => by
        have := congrArg Fin.val h
        simp at this
      have hsub : tumorMatrix n β₁ k₁ g ⟨l + 1, hl⟩ l = if (l : ℕ) = 0 then g else k₁ := by
        simp [tumorMatrix, Ne.symm hne]
      rw [Fintype.sum_eq_add l ⟨l + 1, hl⟩ hne, hdiag, hsub]
      · by_cases h0 : (l : ℕ) = 0
        · have hl0 : l = 0 := Fin.ext h0
          simp [hl0]
        · have hl0 : l ≠ 0 := fun h => h0 (by rw [h]; rfl)
          simp [h0, hl0]
      · rintro j ⟨hj1, hj2⟩
        have h2 : (j : ℕ) ≠ l + 1 := fun h => hj2 (Fin.ext h)
        simp only [tumorMatrix, Matrix.of_apply]
        rw [ite_eq_right hj1, ite_eq_right h2]
    · rw [Fintype.sum_eq_single l, hdiag]
      · by_cases h0 : (l : ℕ) = 0
        · have hl0 : l = 0 := Fin.ext h0
          simp [hl0, hg]
        · have hl0 : l ≠ 0 := fun h => h0 (by rw [h]; rfl)
          simp [h0, hl0, hk₁]
      · intro j hj
        simp only [tumorMatrix, Matrix.of_apply]
        rw [ite_eq_right hj, ite_eq_right (by omega)]
  calc ∑ j, (tumorMatrix n β₁ k₁ g *ᵥ v) j
      = ∑ l, (∑ j, tumorMatrix n β₁ k₁ g j l) * v l := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ ∑ l : Fin n, (if l = 0 then β₁ else 0) * v l :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hcol l) (hv l)
    _ = β₁ * v 0 := by simp

/-! ### Scalar linear equations -/

-- A continuous solution of `y' = r(t) y` on `(a, b)` satisfies `y b = y a e^{∫ₐᵇ r}`.
private theorem eq_mul_exp_integral {y r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hr : Continuous r)
    (hy : ContinuousOn y (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt y (r t * y t) t) :
    y b = y a * exp (∫ s in a..b, r s) := by
  set R : ℝ → ℝ := fun t => ∫ s in a..t, r s with hR
  have hRd : ∀ t, HasDerivAt R (r t) t := fun t => (hr.integral_hasStrictDerivAt a t).hasDerivAt
  have hRc : Continuous R := continuous_iff_continuousAt.mpr fun t => (hRd t).continuousAt
  set h : ℝ → ℝ := fun t => y t * exp (-R t) with hh
  have hhd : ∀ t ∈ Ioo a b, HasDerivAt h 0 t := by
    intro t ht
    have := (hd t ht).mul (hRd t).neg.exp
    convert this using 1
    ring
  have hhc : ContinuousOn h (Icc a b) := hy.mul (hRc.neg.rexp.continuousOn)
  have hconst : h b = h a := by
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hlt hhc hhd
      rw [eq_comm, div_eq_zero_iff, sub_eq_zero] at hc
      exact hc.resolve_right (sub_ne_zero.mpr hlt.ne')
  have hRa : R a = 0 := intervalIntegral.integral_same
  simp only [hh, hRa, neg_zero, exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

-- With a constant rate: a solution of `y' = r y` for `t > 0`, continuous on `[0, ∞)`, is
-- `y 0 e^{r t}`.
private theorem eq_mul_exp_of_hasDerivAt {y : ℝ → ℝ} {r : ℝ} (hy : ContinuousOn y (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt y (r * y t) t) {t : ℝ} (ht : 0 ≤ t) :
    y t = y 0 * exp (r * t) := by
  have := eq_mul_exp_integral ht continuous_const (hy.mono Icc_subset_Ici_self)
    (fun s hs => hd s hs.1)
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at this

-- A solution of `y' = f - k y` with `f ≥ 0`, continuous on `[0, ∞)`, stays nonnegative.
private theorem nonneg_of_hasDerivAt {y f : ℝ → ℝ} {k : ℝ} (hy : ContinuousOn y (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt y (f t - k * y t) t) (hf : ∀ t, 0 < t → 0 ≤ f t)
    (h0 : 0 ≤ y 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ y t := by
  have hmono : MonotoneOn (fun s => exp (k * s) * y s) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      ((Continuous.continuousOn (by fun_prop)).mul hy) (f' := fun s => exp (k * s) * f s)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Ici] at hs ⊢
      have h1 : HasDerivAt (fun s => exp (k * s)) (exp (k * s) * k) s := by
        simpa using ((hasDerivAt_id s).const_mul k).exp
      have := h1.mul (hd s hs)
      refine (this.congr_deriv ?_).hasDerivWithinAt
      ring
    · rw [interior_Ici] at hs
      exact mul_nonneg (exp_pos _).le (hf s hs)
  have := hmono self_mem_Ici ht ht
  simp only [mul_zero, exp_zero, one_mul] at this
  exact nonneg_of_mul_nonneg_right (h0.trans this) (exp_pos _)

/-! ### The frozen-effect system -/

-- For `g > β₁` every complex eigenvalue has negative real part, so every solution tends to `0`.
private theorem tendsto_zero_of_lt [NeZero n] (hg : β₁ < g) (hk₁ : 0 < k₁)
    {x : ℝ → Fin n → ℝ} (hx : ∀ t, 0 < t → HasDerivAt x (tumorMatrix n β₁ k₁ g *ᵥ x t) t) :
    Tendsto x atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (MathlibExt.Analysis.LinearStabilityWanted.Analysis.ODE.linear_ode_asymptotic_stability n _
      (fun μ hμ => ?_) x hx)
  rcases eigenvalue_tumorMatrix hμ with rfl | rfl
  · simpa using hg
  · simpa using hk₁

-- For `0 ≤ g < β₁` and a nonnegative start, `x₁` grows as `x₁(0) e^{(β₁ - g) t}`, every
-- compartment stays nonnegative, and the total lies between `x₁(0) e^{(β₁ - g) t}` and its
-- initial value plus `β₁ / (β₁ - g)` times the growth of `x₁`.
private theorem growth_of_lt [NeZero n] (hg0 : 0 ≤ g) (hg : g < β₁) (hk₁ : 0 < k₁)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Ici 0))
    (hx : ∀ t, 0 < t → HasDerivAt x (tumorMatrix n β₁ k₁ g *ᵥ x t) t) (h0 : 0 ≤ x 0) {t : ℝ}
    (ht : 0 ≤ t) :
    x t 0 = x 0 0 * exp ((β₁ - g) * t) ∧ 0 ≤ x t ∧
      x 0 0 * exp ((β₁ - g) * t) ≤ ∑ j, x t j ∧
      ∑ j, x t j ≤ ∑ j, x 0 j + β₁ / (β₁ - g) * x 0 0 * (exp ((β₁ - g) * t) - 1) := by
  have hcj : ∀ j, ContinuousOn (fun s => x s j) (Ici 0) := fun j =>
    (continuous_apply j).comp_continuousOn hc
  have hxj : ∀ j, ∀ s, 0 < s →
      HasDerivAt (fun s => x s j) ((tumorMatrix n β₁ k₁ g *ᵥ x s) j) s :=
    fun j s hs => hasDerivAt_pi.mp (hx s hs) j
  have hx0 : ∀ s, 0 ≤ s → x s 0 = x 0 0 * exp ((β₁ - g) * s) := fun s hs =>
    eq_mul_exp_of_hasDerivAt (hcj 0)
      (fun s' hs' => by simpa [tumorMatrix_mulVec_zero] using hxj 0 s' hs') hs
  have hnn : ∀ i (hi : i < n), ∀ s, 0 ≤ s → 0 ≤ x s ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi s hs
      have h00 : (⟨0, hi⟩ : Fin n) = 0 := rfl
      rw [h00, hx0 s hs]
      exact mul_nonneg (h0 0) (exp_pos _).le
    | succ i ih =>
      intro hi s hs
      refine nonneg_of_hasDerivAt (hcj _) (k := k₁)
        (f := fun s => (if i = 0 then g else k₁) * x s ⟨i, by omega⟩)
        (fun s' hs' => by simpa [tumorMatrix_mulVec_succ] using hxj ⟨i + 1, hi⟩ s' hs')
        (fun s' hs' => ?_) (h0 _) hs
      exact mul_nonneg (by split_ifs <;> linarith) (ih (by omega) s' hs'.le)
  have hnnt : ∀ s, 0 ≤ s → 0 ≤ x s := fun s hs j => hnn j j.2 s hs
  refine ⟨hx0 t ht, hnnt t ht, ?_, ?_⟩
  · rw [← hx0 t ht]
    exact Finset.single_le_sum (fun j _ => hnnt t ht j) (Finset.mem_univ 0)
  · have hr : 0 < β₁ - g := sub_pos.mpr hg
    have hanti : AntitoneOn (fun s => ∑ j, x s j - β₁ / (β₁ - g) * x s 0) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        ((continuousOn_finsetSum _ fun j _ => hcj j).sub (continuousOn_const.mul (hcj 0)))
        (f' := fun s => ∑ j, (tumorMatrix n β₁ k₁ g *ᵥ x s) j -
          β₁ / (β₁ - g) * ((β₁ - g) * x s 0))
        (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Ici] at hs ⊢
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hxj j s hs)
        have h0' := (hxj 0 s hs).const_mul (β₁ / (β₁ - g))
        rw [tumorMatrix_mulVec_zero] at h0'
        exact (hsum.sub h0').hasDerivWithinAt
      · rw [interior_Ici] at hs
        have hle := sum_tumorMatrix_mulVec_le (β₁ := β₁) hg0 hk₁.le (hnnt s hs.le)
        have hc' : β₁ / (β₁ - g) * ((β₁ - g) * x s 0) = β₁ * x s 0 := by
          field_simp
        linarith
    have hmono := hanti self_mem_Ici ht ht
    simp only at hmono
    rw [hx0 t ht] at hmono
    calc ∑ j, x t j ≤ ∑ j, x 0 j - β₁ / (β₁ - g) * x 0 0 +
          β₁ / (β₁ - g) * (x 0 0 * exp ((β₁ - g) * t)) := by linarith
      _ = _ := by ring

/-! ### The per-cycle exponent -/

variable {ζ lam τ : ℝ}

-- On the `k`-th cycle, `x₁((k + 1) τ) = x₁(k τ) e^Ψ`.
private theorem cycle_solution (hθ : θlo ≤ θhi) (hτ : 0 < τ) (k : ℕ) {x₁ : ℝ → ℝ}
    (hc : ContinuousOn x₁ (Icc (k * τ) ((k + 1) * τ)))
    (hd : ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), HasDerivAt x₁
      (β₁ * x₁ t - thresholdEffect q θlo θhi (periodicBolusConcentration ζ lam τ t) * x₁ t) t) :
    x₁ ((k + 1) * τ) = x₁ (k * τ) * exp (cycleExponent β₁ q θlo θhi ζ lam τ) := by
  set r : ℝ → ℝ := fun t => β₁ - thresholdEffect q θlo θhi (ζ * exp (-lam * (t - k * τ)))
    with hr_def
  have hr : Continuous r :=
    continuous_const.sub ((continuous_thresholdEffect hθ).comp (by fun_prop))
  have hab : (k : ℝ) * τ ≤ (k + 1) * τ := by nlinarith
  have hd' : ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), HasDerivAt x₁ (r t * x₁ t) t := by
    intro t ht
    have := hd t ht
    rw [periodicBolusConcentration_of_mem hτ k ⟨ht.1.le, ht.2⟩] at this
    convert this using 1
    simp only [hr_def]
    ring
  rw [eq_mul_exp_integral hab hr hc hd']
  congr 2
  have hshift : ∫ s in (k * τ)..((k + 1) * τ), r s = ∫ s in (0 : ℝ)..τ, r (s + k * τ) := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  have hint : IntervalIntegrable (fun s => thresholdEffect q θlo θhi (ζ * exp (-lam * s)))
      MeasureTheory.volume 0 τ :=
    ((continuous_thresholdEffect hθ).comp (by fun_prop : Continuous fun s => ζ * exp (-lam * s)))
      |>.intervalIntegrable _ _
  rw [hshift, cycleExponent]
  simp only [hr_def, add_sub_cancel_right]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, mul_comm τ]

-- The concentration falls to `θ` at `log (ζ / θ) / lam`.
private theorem conc_at_crossing {θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) (hlam : 0 < lam) :
    ζ * exp (-lam * (log (ζ / θ) / lam)) = θ := by
  rw [show -lam * (log (ζ / θ) / lam) = -log (ζ / θ) by field_simp, exp_neg,
    exp_log (div_pos hζ hθ)]
  field_simp

private theorem le_conc {θ s : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) (hlam : 0 < lam)
    (hs : s ≤ log (ζ / θ) / lam) : θ ≤ ζ * exp (-lam * s) := by
  calc θ = ζ * exp (-lam * (log (ζ / θ) / lam)) := (conc_at_crossing hζ hθ hlam).symm
    _ ≤ ζ * exp (-lam * s) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hζ.le

private theorem conc_le {θ s : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) (hlam : 0 < lam)
    (hs : log (ζ / θ) / lam ≤ s) : ζ * exp (-lam * s) ≤ θ := by
  calc ζ * exp (-lam * s) ≤ ζ * exp (-lam * (log (ζ / θ) / lam)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hζ.le
    _ = θ := conc_at_crossing hζ hθ hlam

private theorem conc_le_self {s : ℝ} (hζ : 0 ≤ ζ) (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    ζ * exp (-lam * s) ≤ ζ :=
  mul_le_of_le_one_right hζ (exp_le_one_iff.mpr (by nlinarith))

-- `log (ζ / θ) / lam ≤ τ` says that the concentration has fallen to `θ` by the end of the cycle.
private theorem crossing_le_iff {θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) (hlam : 0 < lam) :
    log (ζ / θ) / lam ≤ τ ↔ ζ * exp (-lam * τ) ≤ θ := by
  rw [div_le_iff₀ hlam, log_le_iff_le_exp (div_pos hζ hθ), div_le_iff₀ hθ,
    show -lam * τ = -(τ * lam) by ring, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
    mul_comm θ]

-- `∫ₐᵇ q (ζ e^{-lam s} - θ) ds` by its antiderivative.
private theorem integral_linear_phase (hlam : lam ≠ 0) (θ a b : ℝ) :
    ∫ s in a..b, q * (ζ * exp (-lam * s) - θ) =
      q * ((ζ * exp (-lam * a) - ζ * exp (-lam * b)) / lam - θ * (b - a)) := by
  have hd : ∀ s, HasDerivAt (fun s => q * (-(ζ / lam) * exp (-lam * s) - θ * s))
      (q * (ζ * exp (-lam * s) - θ)) s := by
    intro s
    have h1 : HasDerivAt (fun s => exp (-lam * s)) (exp (-lam * s) * (-lam)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-lam)).exp
    have h2 : HasDerivAt (fun s => q * (-(ζ / lam) * exp (-lam * s) - θ * s))
        (q * (-(ζ / lam) * (exp (-lam * s) * (-lam)) - θ * 1)) s :=
      ((h1.const_mul (-(ζ / lam))).sub ((hasDerivAt_id' s).const_mul θ)).const_mul q
    refine h2.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  field_simp
  ring

-- The integral of the effect over a cycle for `θlo < ζ ≤ θhi`.
private theorem integral_effect_mid (hθlo : 0 < θlo) (hθ : θlo < θhi) (hlam : 0 < lam)
    (hζlo : θlo < ζ) (hζhi : ζ ≤ θhi) (hT : log (ζ / θlo) / lam ≤ τ) :
    ∫ s in (0 : ℝ)..τ, thresholdEffect q θlo θhi (ζ * exp (-lam * s)) =
      q / lam * (ζ - θlo - θlo * log (ζ / θlo)) := by
  have hζ : 0 < ζ := hθlo.trans hζlo
  have hT0 : 0 ≤ log (ζ / θlo) / lam :=
    div_nonneg (log_nonneg ((one_le_div hθlo).mpr hζlo.le)) hlam.le
  have hcont : Continuous fun s => thresholdEffect q θlo θhi (ζ * exp (-lam * s)) :=
    (continuous_thresholdEffect hθ.le).comp (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (log (ζ / θlo) / lam))
    (hcont.intervalIntegrable (log (ζ / θlo) / lam) τ)]
  have h1 : ∫ s in (0 : ℝ)..log (ζ / θlo) / lam, thresholdEffect q θlo θhi (ζ * exp (-lam * s)) =
      ∫ s in (0 : ℝ)..log (ζ / θlo) / lam, q * (ζ * exp (-lam * s) - θlo) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT0] at hs
    exact thresholdEffect_of_mem (le_conc hζ hθlo hlam hs.2)
      ((conc_le_self hζ.le hlam.le hs.1).trans hζhi)
  have h2 : ∫ s in log (ζ / θlo) / lam..τ, thresholdEffect q θlo θhi (ζ * exp (-lam * s)) =
      0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
    · simp
    rw [uIcc_of_le hT] at hs
    exact thresholdEffect_of_le_lo hθ.le (conc_le hζ hθlo hlam hs.1)
  rw [h1, h2, add_zero, integral_linear_phase hlam.ne', conc_at_crossing hζ hθlo hlam]
  simp only [mul_zero, exp_zero, mul_one, sub_zero]
  field_simp

-- The integral of the effect over a cycle for `ζ > θhi`, with the saturated phase.
private theorem integral_effect_high (hθlo : 0 < θlo) (hθ : θlo < θhi) (hlam : 0 < lam)
    (hζhi : θhi < ζ) (hT : log (ζ / θlo) / lam ≤ τ) :
    ∫ s in (0 : ℝ)..τ, thresholdEffect q θlo θhi (ζ * exp (-lam * s)) =
      q / lam * ((1 + log ζ) * (θhi - θlo) - θhi * log θhi + θlo * log θlo) := by
  have hθhi : 0 < θhi := hθlo.trans hθ
  have hζ : 0 < ζ := hθhi.trans hζhi
  have hT₁0 : 0 ≤ log (ζ / θhi) / lam :=
    div_nonneg (log_nonneg ((one_le_div hθhi).mpr hζhi.le)) hlam.le
  have hT₁T : log (ζ / θhi) / lam ≤ log (ζ / θlo) / lam :=
    div_le_div_of_nonneg_right (log_le_log (div_pos hζ hθhi)
      (div_le_div_of_nonneg_left hζ.le hθlo hθ.le)) hlam.le
  have hcont : Continuous fun s => thresholdEffect q θlo θhi (ζ * exp (-lam * s)) :=
    (continuous_thresholdEffect hθ.le).comp (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (log (ζ / θlo) / lam))
      (hcont.intervalIntegrable (log (ζ / θlo) / lam) τ),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (log (ζ / θhi) / lam))
      (hcont.intervalIntegrable (log (ζ / θhi) / lam) (log (ζ / θlo) / lam))]
  have h1 : ∫ s in (0 : ℝ)..log (ζ / θhi) / lam, thresholdEffect q θlo θhi (ζ * exp (-lam * s)) =
      ∫ s in (0 : ℝ)..log (ζ / θhi) / lam, q * (θhi - θlo) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT₁0] at hs
    exact thresholdEffect_of_hi_le hθ.le (le_conc hζ hθhi hlam hs.2)
  have h2 : ∫ s in log (ζ / θhi) / lam..log (ζ / θlo) / lam,
      thresholdEffect q θlo θhi (ζ * exp (-lam * s)) =
      ∫ s in log (ζ / θhi) / lam..log (ζ / θlo) / lam, q * (ζ * exp (-lam * s) - θlo) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT₁T] at hs
    exact thresholdEffect_of_mem (le_conc hζ hθlo hlam hs.2) (conc_le hζ hθhi hlam hs.1)
  have h3 : ∫ s in log (ζ / θlo) / lam..τ, thresholdEffect q θlo θhi (ζ * exp (-lam * s)) =
      0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
    · simp
    rw [uIcc_of_le hT] at hs
    exact thresholdEffect_of_le_lo hθ.le (conc_le hζ hθlo hlam hs.1)
  rw [h1, h2, h3, add_zero, integral_linear_phase hlam.ne', conc_at_crossing hζ hθlo hlam,
    conc_at_crossing hζ hθhi hlam, intervalIntegral.integral_const, smul_eq_mul,
    log_div hζ.ne' hθhi.ne', log_div hζ.ne' hθlo.ne']
  field_simp
  ring

/-! ### The page's statement -/

/-- **Per-cycle tumor growth exponent under periodic bolus dosing.** Let $k_1 > 0$, $q > 0$,
$0 < \underline\theta < \overline\theta$ (`θlo`, `θhi`), $\zeta > 0$, $\lambda_d > 0$ (`lam`)
and $\tau > 0$, let $\beta_1$ be real, and let $\gamma$ = `thresholdEffect q θlo θhi` be the
threshold effect. Then:

1. a bolus every $\tau$ gives, for every $k \in \mathbb N$ and
   $k\tau \le t < (k + 1)\tau$, the concentration
   `periodicBolusConcentration ζ lam τ t` $= \zeta e^{-\lambda_d (t - k\tau)}$;
2. (Theorem 1) for every $n \ge 1$ and every frozen concentration $u$, the matrix
   $A$ = `tumorMatrix n β₁ k₁ (γ u)` of $x' = A x$, whose state lists $x_1, \dots, x_n$ as
   `x 0, …, x (n - 1)`, is lower triangular, with characteristic
   polynomial $(X - (\beta_1 - \gamma(u)))(X + k_1)^{n - 1}$, so its eigenvalues are
   $\beta_1 - \gamma(u)$ and $-k_1$ repeated $n - 1$ times. If $\gamma(u) > \beta_1$, every
   $x : \mathbb R \to \mathbb R^n$ with $x'(t) = A x(t)$ at every $t > 0$ tends to $0$: all
   compartments decay. If $\gamma(u) < \beta_1$, every such $x$ that is continuous on
   $[0, \infty)$ with $x(0) \ge 0$ (componentwise) satisfies, for $t \ge 0$, with
   $r = \beta_1 - \gamma(u)$: $x_1(t) = x_1(0) e^{r t}$, $x(t) \ge 0$, and
   $x_1(0) e^{r t} \le \sum_j x_j(t) \le \sum_j x_j(0) + \frac{\beta_1}{r} x_1(0) (e^{r t} - 1)$,
   so for $x_1(0) > 0$ the whole tumor grows exponentially at rate $r$;
3. for every $k \in \mathbb N$ and every $x_1$ continuous on $[k\tau, (k + 1)\tau]$ with
   $x_1'(t) = \beta_1 x_1(t) - \gamma(u(t)) x_1(t)$, $u$ = `periodicBolusConcentration ζ lam τ`,
   at every $t \in (k\tau, (k + 1)\tau)$: $x_1((k + 1)\tau) = x_1(k\tau) e^{\Psi}$ with
   $\Psi$ = `cycleExponent β₁ q θlo θhi ζ lam τ`, and if $x_1(k\tau) > 0$ then
   $x_1((k + 1)\tau) < x_1(k\tau)$ if and only if $\Psi < 0$;
4. $\ln(\zeta / \underline\theta) / \lambda_d \le \tau$ if and only if
   $\zeta e^{-\lambda_d \tau} \le \underline\theta$: the concentration has fallen to
   $\underline\theta$ by the end of the cycle;
5. if $\underline\theta < \zeta \le \overline\theta$ and
   $\ln(\zeta / \underline\theta) / \lambda_d \le \tau$, then
   $\Psi = \beta_1 \tau + \frac{q}{\lambda_d}\big(\zeta \ln \zeta - \underline\theta \ln
   \underline\theta - (1 + \ln \zeta)(\zeta - \underline\theta)\big) = \beta_1 \tau -
   \frac{q}{\lambda_d}\big(\zeta - \underline\theta - \underline\theta \ln(\zeta /
   \underline\theta)\big)$;
6. if $\zeta > \overline\theta$ and $\ln(\zeta / \underline\theta) / \lambda_d \le \tau$, then
   $\Psi = \beta_1 \tau + \frac{q}{\lambda_d}\big(\overline\theta \ln \overline\theta -
   \underline\theta \ln \underline\theta - (1 + \ln \zeta)(\overline\theta -
   \underline\theta)\big)$.

Source: X. Li, L. Qian, M. L. Bittner and E. R. Dougherty, *A systems biology approach in
therapeutic response study for different dosing regimens: a modeling study of drug effects on
tumor growth using hybrid systems*, Cancer Informatics 11 (2012), 41–60, Eqs. (12)–(15), the
expressions (30)–(31) and (39)–(40) for $\Psi$, and Theorem 1 of Appendix A. -/
theorem per_cycle_tumor_growth_exponent {β₁ k₁ q θlo θhi ζ lam τ : ℝ} (hk₁ : 0 < k₁)
    (hq : 0 < q) (hθlo : 0 < θlo) (hθ : θlo < θhi) (hζ : 0 < ζ) (hlam : 0 < lam)
    (hτ : 0 < τ) :
    (∀ (k : ℕ), ∀ t ∈ Ico (k * τ) ((k + 1) * τ),
      periodicBolusConcentration ζ lam τ t = ζ * exp (-lam * (t - k * τ))) ∧
    (∀ (n : ℕ) [NeZero n] (u : ℝ),
      (tumorMatrix n β₁ k₁ (thresholdEffect q θlo θhi u)).IsLowerTriangular ∧
      (tumorMatrix n β₁ k₁ (thresholdEffect q θlo θhi u)).charpoly =
        (X - C (β₁ - thresholdEffect q θlo θhi u)) * (X + C k₁) ^ (n - 1) ∧
      (β₁ < thresholdEffect q θlo θhi u → ∀ x : ℝ → Fin n → ℝ,
        (∀ t, 0 < t →
          HasDerivAt x (tumorMatrix n β₁ k₁ (thresholdEffect q θlo θhi u) *ᵥ x t) t) →
        Tendsto x atTop (𝓝 0)) ∧
      (thresholdEffect q θlo θhi u < β₁ → ∀ x : ℝ → Fin n → ℝ, ContinuousOn x (Ici 0) →
        (∀ t, 0 < t →
          HasDerivAt x (tumorMatrix n β₁ k₁ (thresholdEffect q θlo θhi u) *ᵥ x t) t) →
        0 ≤ x 0 → ∀ t, 0 ≤ t →
          x t 0 = x 0 0 * exp ((β₁ - thresholdEffect q θlo θhi u) * t) ∧ 0 ≤ x t ∧
          x 0 0 * exp ((β₁ - thresholdEffect q θlo θhi u) * t) ≤ ∑ j, x t j ∧
          ∑ j, x t j ≤ ∑ j, x 0 j + β₁ / (β₁ - thresholdEffect q θlo θhi u) * x 0 0 *
            (exp ((β₁ - thresholdEffect q θlo θhi u) * t) - 1))) ∧
    (∀ (k : ℕ) (x₁ : ℝ → ℝ), ContinuousOn x₁ (Icc (k * τ) ((k + 1) * τ)) →
      (∀ t ∈ Ioo (k * τ) ((k + 1) * τ), HasDerivAt x₁
        (β₁ * x₁ t - thresholdEffect q θlo θhi (periodicBolusConcentration ζ lam τ t) * x₁ t) t) →
      x₁ ((k + 1) * τ) = x₁ (k * τ) * exp (cycleExponent β₁ q θlo θhi ζ lam τ) ∧
      (0 < x₁ (k * τ) →
        (x₁ ((k + 1) * τ) < x₁ (k * τ) ↔ cycleExponent β₁ q θlo θhi ζ lam τ < 0))) ∧
    (log (ζ / θlo) / lam ≤ τ ↔ ζ * exp (-lam * τ) ≤ θlo) ∧
    (θlo < ζ → ζ ≤ θhi → log (ζ / θlo) / lam ≤ τ →
      cycleExponent β₁ q θlo θhi ζ lam τ =
          β₁ * τ + q / lam * (ζ * log ζ - θlo * log θlo - (1 + log ζ) * (ζ - θlo)) ∧
        cycleExponent β₁ q θlo θhi ζ lam τ =
          β₁ * τ - q / lam * (ζ - θlo - θlo * log (ζ / θlo))) ∧
    (θhi < ζ → log (ζ / θlo) / lam ≤ τ →
      cycleExponent β₁ q θlo θhi ζ lam τ =
        β₁ * τ + q / lam * (θhi * log θhi - θlo * log θlo - (1 + log ζ) * (θhi - θlo))) := by
  refine ⟨fun k t ht => periodicBolusConcentration_of_mem hτ k ht, fun n _ u =>
    ⟨tumorMatrix_isLowerTriangular, charpoly_tumorMatrix,
      fun hlt x hx => tendsto_zero_of_lt hlt hk₁ hx,
      fun hlt x hc hx h0 t ht =>
        growth_of_lt (thresholdEffect_nonneg hq.le hθ.le u) hlt hk₁ hc hx h0 ht⟩,
    fun k x₁ hc hd => ?_, crossing_le_iff hζ hθlo hlam, fun hlo hhi hT => ?_,
    fun hhi hT => ?_⟩
  · have key := cycle_solution hθ.le hτ k hc hd
    refine ⟨key, fun hpos => ?_⟩
    rw [key, mul_lt_iff_lt_one_right hpos, exp_lt_one_iff]
  · rw [cycleExponent, integral_effect_mid hθlo hθ hlam hlo hhi hT, log_div hζ.ne' hθlo.ne']
    constructor <;> ring
  · rw [cycleExponent, integral_effect_high hθlo hθ hlam hhi hT]
    ring

end Domains.Biology.Biophysics.ThresholdBolusDosing
