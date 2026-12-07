/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statistics on partially observed panels

A column mean or rank uses its own sample panel. Only covariance products use the joint panel.
Consequently the available correlation is not necessarily pairwise-complete Pearson correlation.
The confidence bound reduces errors of these normalized entries to standardized covariance tails.

Reference: Lin, Eggesbø and Peddada, Nature Communications 13 (2022), 4946, Methods,
https://doi.org/10.1038/s41467-022-32243-x (available-case estimator and rank version).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.AvailableCases

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {I J Ω : Type*}

/-- For observations `x` and a panel `t`, the centered value at `i` is
`x i − (∑ k ∈ t, x k) / #t`. It is `x i` for the empty panel (the empty average is zero).
Membership of `i` in `t` is not required by the formula. -/
noncomputable def centered (t : Finset I) (x : I → ℝ) (i : I) : ℝ := x i - t.expect x

/-- Given observation sets `t j`, let `μ_j = (∑ i ∈ t j, z i j) / #(t j)` and
`t_lm = t l ∩ t m`. The available covariance is `∑_{i ∈ t_lm} (z i l − μ_l)(z i m − μ_m)`
divided by `#t_lm`. Thus only the products use the joint panel. An empty joint panel gives
zero, not a measured covariance. The diagonal is a marginal variance with divisor `#(t l)`. -/
noncomputable def availableCovariance [DecidableEq I] (t : J → Finset I) (z : I → J → ℝ)
    (l m : J) : ℝ :=
  (t l ∩ t m).expect fun i ↦ centered (t l) (z · l) i * centered (t m) (z · m) i

/-- For available covariances `C_lm` (joint products centered with marginal means),
the normalized entry is `C_lm / √(C_ll C_mm)`. Interpret it statistically only for a nonempty
joint panel and positive marginal variances `C_ll,C_mm`. An empty joint panel or a zero
marginal variance gives zero by the finite-average and division conventions. This need not be
the ordinary Pearson correlation restricted to the joint panel. -/
noncomputable def availableCorrelation [DecidableEq I] (t : J → Finset I) (z : I → J → ℝ)
    (l m : J) : ℝ :=
  availableCovariance t z l m / √(availableCovariance t z l l * availableCovariance t z m m)

/-- The average rank of `z i` in a finite panel `t`, counting from one, is
`#{k ∈ t | z k < z i} + (#{k ∈ t | z k = z i} + 1)/2`. Ties receive the midpoint of their
occupied ranks. An observed rank requires `i ∈ t`; for `t = ∅` the formula gives `1/2`, not
an observed rank. -/
noncomputable def midrank (t : Finset I) (z : I → ℝ) (i : I) : ℝ :=
  ((t.filter (fun k ↦ z k < z i)).card : ℝ) + (((t.filter (fun k ↦ z k = z i)).card : ℝ) + 1) / 2

/-- If the marginal available variance `C_ll` is strictly positive, the diagonal
entry is `C_ll / √(C_ll C_ll) = 1`. A zero marginal variance has totalized entry zero. -/
theorem availableCorrelation_self [DecidableEq I] (t : J → Finset I) (z : I → J → ℝ) (l : J)
    (h : 0 < availableCovariance t z l l) : availableCorrelation t z l l = 1 := by
  rw [availableCorrelation, Real.sqrt_mul_self h.le, div_self h.ne']

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For `n` independent measurable events `H_i` in a probability space, if
`δ < (∑ i, P(H_i))/n`, then `P(⋂ i, H_iᶜ) ≤ exp(−nδ)`. This bounds the probability of an
empty observed support, not a sample covariance error. At `n = 0` both sides equal one. -/
theorem probReal_iInter_compl_le_exp {n : ℕ} (hit : Fin n → Set Ω) {δ : ℝ}
    (hδ : δ < (∑ i, P.real (hit i)) / n) (hmeas : ∀ i, MeasurableSet (hit i))
    (hind : iIndepSet hit P) :
    P.real (⋂ i, (hit i)ᶜ) ≤ Real.exp (-(n * δ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsum : δ * n < ∑ i, P.real (hit i) := (lt_div_iff₀ (by exact_mod_cast hn)).mp hδ
  have heq := ((iIndepSet_iff_iIndep _ _).mp hind).meas_iInter
    (fun i ↦ (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (hit i))).compl)
  have hprod : P.real (⋂ i, (hit i)ᶜ) = ∏ i, (1 - P.real (hit i)) := by
    calc P.real (⋂ i, (hit i)ᶜ) = ∏ i, P.real ((hit i)ᶜ) := by
           simpa only [Measure.real, ENNReal.toReal_prod] using congrArg ENNReal.toReal heq
         _ = _ := Finset.prod_congr rfl fun i _ ↦ probReal_compl_eq_one_sub (hmeas i)
  rw [hprod]
  calc ∏ i, (1 - P.real (hit i)) ≤ ∏ i, Real.exp (-P.real (hit i)) := by
          apply Finset.prod_le_prod₀
          · intro i _; exact sub_nonneg.mpr (by simp)
          · intro i _; linarith [Real.add_one_le_exp (-P.real (hit i))]
    _ = Real.exp (-(∑ i, P.real (hit i))) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- For a finite panel `p` of square-integrable variables with `Var(Y_j) ≤ K` on `p`,
the variance of their arithmetic mean is at most `K/#p` plus the signed off-diagonal term
`(∑_{j,k ∈ p, j ≠ k} Cov(Y_j,Y_k)) / (#p)²`. The sum uses ordered pairs. For an empty panel,
the totalized mean and both sides are zero. No stationarity or independence is required. -/
theorem variance_finset_expect_le [DecidableEq J] (p : Finset J)
    (Y : J → Ω → ℝ) (hY : ∀ j ∈ p, MemLp (Y j) 2 P) (K : ℝ)
    (hdiag : ∀ j ∈ p, Var[Y j; P] ≤ K) :
    Var[fun ω ↦ p.expect (fun j ↦ Y j ω); P] ≤ K / p.card +
      (∑ j ∈ p, ∑ k ∈ p.erase j, cov[Y j, Y k; P]) / (p.card : ℝ) ^ 2 := by
  rcases p.eq_empty_or_nonempty with rfl | hp
  · simp only [expect_empty, card_empty, Nat.cast_zero, div_zero, zero_pow two_ne_zero, add_zero]
    exact (variance_zero P).le
  have hn : (0 : ℝ) < p.card := by exact_mod_cast hp.card_pos
  have hrow j (hj : j ∈ p) : ∑ k ∈ p, cov[Y j, Y k; P] =
      Var[Y j; P] + ∑ k ∈ p.erase j, cov[Y j, Y k; P] := by
    rw [← covariance_self (hY j hj).aemeasurable]
    exact (Finset.add_sum_erase p (fun k ↦ cov[Y j, Y k; P]) hj).symm
  have hsum := Finset.sum_le_sum hdiag
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  simp only [expect_eq_sum_div_card, div_eq_inv_mul, variance_const_mul,
    variance_fun_sum' hY, Finset.sum_congr rfl hrow, sum_add_distrib, inv_pow]
  field_simp
  nlinarith

private theorem normalize_error {a b c x y ρ t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (hρ : |ρ| ≤ 1)
    (ha : |a / x - 1| ≤ t) (hb : |b / y - 1| ≤ t) (hc : |c / √(x * y) - ρ| ≤ t) :
    |c / √(a * b) - ρ| ≤ 4 * t := by
  let q := √((a / x) * (b / y))
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have ha' : 1 - t ≤ a / x := by linarith
  have hb' : 1 - t ≤ b / y := by linarith
  have hl : 0 ≤ 1 - t := by linarith
  have hq : 1 - t ≤ q := by
    rw [← Real.sqrt_mul_self hl]; exact Real.sqrt_le_sqrt (mul_le_mul ha' hb' hl (hl.trans ha'))
  have hq' : q ≤ 1 + t := by
    rw [← Real.sqrt_mul_self (show 0 ≤ 1 + t by linarith)]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith : a / x ≤ 1 + t) (by linarith : b / y ≤ 1 + t)
      (hl.trans hb') (by linarith))
  have hqpos : 0 < q := by linarith
  have hqerr : |1 - q| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcancel : (a / x * (b / y)) * (x * y) = a * b := by field_simp
  have hroot : √(a * b) = q * √(x * y) := by
    rw [← hcancel, Real.sqrt_mul (mul_nonneg (hl.trans ha') (hl.trans hb'))]
  have hr : c / √(a * b) - ρ = ((c / √(x * y) - ρ) + ρ * (1 - q)) / q := by
    rw [hroot]; field_simp [hqpos.ne', (Real.sqrt_pos.mpr (mul_pos hx hy)).ne']; ring
  rw [hr, abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
  calc |c / √(x * y) - ρ + ρ * (1 - q)| ≤ |c / √(x * y) - ρ| + |ρ| * |1 - q| := by
          rw [← abs_mul]; exact abs_add_le ..
    _ ≤ t + 1 * t := add_le_add hc (mul_le_mul hρ hqerr (abs_nonneg _) zero_le_one)
    _ ≤ 4 * t * q := by nlinarith [mul_nonneg ht (show 0 ≤ q - 1 / 2 by linarith)]

/-- Let `C` have positive diagonal and `|ρ_lm| ≤ 1` for each standardized entry
`ρ_lm = C_lm / √(C_ll C_mm)`. Let `Ĉ` denote available covariances of the given observations
and `r` their available correlations. If at `0 ≤ t ≤ 1/2` every entry (including the diagonal)
satisfies `P(|(Ĉ_lm−C_lm)/√(C_ll C_mm)| > t) ≤ 2 exp(−c n t²)`, then
`P(∃ l,m, |r_lm−ρ_lm| > 4t) ≤ 2d² exp(−c n t²)`. Supports and observations may be random.
The entrywise covariance tails are hypotheses; no independence of the entry errors is needed. -/
theorem correlation_max_tail {n d : ℕ} (present : Ω → Fin d → Finset (Fin n))
    (z : Ω → Fin n → Fin d → ℝ) (C : Fin d → Fin d → ℝ) (hdiag : ∀ j, 0 < C j j)
    (hρ : ∀ l m, |C l m / √(C l l * C m m)| ≤ 1) (c t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    (htail : ∀ l m, P.real {ω | t < |(availableCovariance (present ω) (z ω) l m - C l m) /
        √(C l l * C m m)|} ≤ 2 * Real.exp (-c * n * t ^ 2)) :
    P.real {ω | ∃ l m, 4 * t < |availableCorrelation (present ω) (z ω) l m -
        C l m / √(C l l * C m m)|} ≤ 2 * d^2 * Real.exp (-c * n * t ^ 2) := by
  let bad := fun (p : Fin d × Fin d) ↦ {ω | t <
    |(availableCovariance (present ω) (z ω) p.1 p.2 - C p.1 p.2) / √(C p.1 p.1 * C p.2 p.2)|}
  have hsub : {ω | ∃ l m, 4 * t < |availableCorrelation (present ω) (z ω) l m -
      C l m / √(C l l * C m m)|} ⊆ ⋃ p, bad p := by
    rintro ω ⟨l, m, h⟩
    by_contra hnot
    have good (j k : Fin d) : |availableCovariance (present ω) (z ω) j k / √(C j j * C k k) -
        C j k / √(C j j * C k k)| ≤ t := by
      rw [← sub_div]; exact le_of_not_gt fun hh ↦ hnot (Set.mem_iUnion.mpr ⟨(j, k), hh⟩)
    have diag (j : Fin d) : |availableCovariance (present ω) (z ω) j j / C j j - 1| ≤ t := by
      simpa [Real.sqrt_mul_self (hdiag j).le, (hdiag j).ne'] using good j j
    exact h.not_ge (normalize_error (hdiag l) (hdiag m) ht ht' (hρ l m)
      (diag l) (diag m) (good l m))
  calc _ ≤ P.real (⋃ p, bad p) := measureReal_mono hsub
    _ ≤ ∑ p, P.real (bad p) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _p : Fin d × Fin d, 2 * Real.exp (-c * n * t ^ 2) :=
      sum_le_sum fun p _ ↦ htail p.1 p.2
    _ = _ := by simp [sq]; ring

/-- Let `n,d > 0`, `c > 0`, `0 < δ ≤ 1`, and `t = √(log(2d²/δ)/(cn)) ≤ 1/2`.
For a matrix `C` with positive diagonal and `|ρ_lm| ≤ 1`, `ρ_lm = C_lm / √(C_ll C_mm)`, assume
`P(|(Ĉ_lm−C_lm)/√(C_ll C_mm)| > t) ≤ 2 exp(−c n t²)` for all available covariance entries.
Then `P(∃ l,m, |r_lm−ρ_lm| > 4t) ≤ δ` for their normalized entries `r`. For fixed `δ,c` and
`d ≥ 2` the radius is of order `√(log d/n)`; the range condition holds eventually if
`log d = o(n)`. This is a conditional confidence bound, not a proof of the entry tails. -/
theorem correlation_max_confidence {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hδ' : δ ≤ 1) (present : Ω → Fin d → Finset (Fin n))
    (z : Ω → Fin n → Fin d → ℝ) (C : Fin d → Fin d → ℝ) (hdiag : ∀ j, 0 < C j j)
    (hρ : ∀ l m, |C l m / √(C l l * C m m)| ≤ 1) :
    let t := √(Real.log (2 * (d : ℝ) ^ 2 / δ) / (c * n))
    t ≤ 1 / 2 → (∀ l m, P.real {ω | t < |(availableCovariance (present ω) (z ω) l m - C l m) /
        √(C l l * C m m)|} ≤ 2 * Real.exp (-c * n * t ^ 2)) →
      P.real {ω | ∃ l m, 4 * t < |availableCorrelation (present ω) (z ω) l m -
        C l m / √(C l l * C m m)|} ≤ δ := by
  intro t ht htail
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 1 ≤ 2 * (d : ℝ) ^ 2 / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
  have hcn : 0 < c * (n : ℝ) := by positivity
  have hsq : t ^ 2 = Real.log (2 * (d : ℝ) ^ 2 / δ) / (c * n) :=
    Real.sq_sqrt (div_nonneg (Real.log_nonneg hq) hcn.le)
  have he : -c * n * t ^ 2 = -Real.log (2 * (d : ℝ) ^ 2 / δ) := by
    rw [hsq]; field_simp
  refine (correlation_max_tail present z C hdiag hρ c t (Real.sqrt_nonneg _) ht htail).trans ?_
  rw [he, Real.exp_neg, Real.exp_log (by positivity)]
  exact le_of_eq (by field_simp)

end MathlibExt.Probability.Statistics.AvailableCases
