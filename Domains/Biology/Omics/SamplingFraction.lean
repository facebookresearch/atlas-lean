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
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sampling-fraction correction for log-abundance correlations

Lin, Eggesbø and Peddada, *Linear and nonlinear correlation estimators unveil undescribed taxa
interactions in microbiome data*, Nature Communications 13 (2022), 4946, Methods, Eqs. (1)–(8)
and Theorems 1–2. https://doi.org/10.1038/s41467-022-32243-x

The data used below are log observations on the positive cells, not log-transformed zeros.
`estimatedCorrelation` takes column-centered logs and the variances used for weighting as inputs.
The covariance uses two marginal means and a joint set of samples. `oracleCorrelation` instead
concerns a common sample panel with the actual row effect removed: it describes a noisy
population correlation, not exact recovery of latent correlation by the estimator.
-/

@[expose] public section

namespace Domains.Biology.Omics.SamplingFraction

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {I J Ω : Type*}

/-- Center a column on an explicitly chosen sample panel. -/
noncomputable def centered (t : Finset I) (x : I → ℝ) (i : I) : ℝ := x i - t.expect x

/-- On a positive cell the multiplicative observation model gives the additive log model. -/
theorem log_observation {s c a e : ℝ} (hs : 0 < s) (hc : 0 < c) (ha : 0 < a) (he : 0 < e) :
    Real.log (s * c * a * e) = Real.log s + Real.log c + Real.log a + Real.log e := by
  rw [Real.log_mul (mul_pos (mul_pos hs hc) ha).ne' he.ne', Real.log_mul (mul_pos hs hc).ne' ha.ne',
    Real.log_mul hs.ne' hc.ne']

/-- On a common nonempty panel, centering removes the constant efficiency. If columns use
separate panels, the mean row effect on the right is specific to that panel. -/
theorem centered_logModel (t : Finset I) (ht : t.Nonempty) (s a e : I → ℝ) (c : ℝ) (i : I) :
    centered t (fun k ↦ s k + c + a k + e k) i =
      centered t s i + (centered t a i + centered t e i) := by
  simp only [centered, expect_add_distrib, expect_const ht]
  ring

/-- Eq. (7): the normalized precision of a present feature. The inputs `v` are variances of
centered observations (an oracle input if not known), not variances inferred from a single row. -/
noncomputable def precisionWeight (p : Finset J) (v : J → ℝ) (j : J) : ℝ :=
  (v j)⁻¹ / ∑ k ∈ p, (v k)⁻¹

theorem sum_precisionWeight (p : Finset J) (hp : p.Nonempty) (v : J → ℝ)
    (hv : ∀ j ∈ p, 0 < v j) : ∑ j ∈ p, precisionWeight p v j = 1 := by
  have hpos := Finset.sum_pos (fun j hj ↦ inv_pos.mpr (hv j hj)) hp
  simp only [precisionWeight, ← Finset.sum_div, div_self hpos.ne']

/-- The estimated residual at a present cell: subtract the weighted row offset from its
centered log value. A common offset need not have been estimated without error. -/
noncomputable def estimatedResidual (p : Finset J) (v b : J → ℝ) (j : J) : ℝ :=
  b j - ∑ k ∈ p, precisionWeight p v k * b k

/-- Exact finite-sample error: when the centered log row is `s + y`, the offset cancels but
one subtracts the weighted average of the ideal residuals as well. -/
theorem estimatedResidual_eq (p : Finset J) (hp : p.Nonempty) (v y : J → ℝ)
    (hv : ∀ k ∈ p, 0 < v k) (s : ℝ) (j : J) :
    estimatedResidual p v (fun k ↦ s + y k) j = y j - ∑ k ∈ p, precisionWeight p v k * y k := by
  simp only [estimatedResidual, mul_add, sum_add_distrib, ← sum_mul, sum_precisionWeight p hp v hv,
    one_mul]
  ring

/-- Marginal centering, joint averaging: only the products use the intersection. For `l = m`
this is a variance with divisor the marginal count (not the Bessel-corrected divisor). -/
noncomputable def availableCovariance [DecidableEq I] (t : J → Finset I) (z : I → J → ℝ)
    (l m : J) : ℝ :=
  (t l ∩ t m).expect fun i ↦ centered (t l) (z · l) i * centered (t m) (z · m) i

/-- Normalize the available covariance. The statistic requires joint observations and two
positive marginal variances. Empty averages and divisions by zero have Lean's value zero;
these values are not statistical correlations. -/
noncomputable def availableCorrelation [DecidableEq I] (t : J → Finset I) (z : I → J → ℝ)
    (l m : J) : ℝ :=
  availableCovariance t z l m / √(availableCovariance t z l l * availableCovariance t z m m)

/-- The estimated Pearson entry from the presence mask, centered log observations and input
variances. Values outside the mask are not read. Every nonempty row used needs positive input
variances, and `availableCorrelation` describes the remaining nondegeneracy conditions. -/
noncomputable def estimatedCorrelation [Fintype I] [DecidableEq I] [DecidableEq J]
    (p : I → Finset J) (v b : I → J → ℝ) (l m : J) : ℝ :=
  availableCorrelation (fun j ↦ univ.filter (fun i ↦ j ∈ p i))
    (fun i ↦ estimatedResidual (p i) (v i) (b i)) l m

/-- The midrank of a value on its own presence set, with tied observations assigned their
average rank. Replacing each present residual by its marginal midrank in `availableCorrelation`
gives the rank version with this explicit tie convention. -/
noncomputable def midrank (t : Finset I) (z : I → ℝ) (i : I) : ℝ :=
  ((t.filter (fun k ↦ z k < z i)).card : ℝ) + (((t.filter (fun k ↦ z k = z i)).card : ℝ) + 1) / 2

theorem availableCorrelation_self [DecidableEq I] (t : J → Finset I) (z : I → J → ℝ) (l : J)
    (h : 0 < availableCovariance t z l l) : availableCorrelation t z l l = 1 := by
  rw [availableCorrelation, Real.sqrt_mul_self h.le, div_self h.ne']

section Population

variable {n : ℕ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem cov_center (X Y : Fin n → Ω → ℝ) (i : Fin n) (q : ℝ)
    (hX : ∀ k, MemLp (X k) 2 P) (hY : ∀ k, MemLp (Y k) 2 P)
    (h : ∀ k r, cov[X k, Y r; P] = if k = r then q else 0) :
    cov[fun ω ↦ centered univ (fun k ↦ X k ω) i,
        fun ω ↦ centered univ (fun k ↦ Y k ω) i; P] = (1 - 1 / n) * q := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  let avg (Z : Fin n → Ω → ℝ) := fun ω ↦ (∑ k, Z k ω) / (n : ℝ)
  have hmem (Z : Fin n → Ω → ℝ) (hZ : ∀ k, MemLp (Z k) 2 P) : MemLp (avg Z) 2 P := by
    simpa [avg, div_eq_inv_mul] using
      (memLp_finsetSum univ (fun k _ ↦ hZ k)).const_mul (n : ℝ)⁻¹
  simp only [centered, expect_eq_sum_div_card, card_univ, Fintype.card_fin]
  change cov[fun ω ↦ X i ω - avg X ω, fun ω ↦ Y i ω - avg Y ω; P] = _
  rw [covariance_fun_sub_fun_sub (hX i) (hmem X hX) (hY i) (hmem Y hY)]
  simp only [avg, covariance_fun_div_left, covariance_fun_div_right,
    covariance_fun_sum_left hX (hY i), covariance_fun_sum_right hY (hX i),
    covariance_fun_sum_fun_sum hX hY, h, ite_true, Finset.sum_ite_eq', Finset.sum_ite_eq,
    mem_univ, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Second-moment model for a common sample panel. Distinct samples have zero cross-covariance;
within a sample the latent covariance is `σ`, the error covariance is `ν` times the identity,
and all latent/error covariances vanish. These moment hypotheses suffice without normality. -/
structure LogMoments [DecidableEq J] (A E : Fin n → J → Ω → ℝ) (σ : J → J → ℝ)
    (ν : ℝ) (P : Measure Ω) : Prop where
  signalL2 : ∀ i j, MemLp (A i j) 2 P
  errorL2 : ∀ i j, MemLp (E i j) 2 P
  signalCov : ∀ i k l m, cov[A i l, A k m; P] = if i = k then σ l m else 0
  errorCov : ∀ i k l m, cov[E i l, E k m; P] = if i = k ∧ l = m then ν else 0
  mixedCov : ∀ i k l m, cov[A i l, E k m; P] = 0

/-- Oracle residual: the signal plus measurement noise, centered on the whole sample panel.
This is what remains when the true centered sampling fraction is subtracted. -/
noncomputable def oracleResidual (A E : Fin n → J → Ω → ℝ) (i : Fin n) (j : J) (ω : Ω) : ℝ :=
  centered univ (fun k ↦ A k j ω + E k j ω) i

/-- The finite-panel centering factor is `1 - 1/n` on both covariance and variance. Only
variance entries contain the extra measurement-error variance. -/
theorem oracleCovariance [DecidableEq J] {A E : Fin n → J → Ω → ℝ} {σ : J → J → ℝ} {ν : ℝ}
    (h : LogMoments A E σ ν P) (i : Fin n) (l m : J) :
    cov[oracleResidual A E i l, oracleResidual A E i m; P] =
      (1 - 1 / n) * (σ l m + if l = m then ν else 0) := by
  apply cov_center (fun i ↦ A i l + E i l) (fun k ↦ A k m + E k m)
  · exact fun k ↦ (h.signalL2 k l).add (h.errorL2 k l)
  · exact fun k ↦ (h.signalL2 k m).add (h.errorL2 k m)
  · intro k r
    rw [covariance_add_left (h.signalL2 k l) (h.errorL2 k l) ((h.signalL2 r m).add (h.errorL2 r m)),
      covariance_add_right (h.signalL2 k l) (h.signalL2 r m) (h.errorL2 r m),
      covariance_add_right (h.errorL2 k l) (h.signalL2 r m) (h.errorL2 r m),
      covariance_comm (E k l) (A r m), h.signalCov, h.mixedCov, h.mixedCov, h.errorCov]
    split_ifs <;> simp_all

/-- Off the diagonal, correlation of the oracle residuals has the latent covariance in its
numerator but *noise-inflated* marginal variances. Positive latent variances, nonnegative
noise variance and at least two samples exclude division by zero. -/
theorem oracleCorrelation [DecidableEq J] {A E : Fin n → J → Ω → ℝ} {σ : J → J → ℝ} {ν : ℝ}
    (h : LogMoments A E σ ν P) (hn : 1 < n) (i : Fin n) {l m : J} (hlm : l ≠ m)
    (hl : 0 < σ l l) (hm : 0 < σ m m) (hν : 0 ≤ ν) :
    cov[oracleResidual A E i l, oracleResidual A E i m; P] /
      √(cov[oracleResidual A E i l, oracleResidual A E i l; P] *
        cov[oracleResidual A E i m, oracleResidual A E i m; P]) =
      σ l m / √((σ l l + ν) * (σ m m + ν)) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hk : 0 < 1 - 1 / (n : ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hn')
  simp only [oracleCovariance h, hlm, ↓reduceIte, add_zero]
  rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg hk.le hk.le), Real.sqrt_mul_self hk.le]
  have hd : 0 < √((σ l l + ν) * (σ m m + ν)) := by positivity
  field_simp

/-- If the noise variance is independently known, removing it from *population* variance terms
recovers the latent normalization. This is not an operation on a sample correlation alone. -/
theorem recoverWithKnownNoise {k vx vy ν c : ℝ} (hk : 0 < k) (hx : 0 < vx) (hy : 0 < vy) :
    k * c / √((k * (vx + ν) - k * ν) * (k * (vy + ν) - k * ν)) = c / √(vx * vy) := by
  simp only [mul_add, add_sub_cancel_right]
  rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg hk.le hk.le), Real.sqrt_mul_self hk.le]
  have hd : 0 < √(vx * vy) := by positivity
  field_simp

/-- Population approximation as the common noise variance goes to zero with both latent
variances fixed and positive. A small noise-to-signal ratio is needed for *both* coordinates. -/
theorem tendsto_oracle_as_noise_vanishes {vx vy : ℝ} (hx : 0 < vx) (hy : 0 < vy) (c : ℝ) :
    Tendsto (fun ν : ℝ ↦ c / √((vx + ν) * (vy + ν))) (𝓝 0) (𝓝 (c / √(vx * vy))) := by
  have hd : 0 < √(vx * vy) := by positivity
  have hcont : ContinuousAt (fun ν : ℝ ↦ c / √((vx + ν) * (vy + ν))) 0 := by
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    simpa using hd.ne'
  simpa using hcont.tendsto

end Population

/-- Rank-based counterpart of `estimatedCorrelation` with the same marginal and pairwise
presence sets, computed after row correction (not by ranking the raw counts). -/
noncomputable def estimatedRankCorrelation [Fintype I] [DecidableEq I] [DecidableEq J]
    (p : I → Finset J) (v b : I → J → ℝ) (l m : J) : ℝ :=
  let t := fun j ↦ univ.filter (fun i ↦ j ∈ p i)
  let z := fun i ↦ estimatedResidual (p i) (v i) (b i)
  availableCorrelation t (fun i j ↦ midrank (t j) (z · j) i) l m

section Limits

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Consistency of Eq. (8) for a centered log row of the form `s ω + y k ω`, where the
sampling offset `s ω` is common to all features. A common sample panel for column centering
gives this decomposition; otherwise it must be assumed separately. Fixing the presence sets,
or conditioning on them, does not make the centered offsets equal across different panels.
For the given supports and precisions, the mean-zero, square-integrable residuals must have a
weighted covariance sum tending to zero under the law in use. A signed unweighted average over
all features need not control this sum. The limit is the ideal residual `y j`, not the latent
log abundance. -/
theorem residual_consistency (p : ℕ → Finset J) (hp : ∀ d, (p d).Nonempty)
    (v : ℕ → J → ℝ) (hv : ∀ d j, j ∈ p d → 0 < v d j) (y : J → Ω → ℝ) (s : Ω → ℝ)
    (hY : ∀ j, MemLp (y j) 2 P) (hmean : ∀ j, ∫ ω, y j ω ∂P = 0)
    (hcov : Tendsto (fun d ↦ ∑ j ∈ p d, ∑ k ∈ p d,
      precisionWeight (p d) (v d) j * (precisionWeight (p d) (v d) k * cov[y j, y k; P]))
      atTop (𝓝 0)) (j : J) :
    TendstoInMeasure P (fun d ω ↦ estimatedResidual (p d) (v d) (fun k ↦ s ω + y k ω) j)
      atTop (y j) := by
  let w := fun d ↦ precisionWeight (p d) (v d)
  let Z := fun d ω ↦ ∑ k ∈ p d, w d k * y k ω
  have hL d k : MemLp (fun ω ↦ w d k * y k ω) 2 P := (hY k).const_mul _
  have hZ d : MemLp (Z d) 2 P := memLp_finsetSum _ (fun k _ ↦ hL d k)
  have hzero d : ∫ ω, Z d ω ∂P = 0 := by
    dsimp [Z]
    rw [integral_finsetSum _ (fun k _ ↦ (hL d k).integrable (by norm_num))]
    simp [integral_const_mul, hmean]
  have hvar : Tendsto (fun d ↦ Var[Z d; P]) atTop (𝓝 0) := by
    simpa only [Z, variance_fun_sum' (fun k _ ↦ hL _ k), covariance_const_mul_left,
      covariance_const_mul_right, w, mul_left_comm] using hcov
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hlim := ENNReal.tendsto_ofReal (hvar.div_const (ε ^ 2))
  simp only [zero_div, ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) (fun d ↦ ?_)
  simpa [estimatedResidual_eq (p d) (hp d) (v d) _ (hv d), Real.norm_eq_abs,
    sub_sub_cancel_left, hzero d, Z, w] using meas_ge_le_variance_div_sq (hZ d) hε

/-- Assumption 3 controls expected marginal and joint counts, not realized denominators.
For independent sample masks and mean inclusion probability above `δ` for a feature or pair,
the probability of no such observation in `n` samples is at most `exp (-n δ)`. Here `hit i`
is either type of inclusion event. Independence is across samples, not between the two
features defining a joint inclusion event. -/
theorem emptySupport_le {n : ℕ} (hn : 0 < n) (hit : Fin n → Set Ω) {δ : ℝ}
    (hδ : δ < (∑ i, P.real (hit i)) / n) (hmeas : ∀ i, MeasurableSet (hit i))
    (hind : iIndepSet hit P) :
    P.real (⋂ i, (hit i)ᶜ) ≤ Real.exp (-(n * δ)) := by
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

/-- Unweighted specialization of Assumption 1 on the features actually used. The variance of
the arithmetic mean is bounded by `K / |p|` plus the signed off-diagonal sum divided by `|p|²`.
Thus both terms vanish if the panel grows and the selected covariance matrices satisfy the
stated sparsity condition. This does not replace the weighted condition for Eq. (7). -/
theorem arithmeticMean_variance_le [DecidableEq J] (p : Finset J) (hp : p.Nonempty)
    (Y : J → Ω → ℝ) (hY : ∀ j ∈ p, MemLp (Y j) 2 P) (K : ℝ)
    (hdiag : ∀ j ∈ p, Var[Y j; P] ≤ K) :
    Var[fun ω ↦ p.expect (fun j ↦ Y j ω); P] ≤ K / p.card +
      (∑ j ∈ p, ∑ k ∈ p.erase j, cov[Y j, Y k; P]) / (p.card : ℝ) ^ 2 := by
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

/-- Finite-sample max-entry bound underlying the Pearson and rank rates. For a panel of
`n` samples and `d` features, suppose the *marginally standardized covariance estimates*,
including the diagonal ones, each have a two-sided tail `2 exp (-c n t²)` at `0 ≤ t ≤ 1/2`.
Then the chance that any estimated correlation misses its population correlation by more than
`4t` is at most `2 d² exp (-c n t²)`. The feature sets and the corrected data may be random;
no independence of the `d²` entry errors is used. Apply to corrected logs or their marginal
ranks, using that statistic's own target covariance. The entry tails are a separate assumption,
not a consequence here of finite second moments or of positive presence probabilities. -/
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

/-- A confidence form of the max-entry rate: the simultaneous error is at most
`4 √(log (2 d² / δ) / (c n))` except on a set of probability at most `δ`. The covariance tails
are needed only at this scale. For each fixed `δ` and `d ≥ 2` this is of order `√(log d / n)`;
the stated local range holds eventually when `log d = o(n)` and `c` is fixed and positive. -/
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

end Limits

end Domains.Biology.Omics.SamplingFraction
