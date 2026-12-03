/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.AvailableCases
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
The covariance uses two marginal means and a joint set of samples. The population theorem
`oracleResidual_correlation_eq` concerns a common panel with the true row effect removed.
It computes a noisy population correlation, not the latent correlation of the log signals.

Eq. (8) is proved for nonempty supports, positive input variances, a common centered row
offset and vanishing *weighted* covariance sum; Assumption 1 concerns an arithmetic mean.
`variance_finset_expect_le` bounds that unweighted mean. For Assumption 3,
`probReal_iInter_compl_le_exp` controls empty support, not covariance tails. For Theorems 1–2,
`correlation_max_confidence` applies to corrected logs or marginal ranks with their respective
targets *if* standardized covariance tails hold. No such tails are deduced from Assumptions 1
and 3, and no result estimates the input variances.
-/

@[expose] public section

namespace Domains.Biology.Omics.SamplingFraction

open MathlibExt.Probability.Statistics.AvailableCases
open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {I J Ω : Type*}

/-- For strictly positive multiplicative factors `s,c,a,e`,
`log (s c a e) = log s + log c + log a + log e`. This is the log model on present cells,
not a prescription for assigning a logarithm to a missing or zero count. -/
theorem log_observation {s c a e : ℝ} (hs : 0 < s) (hc : 0 < c) (ha : 0 < a) (he : 0 < e) :
    Real.log (s * c * a * e) = Real.log s + Real.log c + Real.log a + Real.log e := by
  rw [Real.log_mul (mul_pos (mul_pos hs hc) ha).ne' he.ne', Real.log_mul (mul_pos hs hc).ne' ha.ne',
    Real.log_mul hs.ne' hc.ne']

/-- Write `D x = x i − mean_t x`. On a common nonempty sample panel `t`,
`D (s + c + a + e) = D s + (D a + D e)` for a feature-specific constant `c`.
Centering different features on different panels can leave different centered offsets `D s`. -/
theorem centered_log_model (t : Finset I) (ht : t.Nonempty) (s a e : I → ℝ) (c : ℝ) (i : I) :
    centered t (fun k ↦ s k + c + a k + e k) i =
      centered t s i + (centered t a i + centered t e i) := by
  simp only [centered, expect_add_distrib, expect_const ht]
  ring

/-- For support `p` and supplied centered-observation variances `v`, the weight is
`w_j = (v j)⁻¹ / (∑ k ∈ p, (v k)⁻¹)`. Only indices in `p` are used in row averages. For a
statistical weight the support is nonempty and all its variances are strictly positive.
Lean uses `0⁻¹ = 0`: a zero individual variance gives that feature weight zero, and a zero
sum of precisions (in particular, an empty support) gives every feature weight zero. These
are totalization conventions, not an estimate of an unknown variance. -/
noncomputable def precisionWeight (p : Finset J) (v : J → ℝ) (j : J) : ℝ :=
  (v j)⁻¹ / ∑ k ∈ p, (v k)⁻¹

/-- For a nonempty support `p` and strictly positive supplied variances `v k` on `p`,
the normalized inverse-variance weights satisfy `∑ k ∈ p, precisionWeight p v k = 1`. -/
theorem sum_precisionWeight (p : Finset J) (hp : p.Nonempty) (v : J → ℝ)
    (hv : ∀ j ∈ p, 0 < v j) : ∑ j ∈ p, precisionWeight p v j = 1 := by
  have hpos := Finset.sum_pos (fun j hj ↦ inv_pos.mpr (hv j hj)) hp
  simp only [precisionWeight, ← Finset.sum_div, div_self hpos.ne']

/-- For a row `b` of centered logs, `z_j = b j − ∑ k ∈ p, w_k b k`, where
`w_k = (v k)⁻¹ / (∑ h ∈ p, (v h)⁻¹)`. Interpret `z_j` at present features `j ∈ p`, using a
nonempty support and positive supplied variances there. If `p` is empty or its precision sum
is zero, the totalized formula gives `b j`. This uses an estimated offset, not the true one. -/
noncomputable def estimatedResidual (p : Finset J) (v b : J → ℝ) (j : J) : ℝ :=
  b j - ∑ k ∈ p, precisionWeight p v k * b k

/-- On a nonempty support `p` with `0 < v k` for every `k ∈ p`, if the centered row
has a common offset `b k = s + y k`, then `z_j = y j − ∑ k ∈ p, w_k y k` for its normalized
precision weights. This is a finite identity; it need not give `z_j = y j`. -/
theorem estimatedResidual_eq (p : Finset J) (hp : p.Nonempty) (v y : J → ℝ)
    (hv : ∀ k ∈ p, 0 < v k) (s : ℝ) (j : J) :
    estimatedResidual p v (fun k ↦ s + y k) j = y j - ∑ k ∈ p, precisionWeight p v k * y k := by
  simp only [estimatedResidual, mul_add, sum_add_distrib, ← sum_mul, sum_precisionWeight p hp v hv,
    one_mul]
  ring

/-- Given row supports `p i`, already centered log observations `b i j` and supplied
variances `v i j`, put `t_j = {i | j ∈ p i}`, `w_ik = (v i k)⁻¹ / ∑_{h ∈ p i} (v i h)⁻¹`,
and `z_ij = b i j − ∑_{k ∈ p i} w_ik b i k`. The estimated entry is `availableCorrelation t z l m`:
`C_lm / √(C_ll C_mm)` with marginal means and joint products of `z`. Every row used must
have nonempty support with positive input variances, the two panels must intersect, and both
marginal variances must be positive. An empty intersection or a zero marginal variance gives
zero by convention. Neither column centering nor variance estimation is performed here. -/
noncomputable def estimatedCorrelation [Fintype I] [DecidableEq I] [DecidableEq J]
    (p : I → Finset J) (v b : I → J → ℝ) (l m : J) : ℝ :=
  availableCorrelation (fun j ↦ univ.filter (fun i ↦ j ∈ p i))
    (fun i ↦ estimatedResidual (p i) (v i) (b i)) l m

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

/-- Second moments on a common panel: the signal `A_ij` and error `E_ij` are square
integrable. `Cov(A_il,A_km)` is `σ_lm` when `i=k` and zero otherwise; `Cov(E_il,E_km)` is `ν`
when both indices agree and zero otherwise; `Cov(A_il,E_km)=0` for every choice of indices.
These are population moment assumptions, not estimates, distributional independence or
assumptions about how missing cells are observed. -/
structure LogMoments [DecidableEq J] (A E : Fin n → J → Ω → ℝ) (σ : J → J → ℝ)
    (ν : ℝ) (P : Measure Ω) : Prop where
  signalL2 : ∀ i j, MemLp (A i j) 2 P
  errorL2 : ∀ i j, MemLp (E i j) 2 P
  signalCov : ∀ i k l m, cov[A i l, A k m; P] = if i = k then σ l m else 0
  errorCov : ∀ i k l m, cov[E i l, E k m; P] = if i = k ∧ l = m then ν else 0
  mixedCov : ∀ i k l m, cov[A i l, E k m; P] = 0

/-- At sample `i` and feature `j` on the common panel of `n` samples, put
`Y_ij = A_ij + E_ij − (∑ k, (A_kj + E_kj))/n`, pointwise at the same outcome. This is the
residual after subtracting the true centered sampling offset. For `n=1` it is zero; for
`n=0` there is no sample index `i`. -/
noncomputable def oracleResidual (A E : Fin n → J → Ω → ℝ) (i : Fin n) (j : J) (ω : Ω) : ℝ :=
  centered univ (fun k ↦ A k j ω + E k j ω) i

/-- Under `LogMoments` on a probability space, for each sample `i` on the common
panel, `Cov(Y_il,Y_im) = (1 − 1/n)(σ_lm + ν 1_{l=m})`, where `Y` is `oracleResidual`.
This is a population covariance: only the diagonal contains measurement-error variance `ν`. -/
theorem covariance_oracleResidual [DecidableEq J] {A E : Fin n → J → Ω → ℝ} {σ : J → J → ℝ} {ν : ℝ}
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

/-- Under `LogMoments`, for `n > 1`, distinct `l,m` and `σ_ll,σ_mm > 0`,
the off-diagonal population correlation of the oracle residuals is
`Cov(Y_il,Y_im) / √(Var(Y_il) Var(Y_im)) = σ_lm / √((σ_ll + ν)(σ_mm + ν))`.
Here `ν = Var(E_il) ≥ 0` follows from the model. The common centering factor cancels, not the
noise variance. This is not the sample estimate. -/
theorem oracleResidual_correlation_eq [DecidableEq J] {A E : Fin n → J → Ω → ℝ}
    {σ : J → J → ℝ} {ν : ℝ}
    (h : LogMoments A E σ ν P) (hn : 1 < n) (i : Fin n) {l m : J} (hlm : l ≠ m)
    (hl : 0 < σ l l) (hm : 0 < σ m m) :
    cov[oracleResidual A E i l, oracleResidual A E i m; P] /
      √(cov[oracleResidual A E i l, oracleResidual A E i l; P] *
        cov[oracleResidual A E i m, oracleResidual A E i m; P]) =
      σ l m / √((σ l l + ν) * (σ m m + ν)) := by
  have hν : 0 ≤ ν := by
    have he : Var[E i l; P] = ν := by
      simpa [covariance_self (h.errorL2 i l).aemeasurable] using h.errorCov i i l l
    rw [← he]
    exact variance_nonneg _ _
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hk : 0 < 1 - 1 / (n : ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hn')
  simp only [covariance_oracleResidual h, hlm, ↓reduceIte, add_zero]
  rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg hk.le hk.le), Real.sqrt_mul_self hk.le]
  have hd : 0 < √((σ l l + ν) * (σ m m + ν)) := by positivity
  field_simp

/-- For `k,vx,vy > 0`, removing the known contribution `kν` from each population
variance gives `kc / √((k(vx+ν)−kν)(k(vy+ν)−kν)) = c / √(vx vy)`. In the common-panel model,
`k=1−1/n` and `ν` is the noise variance. A sample correlation alone does not supply `kν`. -/
theorem recover_with_known_noise {k vx vy ν c : ℝ} (hk : 0 < k) (hx : 0 < vx) (hy : 0 < vy) :
    k * c / √((k * (vx + ν) - k * ν) * (k * (vy + ν) - k * ν)) = c / √(vx * vy) := by
  simp only [mul_add, add_sub_cancel_right]
  rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg hk.le hk.le), Real.sqrt_mul_self hk.le]
  have hd : 0 < √(vx * vy) := by positivity
  field_simp

/-- For fixed `vx,vy > 0` and covariance `c`, as `ν → 0`,
`c / √((vx + ν)(vy + ν)) → c / √(vx vy)`. This population limit includes vanishing
nonnegative measurement variance; it is not convergence as the sample size increases. -/
theorem tendsto_oracle_as_noise_vanishes {vx vy : ℝ} (hx : 0 < vx) (hy : 0 < vy) (c : ℝ) :
    Tendsto (fun ν : ℝ ↦ c / √((vx + ν) * (vy + ν))) (𝓝 0) (𝓝 (c / √(vx * vy))) := by
  have hd : 0 < √(vx * vy) := by positivity
  have hcont : ContinuousAt (fun ν : ℝ ↦ c / √((vx + ν) * (vy + ν))) 0 := by
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    simpa using hd.ne'
  simpa using hcont.tendsto

end Population

/-- Put `t_j = {i | j ∈ p i}` and compute corrected log residuals
`z_ij = b i j − ∑_{k ∈ p i} w_ik b i k` with normalized inverse input variances. Set
`r_ij = midrank (t_j) (z · j) i`. The estimated rank entry is `availableCorrelation t r l m`,
i.e. `C_lm / √(C_ll C_mm)` formed from marginal rank means and joint rank products. This ranks
the corrected values, not the raw counts. Used rows require nonempty supports and strictly
positive supplied variances; the joint panel must be nonempty and both marginal rank
variances positive. Empty joint panels and zero denominators yield zero by convention. -/
noncomputable def estimatedRankCorrelation [Fintype I] [DecidableEq I] [DecidableEq J]
    (p : I → Finset J) (v b : I → J → ℝ) (l m : J) : ℝ :=
  let t := fun j ↦ univ.filter (fun i ↦ j ∈ p i)
  let z := fun i ↦ estimatedResidual (p i) (v i) (b i)
  availableCorrelation t (fun i j ↦ midrank (t j) (z · j) i) l m

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For every `d`, assume the row support `p d` is nonempty and `0 < v d k` for
every `k ∈ p d`. Suppose the centered log row has the common-offset form `s ω + y k ω`, as
with a common centering panel. Otherwise this decomposition is a separate assumption: fixing
or conditioning on incomplete masks does not make their centered offsets equal. If every
`y k` is square integrable with mean zero and the selected covariance sum
`∑_{j,k ∈ p d} w_dj w_dk Cov(y j,y k) → 0` for the supplied precision weights, then at each
fixed `j`, `estimatedResidual (p d) (v d) (s + y) j → y j` in probability. Its limit is the
ideal signal-plus-noise residual, not latent abundance. Unweighted signed sparsity alone does
not give the hypothesis for these weights. -/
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

end Domains.Biology.Omics.SamplingFraction
