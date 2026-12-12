/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Probability.Statistics.BinomialLogContrast
public import MathlibExt.Probability.Statistics.WeightedNormalBand
import Mathlib.Tactic.FinCases

/-!
# Penetrance from case and population carrier frequencies

`D` is disease by a fixed age and `A` is carriage in the same population. S1 is an
identity about events, whereas S2 substitutes frequencies from three samples. An
empirical ratio need not be in `[0, 1]`. S9 gives the first-order log interval; S10
shifts its center before exponentiation. In the paper's implementation the inputs to
S10 use the half-count adjustment and the reported endpoints are clipped to `[0, 1]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace StatisticalGenetics.Penetrance

/-- The plug-in penetrance `d * c / a` uses the prevalence `d`, the carrier frequency `c`
among cases, and the carrier frequency `a` in the population. Its statistical domain has
`a > 0`; the real expression returns zero at `a = 0`. There is no clipping.

Sources: McGurk et al., supplemental methods §4.2, Eq. S2,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
noncomputable def estimate (d c a : ℝ) : ℝ := d * c / a

/-- In a probability population `P`, for measurable disease and carriage events `D, A`
with `P A ≠ 0`, prevalence times case carrier frequency divided by population carrier
frequency equals the disease probability conditional on carriage, and lies in `[0, 1]`.
If there are no cases, the conditional case frequency is zero by convention.

Sources: McGurk et al., supplemental methods §§4.1–4.2, Eqs. S1–S2,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
theorem population_identity_and_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {D A : Set Ω}
    (hD : MeasurableSet D) (hA : MeasurableSet A) (ha : P A ≠ 0) :
    let π := estimate (P.real D) ((P[|D]).real A) (P.real A)
    π = (P[|A]).real D ∧ π ∈ Set.Icc (0 : ℝ) 1 := by
  have h := congrArg ENNReal.toReal (cond_eq_inv_mul_cond_mul hA hD P)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv] at h
  dsimp only
  have heq : estimate (P.real D) ((P[|D]).real A) (P.real A) = (P[|A]).real D := by
    unfold estimate Measure.real
    rw [h]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [Measure.real, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_inv_mul]
  exact (div_le_one (ENNReal.toReal_pos ha (measure_ne_top P A))).2
    (measureReal_mono Set.inter_subset_left)

/-- Substituting observed counts `xD, xC, xA` and sample sizes `nD, nC, nA` gives
`(xD * xC * nA) / (xA * nD * nC)`. This algebraic equality also holds at zero counts
or sample sizes under totalized real division; such inputs need not define an estimate.

Sources: McGurk et al., supplemental methods §4.2, Eq. S2,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
theorem estimate_from_counts (xD nD xC nC xA nA : ℕ) :
    estimate (xD / (nD : ℝ)) (xC / (nC : ℝ)) (xA / (nA : ℝ)) =
      (xD : ℝ) * xC * nA / ((xA : ℝ) * nD * nC) := by
  simp only [estimate, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- For positive estimates `d, c, a`, the log penetrance estimate is
`log d + log c - log a`. This does not assert that observed binomial counts are nonzero.

Sources: McGurk et al., supplemental methods §4.6, Eq. S9,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
theorem log_estimate {d c a : ℝ} (hd : 0 < d) (hc : 0 < c) (ha : 0 < a) :
    Real.log (estimate d c a) = Real.log d + Real.log c - Real.log a := by
  rw [estimate, Real.log_div (mul_pos hd hc).ne' ha.ne', Real.log_mul hd.ne' hc.ne']

/-- For a positive candidate penetrance `π` and any real log center `m` and half-width `r`,
`π` lies between `exp (m - r)` and `exp (m + r)` exactly when `|m - log π| ≤ r`.
In S9, `m` is the log plug-in estimate and `r` is the normal critical value times the
square root of the three-term delta variance. S10 uses a bias-corrected `m` instead.

Sources: McGurk et al., supplemental methods §4.6, Eqs. S9–S10,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. The equivalence is derived here. -/
theorem mem_exp_interval_iff {π : ℝ} (hπ : 0 < π) (m r : ℝ) :
    π ∈ Set.Icc (Real.exp (m - r)) (Real.exp (m + r)) ↔ |m - Real.log π| ≤ r := by
  rw [Set.mem_Icc, ← Real.le_log_iff_exp_le hπ, ← Real.log_le_iff_le_exp hπ, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The log-scale interval of S9, given three proportions `q` and effective sample sizes `n`
in the order prevalence, case carriers, population carriers. The endpoints exponentiate the
log estimate plus or minus `z` times the square root of `∑ᵢ (1-qᵢ)/(nᵢ qᵢ)`.
The statistical formula is for positive proportions and sizes and a nonnegative normal
critical value. At zero observed counts we use the sum of totalized component logs.
This choice is immaterial to the limiting coverage for interior population probabilities.

Sources: McGurk et al., supplemental methods §4.6, Eq. S9,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
noncomputable def logInterval (q n : Fin 3 → ℝ) (z : ℝ) : Set ℝ :=
  let m := Real.log (q 0) + Real.log (q 1) - Real.log (q 2)
  let r := z * Real.sqrt (∑ i, (1 - q i) / (n i * q i))
  Set.Icc (Real.exp (m - r)) (Real.exp (m + r))

/-- The reported lower and upper limits from nonnegative counts `x i ≤ n i`, for real
critical value `z`, in prevalence, case and population order. Use the S10 correction:
`qᵢ=(xᵢ+½)/(nᵢ+½)`, `vᵢ=(1-qᵢ)/((nᵢ+½)qᵢ)`, `m=log(q₀q₁/q₂)-(v₀+v₁-v₂)/2`,
then exponentiate `m ± z √(v₀+v₁+v₂)` and clip both ends to `[0,1]`.

Sources: McGurk et al., supplemental methods §§4.6, 4.8, Eq. S10 and clipping rule,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
noncomputable def adjustedLimits (n : Fin 3 → ℕ) (x : (i : Fin 3) → Fin (n i + 1))
    (z : ℝ) : ℝ × ℝ :=
  let q i := ((x i : ℕ) + 1 / 2 : ℝ) / ((n i : ℝ) + 1 / 2)
  let v i := (1 - q i) / (((n i : ℝ) + 1 / 2) * q i)
  let m := Real.log (estimate (q 0) (q 1) (q 2)) - (v 0 + v 1 - v 2) / 2
  let r := z * Real.sqrt (v 0 + v 1 + v 2)
  (min 1 (Real.exp (m - r)), min 1 (Real.exp (m + r)))

/-- For three sample sizes `n`, success counts `x i ≤ n i` and `z ≥ 0`, the adjusted lower
limit is positive, is no greater than the upper limit, and the upper limit is at most one.
This concerns the endpoints, not the probability that the interval covers penetrance.

Sources: McGurk et al., supplemental methods §§4.6, 4.8, Eq. S10,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. The inequalities are derived here. -/
theorem adjustedLimits_bounds (n : Fin 3 → ℕ) (x : (i : Fin 3) → Fin (n i + 1))
    {z : ℝ} (hz : 0 ≤ z) :
    0 < (adjustedLimits n x z).1 ∧ (adjustedLimits n x z).1 ≤ (adjustedLimits n x z).2 ∧
      (adjustedLimits n x z).2 ≤ 1 := by
  dsimp only [adjustedLimits]
  refine ⟨lt_min zero_lt_one (Real.exp_pos _), min_le_min_left 1 (Real.exp_le_exp.mpr ?_),
    min_le_left ..⟩
  exact (sub_le_self _ (mul_nonneg hz (Real.sqrt_nonneg _))).trans
    (le_add_of_nonneg_right (mul_nonneg hz (Real.sqrt_nonneg _)))

open Filter Topology

/-- **Asymptotic coverage of the penetrance interval.** In independent prevalence, case
and population cohorts `i = 0,1,2`, trials `X i j` on the probability space `(Ωᵢ,Pᵢ)`
are independent Bernoulli indicators with respective success probabilities `0 < pᵢ < 1`.
All three sample sizes `nᵢₖ` are positive and tend to infinity, at possibly different rates.
Put `qᵢ = (∑ⱼ Xᵢⱼ)/nᵢₖ`. The probability that `p₀ p₁ / p₂` lies between
`exp(log q₀ + log q₁ - log q₂ ± z √(∑ᵢ (1-qᵢ)/(nᵢₖ qᵢ)))` tends to the standard
normal probability of `[-z,z]`. Thus a central normal critical value gives its nominal
asymptotic coverage. When `p₀`, `p₁` and `p₂` are disease prevalence `P(D)`, case carrier
frequency `P(A | D)` and population carrier frequency `P(A)` from the same population,
the target is the penetrance `P(D | A)` by `population_identity_and_bounds`.
At zero observed counts we use Lean's totalized log and division.
This is the first-order interval, not a finite-sample guarantee for the corrected interval.

Sources: McGurk et al., supplemental methods §§4.2, 4.6, Eqs. S2 and S9,
<https://doi.org/10.1016/j.ajhg.2023.08.003>; the coverage limit is derived here. -/
theorem tendsto_logInterval_coverage {Ω : Fin 3 → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : Fin 3) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)] (p : Fin 3 → I)
    (hp : ∀ i, 0 < (p i : ℝ)) (h1 : ∀ i, (p i : ℝ) < 1)
    (X : (i : Fin 3) → ℕ → Ω i → ℝ) (hind : ∀ i, iIndepFun (X i) (P i))
    (hX : ∀ i j, HasLaw (X i j) Ber(1, 0, p i) (P i)) (n : Fin 3 → ℕ → ℕ)
    (hn : ∀ i k, 0 < n i k) (hnlim : ∀ i, Tendsto (n i) atTop atTop) (z : ℝ) :
    let q i k ω := (∑ j ∈ Finset.range (n i k), X i j ω) / (n i k : ℝ)
    Tendsto (fun k ↦ (Measure.pi P).real {ω | estimate (p 0) (p 1) (p 2) ∈
      logInterval (fun i ↦ q i k (ω i)) (fun i ↦ n i k) z}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) := by
  intro q
  let e : Fin 3 → ℝ := ![1, 1, -1]
  have he (i : Fin 3) : e i ^ 2 = 1 := by fin_cases i <;> norm_num [e]
  let s := fun i k ↦ binomialLogSE (p i) (n i k)
  have hs (i k) : 0 < s i k := by
    dsimp [s, binomialLogSE]
    exact div_pos (Real.sqrt_pos.mpr (mul_pos (hp i) (sub_pos.mpr (h1 i))))
      (mul_pos (hp i) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn i k))))
  let B := fun k ↦ Real.sqrt (∑ i, s i k ^ 2)
  have hB (k) : 0 < B k := Real.sqrt_pos.mpr <| (sq_pos_of_pos (hs 0 k)).trans_le
    (Finset.single_le_sum (f := fun i ↦ s i k ^ 2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  have hBs (k) : B k ^ 2 = ∑ i, s i k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  let w := fun k i ↦ e i * s i k / B k
  have hw (k) : ∑ i, w k i ^ 2 = 1 := by
    simp only [w, div_pow, mul_pow, he, one_mul, ← Finset.sum_div, ← hBs]
    exact div_self (pow_ne_zero _ (hB k).ne')
  let T := fun i k (ω : Ω i) ↦ ((Real.log (q i k ω) - Real.log (p i)) / s i k,
    ((1 - q i k ω) / q i k ω) / ((1 - (p i : ℝ)) / p i))
  have hT (i) := (tendsto_binomial_log_and_variance_ratio (P i) (hp i) (h1 i)
    (X i) (hind i) (hX i)).comp_tendsto (hnlim i)
  have hband := tendsto_weighted_normal_band P T w hw hT z
  refine hband.congr fun k ↦ ?_
  congr 1; ext ω
  let a := fun i ↦ q i k (ω i)
  have hscore (i) : w k i * (T i k (ω i)).1 =
      (e i * (Real.log (a i) - Real.log (p i))) / B k := by
    dsimp only [w, T, a]
    field_simp [(hs i k).ne', (hB k).ne']
  have hscale (i) : w k i ^ 2 * (T i k (ω i)).2 =
      ((1 - a i) / (n i k * a i)) / B k ^ 2 := by
    change (e i * s i k / B k) ^ 2 * (((1 - a i) / a i) / ((1 - (p i : ℝ)) / p i)) = _
    rw [div_pow, mul_pow, he, one_mul,
      show s i k ^ 2 = _ from binomialLogSE_sq (hp i) (h1 i) (hn i k)]
    by_cases ha : a i = 0
    · simp [ha]
    have hnr : (n i k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i k).ne'
    field_simp [ha, hnr, (hp i).ne', (sub_pos.mpr (h1 i)).ne', (hB k).ne']
  change (|∑ i, w k i * (T i k (ω i)).1| ≤ z * Real.sqrt (∑ i, w k i ^ 2 * (T i k (ω i)).2)) ↔ _
  simp_rw [hscore, hscale, ← Finset.sum_div]
  rw [abs_div, abs_of_pos (hB k), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (hB k).le,
    ← mul_div_assoc, div_le_div_iff_of_pos_right (hB k)]
  change _ ↔ estimate (p 0) (p 1) (p 2) ∈ logInterval a _ z
  have hπ : 0 < estimate (p 0) (p 1) (p 2) := div_pos (mul_pos (hp 0) (hp 1)) (hp 2)
  rw [logInterval, mem_exp_interval_iff hπ, log_estimate (hp 0) (hp 1) (hp 2)]
  have hsum : (∑ i, e i * (Real.log (a i) - Real.log (p i))) =
      (Real.log (a 0) + Real.log (a 1) - Real.log (a 2)) -
        (Real.log (p 0) + Real.log (p 1) - Real.log (p 2)) := by
    rw [Fin.sum_univ_three]
    change 1 * (_ - _) + 1 * (_ - _) + (-1) * (_ - _) = _
    ring
  rw [hsum]

private def logLinear (p q : Fin 3 → ℝ) : ℝ :=
  (q 0 - p 0) / p 0 + (q 1 - p 1) / p 1 - (q 2 - p 2) / p 2

-- On a positive grid use the scalar Taylor bounds. If any count vanishes, the log of
-- the entire ratio is zero; then the linear approximation is bounded independently of
-- the sizes of the other cohorts. Bounding each by the largest grid would lose this.
private lemma grid_remainder (p : Fin 3 → I) (hp : ∀ i, 0 < (p i : ℝ)) :
    ∃ K : Fin 3 → ℝ, (∀ i, 0 < K i) ∧ ∀ (n j : Fin 3 → ℕ), (∀ i, 0 < n i) → (∀ i, j i ≤ n i) →
      let q i := (j i : ℝ) / n i
      |Real.log (estimate (q 0) (q 1) (q 2)) - Real.log (estimate (p 0) (p 1) (p 2)) -
        logLinear (fun i ↦ (p i : ℝ)) q| ^ 2 ≤
        3 * ∑ i, (K i * (1 + Real.log (n i))) ^ 2 * (q i - p i) ^ 4 := by
  classical
  choose C hC hlog using fun i ↦ exists_log_proportion_remainder_bound (hp i)
  let m := Real.log (estimate (p 0) (p 1) (p 2))
  let A := |m| + (1 / (p 0 : ℝ) + 1 / (p 1 : ℝ) + 1 / (p 2 : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := fun i ↦ C i + A / (p i : ℝ) ^ 2
  have hCK (i) : C i ≤ K i := le_add_of_nonneg_right (div_nonneg hA (sq_nonneg _))
  refine ⟨K, fun i ↦ (hC i).trans_le (hCK i), ?_⟩
  intro n j hn hj q
  let b := fun i ↦ K i * (1 + Real.log (n i)) * (q i - p i) ^ 2
  have hn1 (i) : (1 : ℝ) ≤ n i := by exact_mod_cast hn i
  have hln (i) := Real.log_nonneg (hn1 i)
  have hb (i) : 0 ≤ b i := by dsimp [b]; positivity [(hC i).trans_le (hCK i), hln i]
  let R := Real.log (estimate (q 0) (q 1) (q 2)) - m - logLinear (fun i ↦ (p i : ℝ)) q
  have hR : |R| ≤ ∑ i, b i := by
    by_cases hpos : ∀ i, 0 < j i
    · have hq (i) : 0 < q i := div_pos (Nat.cast_pos.mpr (hpos i)) (Nat.cast_pos.mpr (hn i))
      let r := fun i ↦ Real.log (q i) - Real.log (p i) - (q i - p i) / p i
      have hr (i) : |r i| ≤ b i := by
        refine (hlog i (hpos i) (hj i)).trans ?_
        dsimp [b, q]; gcongr; exact hCK i
      have hEq : R = r 0 + r 1 - r 2 := by
        dsimp only [R, m, r, logLinear]
        rw [log_estimate (hq 0) (hq 1) (hq 2), log_estimate (hp 0) (hp 1) (hp 2)]; ring
      rw [hEq, Fin.sum_univ_three]
      calc |r 0 + r 1 - r 2| ≤ |r 0 + r 1| + |r 2| := abs_sub _ _
        _ ≤ _ := by linarith [abs_add_le (r 0) (r 1), hr 0, hr 1, hr 2]
    · obtain ⟨i, hi⟩ := not_forall.mp hpos
      have hq0 : q i = 0 := by simp [q, Nat.eq_zero_of_not_pos hi]
      have hz : estimate (q 0) (q 1) (q 2) = 0 := by fin_cases i <;> simp_all [estimate]
      have hd (a) : |(q a - p a) / p a| ≤ 1 / (p a : ℝ) := by
        have hq : 0 ≤ q a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hq1 : q a ≤ 1 := (div_le_one (Nat.cast_pos.mpr (hn a))).mpr (by exact_mod_cast hj a)
        rw [abs_div, abs_of_pos (hp a)]
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [(p a).property.2],
          by linarith [hp a]⟩) (hp a).le
      have hRA : |R| ≤ A := by
        dsimp only [R, logLinear, A]; rw [hz, Real.log_zero, zero_sub]
        calc _ ≤ |-m| + |(q 0 - p 0) / p 0 + (q 1 - p 1) / p 1 - (q 2 - p 2) / p 2| := abs_sub _ _
             _ ≤ _ := by
               rw [abs_neg]
               linarith [abs_sub ((q 0 - p 0) / p 0 + (q 1 - p 1) / p 1) ((q 2 - p 2) / p 2),
                 abs_add_le ((q 0 - p 0) / p 0) ((q 1 - p 1) / p 1), hd 0, hd 1, hd 2]
      apply hRA.trans <| le_trans ?_ (Finset.single_le_sum (f := b) (fun a _ ↦ hb a) (Finset.mem_univ i))
      dsimp only [b]; rw [hq0, zero_sub, neg_sq]
      calc A = A / (p i : ℝ) ^ 2 * (p i : ℝ) ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero _ (hp i).ne')).symm
        _ ≤ _ := by
          have hK : A / (p i : ℝ) ^ 2 ≤ K i := le_add_of_nonneg_left (hC i).le
          have := mul_nonneg ((hC i).trans_le (hCK i)).le (hln i)
          gcongr; linarith
  have hsq : |R| ^ 2 ≤ (∑ i, b i) ^ 2 := by gcongr
  refine hsq.trans ?_
  change (∑ i, b i) ^ 2 ≤ _
  have hc : (∑ i, b i) ^ 2 ≤ 3 * ∑ i, b i ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (b 0 - b 1), sq_nonneg (b 0 - b 2), sq_nonneg (b 1 - b 2)]
  convert hc using 1
  congr 1; apply Finset.sum_congr rfl; intro i _; dsimp [b]; ring

end StatisticalGenetics.Penetrance
