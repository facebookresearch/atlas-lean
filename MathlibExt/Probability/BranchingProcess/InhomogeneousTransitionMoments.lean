/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.InhomogeneousLinearBirthDeath
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Kendall's law from several founders

The population at a fixed time is the sum of the independent families of the founders.
We take its law by convolution of the existing one-founder transition probabilities. The
proofs sum the actual masses, including their centered squares; moments are not defined by
closed forms or by derivatives of a postulated generating function.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology Finset

namespace MathlibExt.Probability.InhomogeneousLinearBirthDeath

/-- For real per-capita birth and death rates `b,d`, starting time `s`, observation time `t`,
and natural counts `y,n`, the mass from `y` founders at `n` is the coefficient of `X^n` in
the `y`th power of the one-founder Kendall series. This is a probability law for `s ≤ t`
and nonnegative interval-integrable rates on `[s,t]`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §4, (26)–(28). -/
noncomputable def transitionProb (b d : ℝ → ℝ) (s t : ℝ) (y n : ℕ) : ℝ :=
  PowerSeries.coeff n ((PowerSeries.mk (prob b d s t)) ^ y)

variable {b d : ℝ → ℝ} {s t : ℝ}

/-- For rates integrable between `s` and `t`, the identity `1+B = exp(ρ)+A` relates Kendall's
death integral `B`, birth integral `A` and cumulative excess death rate `ρ`. No continuity or
sign assumptions are needed.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, (28); integral identity derived here. -/
theorem deathIntegral_identity (hb : IntervalIntegrable b volume s t)
    (hd : IntervalIntegrable d volume s t) :
    1 + deathIntegral b d s t = exp (rho b d s t) + birthIntegral b d s t := by
  have hρ : AbsolutelyContinuousOnInterval (rho b d s) s t :=
    (hd.sub hb).absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hρ.continuousOn
  have hLip : LipschitzOnWith (Real.toNNReal (exp C)) exp (Iic C) :=
    (convex_Iic C).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) fun x hx ↦ by
        change ‖exp x‖₊ ≤ _
        exact_mod_cast (show ‖exp x‖ ≤ (Real.toNNReal (exp C) : ℝ) by
          rw [Real.norm_of_nonneg (exp_pos _).le, Real.coe_toNNReal _ (exp_pos _).le]
          exact exp_le_exp.mpr hx)
  have hE : AbsolutelyContinuousOnInterval (fun u ↦ exp (rho b d s u)) s t :=
    hLip.comp_absolutelyContinuousOnInterval (fun x hx ↦
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC x hx)) hρ
  have he := hE.integral_deriv_eq_sub
  have hInt : (∫ u in s..t, deriv (fun v ↦ exp (rho b d s v)) u) =
      ∫ u in s..t, d u * exp (rho b d s u) - b u * exp (rho b d s u) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hd.sub hb).ae_hasDerivAt_integral] with x hx hxt
    have hh : HasDerivAt (rho b d s) (d x - b x) x :=
      hx (uIoc_subset_uIcc hxt) s left_mem_uIcc
    rw [hh.exp.deriv]
    ring
  rw [hInt, intervalIntegral.integral_sub (hd.mul_continuousOn hE.continuousOn)
    (hb.mul_continuousOn hE.continuousOn)] at he
  change deathIntegral b d s t - birthIntegral b d s t = _ at he
  rw [show rho b d s s = 0 by simp [rho], exp_zero] at he
  linarith

private def family (p q : ℝ) : ℕ → ℝ
  | 0 => 1 - p
  | n + 1 => p * (1 - q) * q ^ n

private lemma family_eq (hb : IntervalIntegrable b volume s t)
    (hd : IntervalIntegrable d volume s t)
    (hφ : 0 ≤ birthIntegral b d s t) :
    prob b d s t = family (1 / (exp (rho b d s t) + birthIntegral b d s t))
      (birthIntegral b d s t / (exp (rho b d s t) + birthIntegral b d s t)) := by
  have h := deathIntegral_identity hb hd
  have hp : 0 < exp (rho b d s t) + birthIntegral b d s t := by positivity
  have hα : extinctionProb b d s t = 1 - 1 / (exp (rho b d s t) + birthIntegral b d s t) := by
    rw [extinctionProb, h]
    field_simp
    linarith
  funext n
  cases n <;> simp [prob, family, hα, geomRatio, h]

private lemma family_pgf {p q z : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n ↦ family p q n * z ^ n) (1 - p + p * (1 - q) * z / (1 - q * z)) := by
  have hn : q * z < 1 := (mul_le_of_le_one_right hq hz.2).trans_lt hq'
  have hg := (hasSum_geometric_of_lt_one (mul_nonneg hq hz.1) hn).mul_left (p * (1 - q) * z)
  refine (hasSum_nat_add_iff' 1).1 ?_
  convert hg using 1
  · funext n
    simp only [family, pow_succ, mul_pow]
    ring
  · simp only [sum_range_one, family, pow_zero, mul_one, div_eq_mul_inv]
    ring

private lemma hasSum_convolution {f g : ℕ → ℝ} {u v : ℝ} (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (fun n ↦ ∑ ij ∈ antidiagonal n, f ij.1 * g ij.2) (u * v) := by
  have hs := summable_mul_of_summable_norm hf.summable.norm hg.summable.norm
  rw [← hf.tsum_eq, ← hg.tsum_eq, hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable hs]
  exact (summable_sum_mul_antidiagonal_of_summable_mul hs).hasSum

private lemma hasSum_series_pow {f : PowerSeries ℝ} {u z : ℝ}
    (hf : HasSum (fun n ↦ PowerSeries.coeff n f * z ^ n) u) (y : ℕ) :
    HasSum (fun n ↦ PowerSeries.coeff n (f ^ y) * z ^ n) (u ^ y) := by
  induction y with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [hn]
  | succ y ih =>
    rw [pow_succ, pow_succ]
    refine (hasSum_convolution ih hf).congr_fun fun n ↦ ?_
    rw [PowerSeries.coeff_mul, sum_mul]
    apply sum_congr rfl
    intro ij hij
    rw [← mem_antidiagonal.mp hij, pow_add]
    ring

/-- For birth and death rates integrable on the interval `s..t`, nonnegative birth integral `φ`
(in particular for nonnegative birth rates), `y` natural founders and `0 ≤ z ≤ 1`, the
transition series sums to `(1 - (1-z)/(ψ+(1-z)φ))^y`, where `ψ = exp(ρ)`. At `z=1` this
also proves normalization. Nonnegativity of both rates gives nonnegative coefficients.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, (27)–(28). -/
theorem hasSum_transitionProb_pgf (hb : IntervalIntegrable b volume s t)
    (hd : IntervalIntegrable d volume s t) (hφ : 0 ≤ birthIntegral b d s t)
    (y : ℕ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n ↦ transitionProb b d s t y n * z ^ n)
      ((1 - (1 - z) / (exp (rho b d s t) + (1 - z) * birthIntegral b d s t)) ^ y) := by
  apply hasSum_series_pow
  simp only [PowerSeries.coeff_mk, family_eq hb hd hφ]
  set ψ := exp (rho b d s t)
  set φ := birthIntegral b d s t
  have hψ : 0 < ψ := Real.exp_pos _
  have hD : 0 < ψ + φ := by linarith
  have hq : φ / (ψ + φ) < 1 := (div_lt_one hD).2 (by linarith)
  have hq0 := div_nonneg hφ hD.le
  convert family_pgf (p := 1 / (ψ + φ)) hq0 hq hz using 1
  have hz' : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  have h1 : 0 < ψ + (1 - z) * φ := by positivity
  rw [show 1 - φ / (ψ + φ) * z = (ψ + (1 - z) * φ) / (ψ + φ) by field_simp; ring]
  field_simp [hD.ne', h1.ne']
  ring

private structure MomentSums (f : PowerSeries ℝ) (m v : ℝ) : Prop where
  mass : HasSum (fun n ↦ PowerSeries.coeff n f) 1
  first : HasSum (fun n : ℕ ↦ n * PowerSeries.coeff n f) m
  second : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * PowerSeries.coeff n f) (v + m ^ 2)

private theorem MomentSums.mul {f g : PowerSeries ℝ} {m v a c : ℝ}
    (hf : MomentSums f m v) (hg : MomentSums g a c) : MomentSums (f * g) (m + a) (v + c) := by
  constructor
  · simpa only [PowerSeries.coeff_mul, one_mul] using hasSum_convolution hf.mass hg.mass
  · have h := (hasSum_convolution hf.first hg.mass).add (hasSum_convolution hf.mass hg.first)
    convert h using 1
    · funext n
      simp only [PowerSeries.coeff_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro ij hij
      rw [← mem_antidiagonal.mp hij]
      push_cast
      ring
    · ring
  · have h := ((hasSum_convolution hf.second hg.mass).add
      ((hasSum_convolution hf.first hg.first).mul_left 2)).add
        (hasSum_convolution hf.mass hg.second)
    convert h using 1
    · funext n
      simp only [PowerSeries.coeff_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro ij hij
      rw [← mem_antidiagonal.mp hij]
      push_cast
      ring
    · ring

private theorem MomentSums.pow {f : PowerSeries ℝ} {m v : ℝ} (h : MomentSums f m v) (y : ℕ) :
    MomentSums (f ^ y) (y * m) (y * v) := by
  induction y with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    constructor
    · simpa [PowerSeries.coeff_one] using (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
    · refine hasSum_zero.congr_fun fun n ↦ ?_
      by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
    · simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
      refine hasSum_zero.congr_fun fun n ↦ ?_
      by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
  | succ y ih => simpa [pow_succ, add_mul] using ih.mul h

private theorem family_moments (p : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    MomentSums (PowerSeries.mk (family p q)) (p / (1 - q)) (p * (1 + q - p) / (1 - q) ^ 2) := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq]
  have h0 := hasSum_geometric_of_lt_one hq hq'
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_pow_mul_geometric_of_norm_lt_one 2 hn
  have hnz : 1 - q ≠ 0 := (sub_pos.mpr hq').ne'
  constructor
  · simpa [PowerSeries.coeff_mk, hnz] using family_pgf (p := p) hq hq' (z := 1) (by simp)
  · refine (hasSum_nat_add_iff' 1).1 ?_
    convert (h1.add h0).mul_left (p * (1 - q)) using 1
    · funext n
      simp [family]
      ring
    · simp [family]
      field_simp
      ring
  · refine (hasSum_nat_add_iff' 1).1 ?_
    convert ((h2.add (h1.mul_left 2)).add h0).mul_left (p * (1 - q)) using 1
    · funext n
      simp [family]
      ring
    · norm_num [family, Finset.sum_range_succ, Nat.stirlingSecond]
      field_simp
      ring

private lemma transition_moments (hb : IntervalIntegrable b volume s t)
    (hd : IntervalIntegrable d volume s t) (hφ : 0 ≤ birthIntegral b d s t) (y : ℕ) :
    MomentSums ((PowerSeries.mk (prob b d s t)) ^ y)
      (y / exp (rho b d s t)) (y * (exp (rho b d s t) + 2 * birthIntegral b d s t - 1) /
        exp (rho b d s t) ^ 2) := by
  rw [family_eq hb hd hφ]
  set ψ := exp (rho b d s t)
  set φ := birthIntegral b d s t
  have hψ : 0 < ψ := Real.exp_pos _
  have hD : 0 < ψ + φ := by linarith
  have hq := (div_lt_one hD).2 (show φ < ψ + φ by linarith)
  have h := (family_moments (1 / (ψ + φ)) (div_nonneg hφ hD.le) hq).pow y
  have hsub : 1 - φ / (ψ + φ) = ψ / (ψ + φ) := by field_simp; ring
  rw [hsub] at h
  convert h using 1 <;> field_simp

/-- For any natural initial count `y`, integrable per-capita rates on the interval `s..t` and
nonnegative birth integral `φ`, the first moment of the transition masses equals `y/exp(ρ)`.
For nonnegative rates and `s ≤ t` this is the conditional mean population.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, Proposition 1, (32). -/
theorem hasSum_transitionProb_mean (hb : IntervalIntegrable b volume s t)
    (hd : IntervalIntegrable d volume s t) (hφ : 0 ≤ birthIntegral b d s t) (y : ℕ) :
    HasSum (fun n : ℕ ↦ n * transitionProb b d s t y n) (y / exp (rho b d s t)) :=
  (transition_moments hb hd hφ y).first

/-- For natural `y`, rates integrable on `s..t` and nonnegative birth integral `φ`, the sum
of the squared deviations from `y/ψ`, weighted by the transition masses, is
`y(ψ+2φ-1)/ψ²`, where `ψ = exp(ρ)`. For nonnegative rates and `s ≤ t` it is the variance.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, Proposition 1, (32). -/
theorem hasSum_transitionProb_variance (hb : IntervalIntegrable b volume s t)
    (hd : IntervalIntegrable d volume s t) (hφ : 0 ≤ birthIntegral b d s t) (y : ℕ) :
    HasSum (fun n : ℕ ↦ (n - y / exp (rho b d s t)) ^ 2 * transitionProb b d s t y n)
      (y * (exp (rho b d s t) + 2 * birthIntegral b d s t - 1) / exp (rho b d s t) ^ 2) := by
  have h := transition_moments hb hd hφ y
  set m : ℝ := y / exp (rho b d s t)
  convert (h.second.sub (h.first.mul_left (2 * m))).add (h.mass.mul_left (m ^ 2)) using 1
  · funext n
    unfold transitionProb
    ring
  · ring

/-- From `y` natural founders with nonnegative birth and death rates on `[s,∞)` and `s ≤ t`,
every mass at time `t` is nonnegative if the rates are integrable on `[s,t]`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, Proposition 1. -/
theorem transitionProb_nonneg (hb : IntervalIntegrable b volume s t)
    (hd : IntervalIntegrable d volume s t) (hb0 : ∀ u, s ≤ u → 0 ≤ b u)
    (hd0 : ∀ u, s ≤ u → 0 ≤ d u) (ht : s ≤ t) (y n : ℕ) : 0 ≤ transitionProb b d s t y n := by
  have hφ := birthIntegral_nonneg (d := d) hb0 ht
  have hB := deathIntegral_nonneg (b := b) hd0 ht
  have hD := deathIntegral_identity hb hd
  have hψ := exp_pos (rho b d s t)
  unfold transitionProb
  rw [PowerSeries.coeff_pow, family_eq hb hd hφ]
  refine sum_nonneg fun l _ ↦ prod_nonneg fun i _ ↦ ?_
  rw [PowerSeries.coeff_mk]
  have hden : 0 < exp (rho b d s t) + birthIntegral b d s t := by positivity
  cases l i with
  | zero => exact sub_nonneg.mpr ((div_le_one hden).2 (by linarith))
  | succ n =>
    apply mul_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr ((div_le_one hden).2 (by linarith))))
    exact pow_nonneg (div_nonneg hφ hden.le) _

/-- For integrable rates on `s..t`, nonnegative birth integral `φ`, and any natural initial
count `y`, the mass at zero is `(1 - 1/(exp(ρ)+φ))^y`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, Proposition 1, (31). -/
theorem transitionProb_extinction (hb : IntervalIntegrable b volume s t)
    (hd : IntervalIntegrable d volume s t) (hφ : 0 ≤ birthIntegral b d s t) (y : ℕ) :
    transitionProb b d s t y 0 = (1 - 1 / (exp (rho b d s t) + birthIntegral b d s t)) ^ y := by
  simp [transitionProb, PowerSeries.coeff_zero_eq_constantCoeff_apply, family_eq hb hd hφ, family]

/-- An explicit finite transition formula at natural state `n` from `y` founders, for rates
integrable on `s..t` with nonnegative birth integral `φ`. Sum over all allocations of `n`
individuals among the `y` families. With `D = exp(ρ)+φ`, each empty family contributes `1-1/D`,
and each family of size `k+1` contributes `exp(ρ)/D² (φ/D)^k`. Unlike a formula factoring
out `φ^n`, this also holds when `φ=0`, in particular at the initial time.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, Proposition 1, (27)–(31);
independent-family expansion derived here. -/
theorem transitionProb_eq_finite_sum (hb : IntervalIntegrable b volume s t)
    (hd : IntervalIntegrable d volume s t) (hφ : 0 ≤ birthIntegral b d s t) (y n : ℕ) :
    let ψ := exp (rho b d s t)
    let φ := birthIntegral b d s t
    let D := ψ + φ
    transitionProb b d s t y n = ∑ l ∈ finsuppAntidiag (range y) n, ∏ i ∈ range y,
      match l i with
      | 0 => 1 - 1 / D
      | k + 1 => ψ / D ^ 2 * (φ / D) ^ k := by
  dsimp only
  rw [transitionProb, PowerSeries.coeff_pow, family_eq hb hd hφ]
  refine sum_congr rfl fun l _ ↦ prod_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_mk]
  cases l i with
  | zero => rfl
  | succ k =>
    simp only [family]
    have hD : 0 < exp (rho b d s t) + birthIntegral b d s t := by positivity
    congr 1
    field_simp
    ring

private lemma coeff_family_pow (p q : ℝ) (k n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.mk (family p q)) ^ (k + 1)) =
      ∑ i ∈ range (k + 2), if i ≤ n then
        ((k + 1).choose i : ℝ) * (p - q) ^ i * (1 - p) ^ (k + 1 - i) *
          ((k + (n - i)).choose k : ℝ) * q ^ (n - i) else 0 := by
  let G := PowerSeries.rescale q (PowerSeries.mk 1 : PowerSeries ℝ)
  have hg (j : ℕ) : PowerSeries.coeff j G = q ^ j := by
    simp [G, PowerSeries.coeff_rescale]
  have hF : PowerSeries.mk (family p q) =
      (PowerSeries.C (p - q) * PowerSeries.X + PowerSeries.C (1 - p)) * G := by
    ext j
    rw [add_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    cases j with
    | zero => simp [family, hg, PowerSeries.coeff_zero_eq_constantCoeff_apply, G]
    | succ j => rw [PowerSeries.coeff_succ_X_mul, hg, hg]; simp [family, pow_succ]; ring
  have hgk (j : ℕ) : PowerSeries.coeff j (G ^ (k + 1)) = q ^ j * ((k + j).choose k : ℝ) := by
    simp only [G, ← map_pow, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_rescale,
      PowerSeries.coeff_mk]
  rw [hF, mul_pow, add_pow, Finset.sum_mul, map_sum]
  apply sum_congr rfl
  intro i _
  have hterm (u v : ℝ) (l j : ℕ) :
      (PowerSeries.C u * PowerSeries.X) ^ i * PowerSeries.C v ^ l * (j : PowerSeries ℝ) *
        G ^ (k + 1) = PowerSeries.C (u ^ i * v ^ l * j) * (PowerSeries.X ^ i * G ^ (k + 1)) := by
    push_cast
    simp only [mul_pow, map_mul, map_natCast, map_pow]
    ring
  rw [hterm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp [hgk] <;> ring

/-- For `k+1` founders and state `n`, with rates integrable on `s..t` and nonnegative birth
integral `φ`, put `D = exp(ρ)+φ`, `p = 1/D`, `q = φ/D`. The coefficient is the sum over
`0 ≤ i ≤ min(k+1,n)` of `choose(k+1,i)(p-q)^i(1-p)^(k+1-i) choose(k+n-i,k) q^(n-i)`.
This is the polynomial-times-negative-binomial expansion; it also covers `φ=0` without
using its reciprocal.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, Proposition 1, proof of (31). -/
theorem transitionProb_binomial (hb : IntervalIntegrable b volume s t)
    (hd : IntervalIntegrable d volume s t) (hφ : 0 ≤ birthIntegral b d s t) (k n : ℕ) :
    let D := exp (rho b d s t) + birthIntegral b d s t
    let p := 1 / D
    let q := birthIntegral b d s t / D
    transitionProb b d s t (k + 1) n = ∑ i ∈ range (k + 2), if i ≤ n then
      ((k + 1).choose i : ℝ) * (p - q) ^ i * (1 - p) ^ (k + 1 - i) *
        ((k + (n - i)).choose k : ℝ) * q ^ (n - i) else 0 := by
  dsimp only
  rw [transitionProb, family_eq hb hd hφ, coeff_family_pow]

/-- For locally interval-integrable rates on `[s,∞)` with nonnegative birth rate there,
if `exp(ρ)+φ` has a finite nonzero limit `L`, extinction from `y` founders tends to
`(1-1/L)^y`. This also applies when the two summands have finite limits adding to `L`.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §4, (33)–(34). -/
theorem tendsto_transitionProb_extinction (hb : ∀ t, s ≤ t → IntervalIntegrable b volume s t)
    (hd : ∀ t, s ≤ t → IntervalIntegrable d volume s t) (hp : ∀ u, s ≤ u → 0 ≤ b u)
    {L : ℝ} (hL : L ≠ 0)
    (hl : Tendsto (fun t ↦ exp (rho b d s t) + birthIntegral b d s t) atTop (𝓝 L)) (y : ℕ) :
    Tendsto (fun t ↦ transitionProb b d s t y 0) atTop (𝓝 ((1 - 1 / L) ^ y)) := by
  refine ((tendsto_const_nhds.sub (tendsto_const_nhds.div hl hL)).pow y).congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact (transitionProb_extinction (hb t ht) (hd t ht) (birthIntegral_nonneg hp ht) y).symm

/-- For locally interval-integrable rates on `[s,∞)` with nonnegative birth rate there,
if `exp(ρ)+φ` tends to infinity, extinction from `y` natural founders tends to one.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, §4, (34). -/
theorem tendsto_transitionProb_extinction_of_atTop
    (hb : ∀ t, s ≤ t → IntervalIntegrable b volume s t)
    (hd : ∀ t, s ≤ t → IntervalIntegrable d volume s t) (hp : ∀ u, s ≤ u → 0 ≤ b u)
    (hl : Tendsto (fun t ↦ exp (rho b d s t) + birthIntegral b d s t) atTop atTop) (y : ℕ) :
    Tendsto (fun t ↦ transitionProb b d s t y 0) atTop (𝓝 1) := by
  have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub hl.inv_tendsto_atTop).pow y
  simp only [sub_zero, one_pow] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  simpa only [one_div, Pi.inv_apply] using
    (transitionProb_extinction (hb t ht) (hd t ht) (birthIntegral_nonneg hp ht) y).symm

/-- For birth and death rates continuous on `[s,∞)` with nonnegative birth rate there,
the mean `m` from `y` founders has derivative `(b(t)-d(t)) m(t)` for every `t>s`.
Nonnegative death rates give the probabilistic interpretation.
Sources: Di Crescenzo and Spina, arXiv:1610.09297, (29)–(30). -/
theorem hasDerivAt_transitionProb_mean (hb : ContinuousOn b (Ici s)) (hd : ContinuousOn d (Ici s))
    (hp : ∀ u, s ≤ u → 0 ≤ b u) (ht : s < t) (y : ℕ) :
    let m := fun v ↦ ∑' n : ℕ, n * transitionProb b d s v y n
    HasDerivAt m ((b t - d t) * m t) t := by
  dsimp only
  have hm (u : ℝ) (hu : s ≤ u) : (∑' n : ℕ, n * transitionProb b d s u y n) =
      y * exp (-rho b d s u) := by
    rw [(hasSum_transitionProb_mean ((hb.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hu)
      ((hd.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hu) (birthIntegral_nonneg hp hu) y
      ).tsum_eq, Real.exp_neg, div_eq_mul_inv]
  rw [hm t ht.le]
  refine ((((hasDerivAt_rho hb hd ht).neg.exp).const_mul (y : ℝ)).congr_deriv
    (by simp only [Pi.neg_apply]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds ht] with u hu using hm u hu

end MathlibExt.Probability.InhomogeneousLinearBirthDeath
