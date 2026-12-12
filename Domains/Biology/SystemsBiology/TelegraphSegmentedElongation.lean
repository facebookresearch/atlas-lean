/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.Distributions.GammaConvolution
public import MathlibExt.Probability.Distributions.GammaMoments
public import MathlibExt.Probability.Moments.AffineJumpBalance
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A telegraph promoter followed by a segmented elongation chain

The promoter is coordinate zero, segments are numbered from one, and the mature RNA
coordinate follows the last segment. Transfers are first order, without exclusion or pausing.
-/

@[expose] public section

open Finset Filter Topology

namespace TelegraphElongation

/-- **Rates of the low-traffic telegraph model.** Activation, forward motion, and mature RNA
clearance have positive rates; inactivation, initiation, and premature detachment have
nonnegative rates. The same forward and detachment rates apply on each segment.

Sources: Filatova, Popović and Grima (2021), §2.1, https://doi.org/10.1007/s11538-020-00827-7. -/
structure Rates where
  /-- Inactive-to-active switching rate, strictly positive.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  su : ℝ
  /-- Active-to-inactive switching rate, nonnegative.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  sb : ℝ
  /-- Initiation rate per active promoter, nonnegative.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  r : ℝ
  /-- Forward transfer or termination rate per bound polymerase, strictly positive.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  k : ℝ
  /-- Premature detachment rate per bound polymerase, nonnegative.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  d : ℝ
  /-- Degradation rate per mature RNA, strictly positive.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  dm : ℝ
  /-- Activation does not vanish: `0 < su`.
Sources: Filatova, Popović and Grima (2021), Proposition 2 (the ratio `sb / su`). -/
  su_pos : 0 < su
  /-- Inactivation may vanish in the constitutive model: `0 ≤ sb`.
Sources: Filatova, Popović and Grima (2021), §2.3, constitutive limit. -/
  sb_nonneg : 0 ≤ sb
  /-- Initiation has nonnegative intensity: `0 ≤ r`.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  r_nonneg : 0 ≤ r
  /-- The forward rate is positive: `0 < k`.
Sources: Filatova, Popović and Grima (2021), Proposition 1 (the ratio `r / k`). -/
  k_pos : 0 < k
  /-- Detachment may vanish: `0 ≤ d`.
Sources: Filatova, Popović and Grima (2021), §2.1 and Eq. (10). -/
  d_nonneg : 0 ≤ d
  /-- The mature RNA lifetime is finite: `0 < dm`.
Sources: Filatova, Popović and Grima (2021), Proposition 1 (the ratio `r / dm`). -/
  dm_pos : 0 < dm

namespace Rates

variable (P : Rates)

/-- **Exit rate.** For a chain of `L` segments, coordinate zero has relaxation rate `su + sb`,
coordinates `1, …, L` have exit rate `k + d`, and coordinate `L + 1` has exit rate `dm`.
The function takes the last value also beyond the chain.

Sources: Filatova, Popović and Grima (2021), §2.2, Eq. (6). -/
noncomputable def loss (L i : ℕ) : ℝ :=
  if i = 0 then P.su + P.sb else if i ≤ L then P.k + P.d else P.dm

/-- **Downstream input coefficient.** The promoter receives no input from a previous
coordinate, the first segment receives initiation at rate `r` per active promoter, and all
subsequent coordinates receive forward transfers at rate `k` per particle on the predecessor.

Sources: Filatova, Popović and Grima (2021), §2.2, Eqs. (3) and (6). -/
noncomputable def gain : ℕ → ℝ
  | 0 => 0
  | 1 => P.r
  | _ + 2 => P.k

/-- **Stationary concentration profile.** Write `η = su / (su + sb)` and `μ = k / (k + d)`.
The profile for `L` segments is `η` at the promoter, `η (r / k) μ^i` on segments
`1 ≤ i ≤ L`, and `η (r / dm) μ^L` at the mature species (and on the unused indices beyond it).

Sources: Filatova, Popović and Grima (2021), Proposition 1, Eqs. (2a–c). -/
noncomputable def profile (L i : ℕ) : ℝ :=
  let η := P.su / (P.su + P.sb)
  let μ := P.k / (P.k + P.d)
  if i = 0 then η else if i ≤ L then η * (P.r / P.k) * μ ^ i
  else η * (P.r / P.dm) * μ ^ L

private theorem loss_pos (L i : ℕ) : 0 < P.loss L i := by
  unfold loss
  split_ifs
  · exact add_pos_of_pos_of_nonneg P.su_pos P.sb_nonneg
  · exact add_pos_of_pos_of_nonneg P.k_pos P.d_nonneg
  · exact P.dm_pos

private theorem feed_profile {L : ℕ} (hL : 0 < L) (i : ℕ) (hi : i ≤ L) :
    P.gain (i + 1) * P.profile L i = P.loss L (i + 1) * P.profile L (i + 1) := by
  have hk := P.k_pos.ne'
  have hp := (add_pos_of_pos_of_nonneg P.k_pos P.d_nonneg).ne'
  have hm := P.dm_pos.ne'
  cases i with
  | zero =>
    simp [gain, profile, loss, Nat.succ_le_of_lt hL]
    field_simp [hk, hp]
  | succ i =>
    by_cases h : i + 2 ≤ L
    · simp [gain, profile, loss, hi, h, pow_succ]
      field_simp [hk, hp]
    · have e : L = i + 1 := by omega
      subst L
      simp [gain, profile, loss, pow_succ]
      field_simp [hk, hp, hm]

/-- **Solution of the stationary mean equations.** For a nonempty chain (`0 < L`), let
`m` satisfy activation/inactivation balance at zero and input equals loss at each of the
`L` segments and at the mature species. On all these coordinates `m` is the profile of
Proposition 1. Indices beyond the mature species are neither constrained nor compared.

Sources: Filatova, Popović and Grima (2021), Proposition 1, Eqs. (2)–(3). -/
theorem eq_profile_of_balance {L : ℕ} (hL : 0 < L) (m : ℕ → ℝ)
    (hzero : P.su * (1 - m 0) - P.sb * m 0 = 0)
    (hstep : ∀ i ≤ L, P.gain (i + 1) * m i = P.loss L (i + 1) * m (i + 1)) :
    ∀ i ≤ L + 1, m i = P.profile L i := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [profile]
    apply (eq_div_iff (add_pos_of_pos_of_nonneg P.su_pos P.sb_nonneg).ne').2
    linarith only [hzero]
  | succ i ih =>
    intro hi
    have hi' : i ≤ L := by omega
    apply mul_left_cancel₀ (P.loss_pos L (i + 1)).ne'
    rw [← hstep i hi', ih (by omega), P.feed_profile hL i hi']

/-- **Total nascent mean and its removable singularity.** For `L` segments, the sum of their
profile values is `η (r/k) μ (1-μ^L)/(1-μ)` if `d > 0`, and `η (r/k) L` if `d = 0`.
The empty sum for `L = 0` is zero. The endpoint is stated separately because `μ = 1` there.

Sources: Filatova, Popović and Grima (2021), §2, Eq. (10), summed from Eq. (2b). -/
theorem sum_segment_profile (L : ℕ) :
    let η := P.su / (P.su + P.sb)
    let μ := P.k / (P.k + P.d)
    (∑ i ∈ range L, P.profile L (i + 1)) =
      if P.d = 0 then η * (P.r / P.k) * L
      else η * (P.r / P.k) * μ * ((1 - μ ^ L) / (1 - μ)) := by
  dsimp only
  let μ := P.k / (P.k + P.d)
  let A := (P.su / (P.su + P.sb)) * (P.r / P.k)
  calc _ = ∑ i ∈ range L, (A * μ) * μ ^ i := by
          apply sum_congr rfl
          intro i hi
          simp [profile, A, μ, Nat.succ_le_of_lt (mem_range.mp hi), pow_succ]
          ring
       _ = (A * μ) * ∑ i ∈ range L, μ ^ i := (mul_sum ..).symm
       _ = _ := by
          split_ifs with hd
          · simp [A, μ, hd, P.k_pos.ne']
          · have hμ : μ < 1 := (div_lt_one (add_pos_of_pos_of_nonneg P.k_pos P.d_nonneg)).2
                (lt_add_of_pos_right _ (lt_of_le_of_ne P.d_nonneg (Ne.symm hd)))
            rw [geom_sum_eq hμ.ne L, ← neg_div_neg_eq (μ ^ L - 1) (μ - 1), neg_sub, neg_sub]

/-- **Vanishing-detachment limit.** With fixed activation, switching, initiation and forward
rates and a fixed number `L` of segments, the finite sum of segment means tends to
`η (r/k) L` as the detachment rate tends to zero. No quotient by `1 - μ` is needed.

Sources: Filatova, Popović and Grima (2021), Eqs. (2b) and (10); continuity derived here. -/
theorem tendsto_segment_sum (L : ℕ) :
    Tendsto (fun d : ℝ => ∑ i ∈ range L,
      (P.su / (P.su + P.sb)) * (P.r / P.k) * (P.k / (P.k + d)) ^ (i + 1)) (𝓝 0)
      (𝓝 ((P.su / (P.su + P.sb)) * (P.r / P.k) * L)) := by
  have hc : ContinuousAt (fun d : ℝ => ∑ i ∈ range L,
    (P.su / (P.su + P.sb)) * (P.r / P.k) * (P.k / (P.k + d)) ^ (i + 1)) 0 := by
    fun_prop (disch := simp [P.k_pos.ne'])
  simpa [P.k_pos.ne', mul_comm] using hc.tendsto

/-- **Propagation of promoter noise.** On the grid of pairs of coordinates, set `w 0 0 = 1`.
On an axis each downstream step multiplies by the downstream loss divided by the sum of the
two losses. In the interior, take the weighted average of the two predecessor values, using
the respective loss rates as weights. For `i,j > 0` inside the chain, `w i j` includes the
factor `α` outside the paper's `fᵢⱼ`. This finite recurrence has no singularity at `2α = 1`.

Sources: Filatova, Popović and Grima (2021), Proposition 2 and Appendix B, Eqs. (B.24), (B.28). -/
noncomputable def weight (P : Rates) (L : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | i + 1, 0 => P.loss L (i + 1) * P.weight L i 0 / (P.loss L (i + 1) + P.loss L 0)
  | 0, j + 1 => P.loss L (j + 1) * P.weight L 0 j / (P.loss L 0 + P.loss L (j + 1))
  | i + 1, j + 1 =>
      (P.loss L (i + 1) * P.weight L i (j + 1) + P.loss L (j + 1) * P.weight L (i + 1) j) /
        (P.loss L (i + 1) + P.loss L (j + 1))
termination_by i j => i + j

/-- **Intrinsic diagonal term.** For any real profile `m`, the entry is `m i` when
`i = j` and `i ≠ 0`, and zero otherwise; zero is the promoter coordinate.

Sources: Filatova, Popović and Grima (2021), Proposition 2, Eqs. (4a), (4d), (4f). -/
noncomputable def shot (m : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = j ∧ i ≠ 0 then m i else 0

/-- **Promoter contribution.** At indices `i,j` for a chain of `L` segments this is
`mᵢ mⱼ (sb/su) wᵢⱼ`, with the stationary concentration and propagation profiles.

Sources: Filatova, Popović and Grima (2021), Proposition 2, Eqs. (4a–f). -/
noncomputable def extra (L i j : ℕ) : ℝ :=
  P.profile L i * P.profile L j * (P.sb / P.su) * P.weight L i j

/-- **Exact covariance profile.** For `m` the stationary concentration profile, the entry for
coordinates `i,j` is `mᵢ mⱼ (sb/su) wᵢⱼ` plus `mᵢ` if the coordinates coincide at a
nonpromoter species. The promoter itself has no Poisson diagonal term. The physical indices
are zero through `L+1`, with `L ≥ 1`.

Sources: Filatova, Popović and Grima (2021), Proposition 2, Eqs. (4a–f) and Appendix B. -/
noncomputable def covProfile (L i j : ℕ) : ℝ :=
  shot (P.profile L) i j + P.extra L i j

/-- **Jump-noise entries at the stationary profile.** On the diagonal the promoter contributes
the sum of the two switching intensities; for every other coordinate, add its inward and
outward fluxes. A transfer between neighboring nonpromoter species contributes its negative
flux to both off-diagonal entries. Initiation does not remove the promoter, so contributes
no off-diagonal entry. The physical indices are zero through `L+1`, with `L ≥ 1`.

Sources: Filatova, Popović and Grima (2021), §2.1 and §2.2, Eqs. (1), (5), (7). -/
noncomputable def jumpNoise (L i j : ℕ) : ℝ :=
  let m := P.profile L
  (if i = j then
    if i = 0 then P.sb * m 0 + P.su * (1 - m 0)
    else P.gain i * m (i - 1) + P.loss L i * m i
  else 0) - P.gain i * shot m (i - 1) j - P.gain j * shot m i (j - 1)

private theorem extra_balance {L : ℕ} (hL : 0 < L) (i j : ℕ) (hi : i ≤ L + 1)
    (hj : j ≤ L + 1) :
    (P.loss L i + P.loss L j) * P.extra L i j =
      P.gain i * P.extra L (i - 1) j + P.gain j * P.extra L i (j - 1) +
        (if i = 0 ∧ j = 0 then P.sb * P.profile L 0 + P.su * (1 - P.profile L 0) else 0) := by
  have hn (a b : ℕ) := (add_pos (P.loss_pos L a) (P.loss_pos L b)).ne'
  have hz : P.gain 0 = 0 := rfl
  have cancel (a b t v : ℝ) (h : a + b ≠ 0) : (a + b) * (t * (v / (a + b))) = t * v := by
    field_simp
  cases i with
  | zero =>
    cases j with
    | zero =>
      have hs := (add_pos_of_pos_of_nonneg P.su_pos P.sb_nonneg).ne'
      simp [extra, weight, gain, profile, loss]
      field_simp [hs, P.su_pos.ne'] <;> ring
    | succ j =>
      have f := P.feed_profile hL j (by omega)
      simp [extra, hz, weight, cancel _ _ _ _ (hn 0 (j + 1))]
      linear_combination (P.profile L 0 * (P.sb / P.su) * P.weight L 0 j) * -f
  | succ i =>
    have f := P.feed_profile hL i (by omega)
    cases j with
    | zero =>
      simp [extra, hz, weight, cancel _ _ _ _ (hn (i + 1) 0)]
      linear_combination (P.profile L 0 * (P.sb / P.su) * P.weight L i 0) * -f
    | succ j =>
      have g := P.feed_profile hL j (by omega)
      simp only [extra, Nat.succ_ne_zero, false_and, ite_false, add_zero, Nat.succ_sub_one]
      rw [weight, cancel _ _ _ _ (hn (i + 1) (j + 1))]
      linear_combination (P.profile L (j + 1) * (P.sb / P.su) * P.weight L i (j + 1)) * -f +
        (P.profile L (i + 1) * (P.sb / P.su) * P.weight L (i + 1) j) * -g

private theorem cov_balance {L : ℕ} (hL : 0 < L) (i j : ℕ) (hi : i ≤ L + 1)
    (hj : j ≤ L + 1) :
    (P.loss L i + P.loss L j) * P.covProfile L i j =
      P.gain i * P.covProfile L (i - 1) j + P.gain j * P.covProfile L i (j - 1) +
        P.jumpNoise L i j := by
  have e := P.extra_balance hL i j hi hj
  unfold covProfile jumpNoise
  dsimp only
  by_cases h : i = j
  · subst j
    cases i with
    | zero => simpa [shot, gain] using e
    | succ i =>
      have f := P.feed_profile hL i (by omega)
      simp only [shot, if_pos rfl, Nat.succ_ne_zero, not_false_eq_true, and_self,
        if_true, if_false, false_and, add_zero, Nat.succ_sub_one] at e ⊢
      linear_combination e - f
  · have h' : ¬(i = 0 ∧ j = 0) := fun k => h (k.1.trans k.2.symm)
    simp only [shot, h, false_and, if_false, zero_add, h', add_zero] at e ⊢
    linear_combination e

/-- **Unique solution of the entrywise Lyapunov equation.** With `L ≥ 1` segments, an array
`C` satisfies `J C + C Jᵀ + D = 0` on the physical square if and only if every entry there is
the covariance profile. Here `J` has diagonal `-loss i` and subdiagonal `gain i`, and `D`
is the jump-noise array. No symmetry assumption on the candidate is needed. A predecessor
at zero is read using natural subtraction and has coefficient zero.

Sources: Filatova, Popović and Grima (2021), Proposition 2, Eqs. (4)–(7), Appendix B. -/
theorem balance_iff_covProfile {L : ℕ} (hL : 0 < L) (C : ℕ → ℕ → ℝ) :
    (∀ i j, i ≤ L + 1 → j ≤ L + 1 → (P.loss L i + P.loss L j) * C i j =
      P.gain i * C (i - 1) j + P.gain j * C i (j - 1) + P.jumpNoise L i j) ↔
      ∀ i j, i ≤ L + 1 → j ≤ L + 1 → C i j = P.covProfile L i j := by
  constructor
  · intro h i j hi hj
    suffices aux : ∀ s a b, a + b = s → a ≤ L + 1 → b ≤ L + 1 → C a b = P.covProfile L a b by
      exact aux _ i j rfl hi hj
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro a b hab ha hb
      apply mul_left_cancel₀ (add_pos (P.loss_pos L a) (P.loss_pos L b)).ne'
      rw [h a b ha hb, P.cov_balance hL a b ha hb]
      congr 2
      · by_cases hz : a = 0
        · simp [hz, gain]
        · rw [ih (a - 1 + b) (by omega) (a - 1) b rfl (by omega) hb]
      · by_cases hz : b = 0
        · simp [hz, gain]
        · rw [ih (a + (b - 1)) (by omega) a (b - 1) rfl ha (by omega)]
  · intro h i j hi hj
    rw [h i j hi hj, h (i - 1) j (by omega) hj, h i (j - 1) hi (by omega)]
    exact P.cov_balance hL i j hi hj

/-- **Promoter correlations along the chain.** For `L ≥ 1` the covariance weight between the
promoter and segment `i`, `1 ≤ i ≤ L`, is `α^i`, where `α = (k+d)/(k+d+su+sb)`. At the
mature species the weight is `θ α^L`, where `θ = dm/(dm+su+sb)`. At the promoter it is one.

Sources: Filatova, Popović and Grima (2021), Proposition 2, Eqs. (4a–c). -/
theorem promoter_weights (L : ℕ) :
    let α := (P.k + P.d) / ((P.su + P.sb) + (P.k + P.d))
    let θ := P.dm / ((P.su + P.sb) + P.dm)
    (∀ i ≤ L, P.weight L 0 i = α ^ i) ∧ P.weight L 0 (L + 1) = θ * α ^ L := by
  dsimp only
  have h (i : ℕ) : i ≤ L → P.weight L 0 i =
      ((P.k + P.d) / ((P.su + P.sb) + (P.k + P.d))) ^ i := by
    induction i with
    | zero => simp [weight]
    | succ i ih =>
      intro hi
      rw [weight, ih (by omega), pow_succ]
      simp [loss, hi]
      ring
  refine ⟨h, ?_⟩
  rw [weight, h L le_rfl]
  simp [loss]
  ring

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **Defective law of the completion time.** For `n+1` segments, take one exponential holding
time of rate `k+d` per segment. At each exit a forward jump is selected with probability
`k/(k+d)` independently of the holding time. An unsuccessful path contributes no mass. Thus
one segment gives the scaled exponential measure; each further segment convolves with one
exponential waiting time and scales by the forward probability again.

Sources: Filatova, Popović and Grima (2021), Appendix A, Eqs. (A.4)–(A.5), non-pausing case. -/
noncomputable def completionLaw (P : Rates) : ℕ → Measure ℝ
  | 0 => ENNReal.ofReal (P.k / (P.k + P.d)) • expMeasure (P.k + P.d)
  | n + 1 => ENNReal.ofReal (P.k / (P.k + P.d)) • (P.completionLaw n ∗ expMeasure (P.k + P.d))

/-- **Completion probability times Erlang law.** With `n+1` segments and exit rate `k+d`, the
completion-time subprobability measure is the probability `μ^(n+1)` times the Erlang law of
shape `n+1` and rate `k+d`, where `μ = k/(k+d)`. Premature detachment is allowed to vanish.

Sources: Filatova, Popović and Grima (2021), §2.1 and Appendix A, non-pausing specialization. -/
theorem completionLaw_eq (n : ℕ) : P.completionLaw n =
    (ENNReal.ofReal (P.k / (P.k + P.d))) ^ (n + 1) • gammaMeasure (n + 1) (P.k + P.d) := by
  have ha := add_pos_of_pos_of_nonneg P.k_pos P.d_nonneg
  letI := isProbabilityMeasure_expMeasure ha
  induction n with
  | zero => simp [completionLaw, expMeasure]
  | succ n ih =>
    rw [completionLaw, ih, Measure.conv_smul_left, gammaMeasure_natCast_add_one_conv_expMeasure n ha,
      smul_smul, pow_succ' _ (n + 1)]
    push_cast
    ring_nf

/-- **Elongation statistics conditional on completion.** Let `L = n+1`, `a = k+d`, and let
`T` have the completion-time measure normalized by its mass. The mass is `(k/a)^L`, the
conditional mean is `L/a`, and the ratio of the conditional standard deviation to the mean
is `1/√L`. The rates encoded in `P` give `k > 0`, `d ≥ 0`, so conditioning is well defined.

Sources: Filatova, Popović and Grima (2021), §2.1, Fig. 1 and Appendix A (non-pausing case). -/
theorem elongation_statistics (n : ℕ) :
    let T := P.completionLaw n
    let Q := (T Set.univ)⁻¹ • T
    let L : ℝ := n + 1
    T Set.univ = ENNReal.ofReal (P.k / (P.k + P.d)) ^ (n + 1) ∧
      ∫ x, x ∂Q = L / (P.k + P.d) ∧
      Real.sqrt (variance id Q) / (∫ x, x ∂Q) = 1 / Real.sqrt L := by
  let a := P.k + P.d
  let b := (ENNReal.ofReal (P.k / a)) ^ (n + 1)
  let L : ℝ := n + 1
  have ha : 0 < a := add_pos_of_pos_of_nonneg P.k_pos P.d_nonneg
  have hL : 0 < L := by dsimp [L]; positivity
  letI := isProbabilityMeasure_gammaMeasure hL ha
  have hmass : P.completionLaw n Set.univ = b := by
    rw [P.completionLaw_eq]
    change b * gammaMeasure L a Set.univ = b
    simp
  have hb : b ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (div_pos P.k_pos ha))
  have htop : b ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hcond : (P.completionLaw n Set.univ)⁻¹ • P.completionLaw n = gammaMeasure L a := by
    rw [hmass, P.completionLaw_eq]
    change b⁻¹ • b • gammaMeasure L a = _
    rw [smul_smul, ENNReal.inv_mul_cancel hb htop, one_smul]
  dsimp only
  rw [hcond]
  refine ⟨hmass, integral_id_gammaMeasure hL ha, ?_⟩
  rw [variance_id_gammaMeasure hL ha, integral_id_gammaMeasure hL ha, Real.sqrt_div hL.le,
    Real.sqrt_sq ha.le, div_div_div_cancel_right₀ ha.ne', Real.sqrt_div_self']

end Rates

end TelegraphElongation
