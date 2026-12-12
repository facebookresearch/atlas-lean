/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.KilledBirthDeathPotential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The best class until the next click of the tournament ratchet

The upward and downward rates depend only on the current best-class count. At zero the old
class is lost: the calculation stops rather than restarting at the new best class.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace TournamentRatchet

/-- A tournament mutation–selection equilibrium is a nonnegative sequence of masses summing
to one, satisfying `m(pₖ − pₖ₋₁) = s pₖ (1 − pₖ − 2 ∑_{r<k} pᵣ)` at each natural `k`,
with the predecessor mass at zero set to zero. The parameters are real.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3, §2.1,
(2.2), (2.4) and (2.5). -/
def IsEquilibrium (m s : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ HasSum p 1 ∧ ∀ k, m * (p k - (if k = 0 then 0 else p (k - 1))) =
    s * p k * (1 - p k - 2 * ∑ r ∈ range k, p r)

/-- In a tournament equilibrium with positive selection rate and positive mass of class zero,
that mass is `1 − m/s` and the mutation–selection ratio is strictly below one.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
§2.1, following (2.4). -/
theorem equilibrium_bestClass {m s : ℝ} {p : ℕ → ℝ} (h : IsEquilibrium m s p)
    (hs : 0 < s) (hp : 0 < p 0) : p 0 = 1 - m / s ∧ m / s < 1 := by
  have h0 := h.2.2 0
  simp only [ite_true, sub_zero, sum_range_zero, mul_zero] at h0
  have hm : m = s * (1 - p 0) := (mul_right_cancel₀ hp.ne') (by nlinarith [h0] :
    m * p 0 = (s * (1 - p 0)) * p 0)
  have hdiv := (div_eq_iff hs.ne').2 (hm.trans (mul_comm _ _))
  rw [hdiv]; constructor <;> linarith

/-- The upward jump rate at count `i` is `i (1/2 + m/ρ)(1 − i/N)`: a neutral replacement or
one favored by tournament selection. It is a rate for `0 ≤ i ≤ N`, `N > 0`, `m ≥ 0`, `ρ > 0`;
the real expression uses zero for a quotient by zero.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Definition 2.1 and (3.2). -/
noncomputable def birth (N : ℕ) (m ρ : ℝ) (i : ℕ) : ℝ :=
  i * (1 / 2 + m / ρ) * (1 - i / (N : ℝ))

/-- The downward jump rate at count `i` is `i ((1 − i/N)/2 + m)`: a neutral replacement or
one mutation out of the class. It is a rate for `0 ≤ i ≤ N`, `N > 0`, `m ≥ 0`; division by
zero in the real expression gives zero.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Definition 2.1 and (3.1). -/
noncomputable def death (N : ℕ) (m : ℝ) (i : ℕ) : ℝ :=
  i * ((1 - i / (N : ℝ)) / 2 + m)

/-- With `ρ ≠ 0` the difference of the two rate expressions is
`i (m/ρ)(1 − ρ − i/N)`, for every natural count and population size and real `m`.
Sources: Derived from Igelbrink, González Casanova, Smadi and Wakolbinger,
arXiv:2306.00471v3, (3.1)–(3.2). -/
theorem drift {ρ : ℝ} (hρ : ρ ≠ 0) (N i : ℕ) (m : ℝ) :
    birth N m ρ i - death N m i = i * (m / ρ) * (1 - ρ - i / (N : ℝ)) := by
  unfold birth death
  field_simp [hρ]
  ring

private theorem fraction_le_one {N i : ℕ} (hi : i ≤ N) : (i : ℝ) / N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hi)

/-- With nonnegative `m` and `ρ`, the upward rate is nonnegative at every `i ≤ N`, including
the totalized value when `ρ = 0`.
Sources: Derived from Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
(3.2). -/
theorem birth_nonneg {N : ℕ} {m ρ : ℝ} (hm : 0 ≤ m) (hρ : 0 ≤ ρ) (i : ℕ) (hi : i ≤ N) :
    0 ≤ birth N m ρ i := by
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by norm_num) (div_nonneg hm hρ)))
    (sub_nonneg.mpr (fraction_le_one hi))

/-- With positive mutation rate, the downward rate is positive at every count `0 < i ≤ N`.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3, (3.1). -/
theorem death_pos {N : ℕ} {m : ℝ} (hm : 0 < m) (i : ℕ) (hi : 0 < i) (hN : i ≤ N) :
    0 < death N m i := by
  exact mul_pos (by exact_mod_cast hi) (add_pos_of_nonneg_of_pos
    (div_nonneg (sub_nonneg.mpr (fraction_le_one hN)) (by norm_num)) hm)

private theorem birth_top (N : ℕ) (m ρ : ℝ) : birth N m ρ N = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [birth]
  · simp [birth, (Nat.cast_pos.mpr hN).ne']

/-- The finite Green sum for extinction from `j` is the potential for the best-class birth
and death rates with cost one at each positive state. For `j ≤ N`, `m > 0` and `ρ > 0`, it
is the mean elapsed time until zero, not the number of jumps (see `meanExtinctionTime_eq`).
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3, (4.3)–(4.5). -/
noncomputable def meanExtinctionTime (N : ℕ) (m ρ : ℝ) (j : ℕ) : ℝ :=
  KilledBirthDeath.potential N (birth N m ρ) (death N m) (fun _ => 1) j

/-- For `m > 0`, `ρ > 0` and any of the `N + 1` possible initial counts, the integral of
the continuous-time hitting time of zero is the finite Green sum, embedded in `ℝ≥0∞`.
This includes `N = 0`, whose only initial count is already extinct.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
§3.1 and Lemma 4.1, (4.5). -/
theorem meanExtinctionTime_eq {N : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (j : Fin (N + 1)) :
    let Q := KilledBirthDeath.generator N (birth N m ρ) (death N m)
    let hQ : IsRateMatrix Q := KilledBirthDeath.isRateMatrix (birth_nonneg hm.le hρ.le)
      (fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · simp [death]
        · exact (death_pos hm i h hi).le)
    (∫⁻ ω, ctmcHittingTime Q j {0} ω ∂ctmcInputMeasure hQ) =
      ENNReal.ofReal (meanExtinctionTime N m ρ j) :=
  KilledBirthDeath.mean_hittingTime_zero (birth_nonneg hm.le hρ.le) (by simp [death])
    (death_pos hm) (birth_top N m ρ) j

/-- For `0 < m ≤ 1/2`, `0 < ρ` and `1 ≤ j ≤ L ≤ N` with `L ≤ (1−ρ)N`, the mean time
from `j` to zero is at least `j ∑_{n=j}^L 1/n`. Below this center the up-rate dominates
the down-rate, and the down-rate is at most the count itself.
Sources: Derived from Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
(3.1)–(3.2) and Lemma 4.1. -/
theorem meanExtinctionTime_lower {N L j : ℕ} {m ρ : ℝ} (hj : 0 < j) (hjL : j ≤ L)
    (hLN : L ≤ N) (hL : (L : ℝ) ≤ (1 - ρ) * N) (hm : 0 < m) (hm' : m ≤ 1 / 2)
    (hρ : 0 < ρ) :
    (j : ℝ) * (∑ n ∈ Icc j L, 1 / (n : ℝ)) ≤ meanExtinctionTime N m ρ j := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply le_trans _ (KilledBirthDeath.potential_lower hjL hLN
    (fun i _ hi => birth_nonneg hm.le hρ.le i hi) (death_pos hm) (fun i hi hiL => ?_))
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply sum_le_sum; intro n hn
    obtain ⟨hnj, hnL⟩ := mem_Icc.mp hn
    apply one_div_le_one_div_of_le (death_pos hm n (by omega) (by omega))
    have hx : 0 ≤ (n : ℝ) / N := by positivity
    calc death N m n = (n : ℝ) * ((1 - n / (N : ℝ)) / 2 + m) := rfl
         _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
         _ = _ := mul_one _
  · have hile : (i : ℝ) ≤ L := by exact_mod_cast hiL
    have hc : (i : ℝ) / N ≤ 1 - ρ := (div_le_iff₀ hNr).2 (hile.trans hL)
    apply sub_nonneg.mp
    rw [drift hρ.ne']
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hm.le hρ.le)) (sub_nonneg.mpr hc)

/-- The visit potential for target `n` and start `j` uses cost `λₙ + μₙ` at `n` and zero
elsewhere. For `0 < n ≤ N`, `j ≤ N`, `m > 0`, `ρ > 0`, it counts expected visits in the
embedded chain, including the first arrival (or the initial state when `j = n`).
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
(4.28), (4.31)–(4.37). -/
noncomputable def meanVisits (N : ℕ) (m ρ : ℝ) (j n : ℕ) : ℝ :=
  KilledBirthDeath.potential N (birth N m ρ) (death N m)
    (fun k => if k = n then birth N m ρ k + death N m k else 0) j

/-- For `m > 0`, `ρ > 0`, any starting count `j ≤ N` and positive target `n`, the sum of
the probabilities of visiting `n` at jump indices `0,1,…` exists and equals `meanVisits`.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3, §4.5. -/
theorem hasSum_meanVisits {N n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hn : 0 < n)
    (j : Fin (N + 1)) :
    let P := KilledBirthDeath.jumpChain (birth_nonneg (N := N) hm.le hρ.le) (death_pos hm)
    HasSum (fun t => ∑ k : Fin (N + 1), if k.val = n then P.matPow t j k else 0)
      (meanVisits N m ρ j n) :=
  KilledBirthDeath.hasSum_visits (birth_nonneg hm.le hρ.le) (death_pos hm) (birth_top N m ρ) hn j

/-- For `N ≥ 2`, `m > 0` and `1 ≤ j ≤ N`, when `ρ = 1 − 1/N` the equilibrium count is one
and the expected number of visits to one is exactly two, independently of the mutation rate.
Sources: Derived here from Igelbrink, González Casanova, Smadi and Wakolbinger,
arXiv:2306.00471v3, (3.1), (3.2), (4.31)–(4.35). -/
theorem meanVisits_equilibrium_one {N j : ℕ} {m : ℝ} (hN : 2 ≤ N) (hm : 0 < m)
    (hj : 0 < j) (hjN : j ≤ N) : meanVisits N m (1 - 1 / N) j 1 = 2 := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hρ : 0 < 1 - 1 / (N : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).2 hNr)
  have he := drift hρ.ne' N 1 m
  simp only [Nat.cast_one, sub_sub_cancel, sub_self, mul_zero, sub_eq_zero] at he
  have hd := death_pos (N := N) hm 1 (by decide) (by omega)
  unfold meanVisits
  rw [KilledBirthDeath.visits_one (death_pos hm) (birth_top ..) hj hjN, he]
  field_simp
  ring

/-- For a positive mutation-rate sequence tending to zero, take `ρₙ = 1 − 1/N` and start
at `N`. The ratio of the expected visits to the proposed scale `1/(mₙ(1−ρₙ))` tends to
zero, not one. Initial values `N < 2` do not affect the limit.
Sources: Derived here from the preceding finite identity; compare the return-count clause
of Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3, Theorem 3.4(a). -/
theorem equilibrium_one_ratio_tendsto_zero {m : ℕ → ℝ} (hm : ∀ᶠ N in atTop, 0 < m N)
    (hlim : Tendsto m atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => meanVisits N (m N) (1 - 1 / N) N 1 /
      (1 / (m N * (1 - (1 - 1 / (N : ℝ)))))) atTop (𝓝 0) := by
  have h := hlim.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply Tendsto.congr' (f₁ := fun N : ℕ => 2 * (m N * (N : ℝ)⁻¹)) _ (by simpa using h.const_mul 2)
  filter_upwards [eventually_ge_atTop 2, hm] with N hN hmN
  rw [meanVisits_equilibrium_one hN hmN (by omega) le_rfl]
  simp [div_eq_mul_inv]

/-- With `m = 1/√N`, `ρ = 1−1/N` and start `j = N`, the hypotheses of the polynomial
regime hold: `m → 0`, `Nm → ∞`, `Nm(1−ρ)² → 0`, and eventually `1/2 ≤ ρ < 1`. The center
is then exactly one, strictly below the starting count. The expected number of visits divided
by `1/(m(1−ρ))` tends to zero. Thus it cannot tend to one even without any rounding ambiguity.
Sources: Counterexample derived here from Igelbrink, González Casanova, Smadi and Wakolbinger,
arXiv:2306.00471v3, (3.1), (3.2) and Lemma 4.1; compare Theorem 3.4(a), last paragraph. -/
theorem polynomial_return_counterexample :
    let m (N : ℕ) := (Real.sqrt (N : ℝ))⁻¹
    let ρ (N : ℕ) := 1 - 1 / (N : ℝ)
    Tendsto m atTop (𝓝 0) ∧ Tendsto (fun N => N * m N) atTop atTop ∧
      Tendsto (fun N => N * m N * (1 - ρ N) ^ 2) atTop (𝓝 0) ∧
      (∀ᶠ N in atTop, 0 < m N ∧ ρ N ∈ Set.Ico (1 / 2) 1 ∧ (1 - ρ N) * N = 1 ∧ 1 < N) ∧
      Tendsto (fun N => meanVisits N (m N) (ρ N) N 1 / (1 / (m N * (1 - ρ N)))) atTop (𝓝 0) := by
  intro m ρ
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hs : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hN
  have hm : Tendsto m atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hp : ∀ᶠ N : ℕ in atTop, 0 < m N := by
    filter_upwards [eventually_ge_atTop 1] with N hn
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact inv_pos.mpr (Real.sqrt_pos.mpr this)
  refine ⟨hm, ?_, ?_, ?_, equilibrium_one_ratio_tendsto_zero hp hm⟩
  · simpa only [m, ← div_eq_mul_inv, Real.div_sqrt] using hs
  · apply Tendsto.congr' (f₁ := fun N : ℕ => m N * (N : ℝ)⁻¹) _
        (by simpa using hm.mul (tendsto_inv_atTop_zero.comp hN))
    filter_upwards [eventually_ge_atTop 1] with N hn
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    simp only [ρ, sub_sub_cancel]
    field_simp
  · filter_upwards [eventually_ge_atTop 2, hp] with N hn hmN
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hn
    have hpos : (0 : ℝ) < N := by linarith
    have hhalf : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hNr
    have hone : 0 < 1 / (N : ℝ) := by positivity
    exact ⟨hmN, ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩,
      by simp [ρ, hpos.ne'], by omega⟩

/-- The exponent correction `η(m,ρ)` is minus `1/(2m)` times the sum of
`log((1+2m)/(1+2m/ρ))/(1−ρ)` and the series with term
`(1−(1+2m)⁻ˡ)(1−ρ)^(l−1)/(l(l+1))`, `l ≥ 1`. The parameter range is `m > 0`, `0 < ρ < 1`;
the expression is totalized by real division and `tsum` outside its convergence domain.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Theorem 3.4(b), (3.14). -/
noncomputable def eta (m ρ : ℝ) : ℝ :=
  -(Real.log ((1 + 2 * m) / (1 + 2 * m / ρ)) / (1 - ρ) +
    ∑' k : ℕ, (1 - 1 / (1 + 2 * m) ^ (k + 1)) * (1 - ρ) ^ k /
      (((k : ℝ) + 1) * (k + 2))) / (2 * m)

/-- The series in `η` converges absolutely for `m > 0`, `0 < ρ < 1`. Here `k` starts at zero,
so that its term is the paper's term with index `l = k+1`.
Sources: Derived by geometric comparison from Igelbrink, González Casanova, Smadi and
Wakolbinger, arXiv:2306.00471v3, Theorem 3.4(b), (3.14). -/
theorem eta_summable {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Summable (fun k : ℕ => (1 - 1 / (1 + 2 * m) ^ (k + 1)) * (1 - ρ) ^ k /
      (((k : ℝ) + 1) * (k + 2))) := by
  apply Summable.of_nonneg_of_le (f := fun k : ℕ => (1 - ρ) ^ k)
  · intro k
    have hpow : 1 ≤ (1 + 2 * m) ^ (k + 1) := one_le_pow₀ (by linarith)
    have h₁ : 0 ≤ 1 - 1 / (1 + 2 * m) ^ (k + 1) :=
      sub_nonneg.mpr ((div_le_one (by positivity)).2 hpow)
    have h₂ : 0 ≤ 1 - ρ := by linarith
    positivity
  · intro k
    have hpow : 0 ≤ (1 - ρ) ^ k := pow_nonneg (by linarith) _
    have hfac : 1 - 1 / (1 + 2 * m) ^ (k + 1) ≤ 1 := by
      have : 0 ≤ 1 / (1 + 2 * m) ^ (k + 1) := by positivity
      linarith
    have hden : 1 ≤ ((k : ℝ) + 1) * (k + 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    apply (div_le_iff₀ (by positivity)).2
    calc _ ≤ 1 * (1 - ρ) ^ k := mul_le_mul_of_nonneg_right hfac hpow
         _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hden hpow
  · exact summable_geometric_of_lt_one (by linarith) (by linarith)

/-- For `m > 0` and `0 < ρ < 1`, the exponent correction satisfies `η(m,ρ) ≤ 1/ρ`.
Sources: Derived here from Igelbrink, González Casanova, Smadi and Wakolbinger,
arXiv:2306.00471v3, (3.14), using `log x ≤ x − 1` and the nonnegative series. -/
theorem eta_le_inv {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hρ' : ρ < 1) : eta m ρ ≤ 1 / ρ := by
  have ha : 0 < 1 + 2 * m := by positivity
  have hb : 0 < 1 + 2 * m / ρ := by positivity
  have hc : 0 < 1 - ρ := by linarith
  have hs : 0 ≤ ∑' k : ℕ, (1 - 1 / (1 + 2 * m) ^ (k + 1)) * (1 - ρ) ^ k /
      (((k : ℝ) + 1) * (k + 2)) := by
    apply tsum_nonneg; intro k
    have hp : 1 ≤ (1 + 2 * m) ^ (k + 1) := one_le_pow₀ (by linarith)
    have hn : 0 ≤ 1 - 1 / (1 + 2 * m) ^ (k + 1) := by
      apply sub_nonneg.mpr; exact (div_le_one (by positivity)).2 hp
    positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hrat : (1 + 2 * m / ρ) / (1 + 2 * m) - 1 ≤ (2 * m * (1 - ρ)) / ρ := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg m) hc.le]
  have hl : -(Real.log ((1 + 2 * m) / (1 + 2 * m / ρ)) / (1 - ρ)) ≤ (2 * m) / ρ := by
    rw [← neg_div, div_le_iff₀ hc, Real.log_div ha.ne' hb.ne']
    rw [div_mul_eq_mul_div]
    linarith only [hlog.trans hrat]
  unfold eta
  apply (div_le_iff₀ (by positivity)).2
  rw [div_mul_eq_mul_div, one_mul]
  linarith only [hl, hs]

/-- The scale `vₙ` of (3.14) is `exp(2Nm(1−ρ)² η(m,ρ))/(m(1/ρ−1))` for population size
`N`, positive `m` and `0 < ρ < 1`; division is totalized to zero at a zero denominator.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Theorem 3.4(b), (3.14). -/
noncomputable def visitScale (N : ℕ) (m ρ : ℝ) : ℝ :=
  Real.exp (2 * N * m * (1 - ρ) ^ 2 * eta m ρ) / (m * (1 / ρ - 1))

/-- The proposed extinction-time scale in (3.13) at size `N`, mutation rate `m`, ratio `ρ`
and initial count `j` is `(1−exp(−2m(1/ρ−1)j)) √(π/(mN)) vₙ/(1−ρ)`. This defines the
right-hand side only; it makes no asymptotic equivalence assertion. The probabilistic range
is `N ≥ 1`, `m > 0`, `0 < ρ < 1`, and `1 ≤ j ≤ N`.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Theorem 3.4(b), corrected (3.13) and (3.14). -/
noncomputable def extinctionScale (N : ℕ) (m ρ : ℝ) (j : ℕ) : ℝ :=
  (1 - Real.exp (-(2 * m * (1 / ρ - 1) * j))) * (Real.sqrt (Real.pi / (m * N)) / (1 - ρ)) *
    visitScale N m ρ

/-- For positive `m`, `1/2 ≤ ρ < 1`, and arbitrary natural `N,j`, the right side of (3.13)
is at most `2 j √(π/(mN)) exp(4Nm(1−ρ)²)/(1−ρ)`. This bound is on the proposed scale,
not on the extinction time.
Sources: Derived from Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
(3.13)–(3.14), using `1−exp(−x) ≤ x` and `η ≤ 1/ρ`. -/
theorem extinctionScale_le (N j : ℕ) {m ρ : ℝ} (hm : 0 < m) (hρ : 1 / 2 ≤ ρ) (hρ' : ρ < 1) :
    extinctionScale N m ρ j ≤ 2 * j * (Real.sqrt (Real.pi / (m * N)) / (1 - ρ)) *
      Real.exp (4 * N * m * (1 - ρ) ^ 2) := by
  have hρ₀ : 0 < ρ := by linarith
  have hp : 0 < m * (1 / ρ - 1) :=
    mul_pos hm (sub_pos.mpr ((lt_div_iff₀ hρ₀).2 (by linarith)))
  have hη : eta m ρ ≤ 2 := (eta_le_inv hm hρ₀ hρ').trans ((div_le_iff₀ hρ₀).2 (by linarith))
  have hf : 0 ≤ Real.sqrt (Real.pi / (m * N)) / (1 - ρ) :=
    div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hρ'.le)
  have h₁ : 1 - Real.exp (-(2 * m * (1 / ρ - 1) * j)) ≤ 2 * m * (1 / ρ - 1) * j := by
    linarith only [Real.add_one_le_exp (-(2 * m * (1 / ρ - 1) * j))]
  have h₂ : Real.exp (2 * N * m * (1 - ρ) ^ 2 * eta m ρ) ≤
      Real.exp (4 * N * m * (1 - ρ) ^ 2) := by
    apply Real.exp_le_exp.mpr
    calc _ ≤ (2 * N * m * (1 - ρ) ^ 2) * 2 := mul_le_mul_of_nonneg_left hη (by positivity)
         _ = _ := by ring
  unfold extinctionScale visitScale
  calc
    _ ≤ (2 * m * (1 / ρ - 1) * j) * _ *
        (Real.exp (2 * N * m * (1 - ρ) ^ 2 * eta m ρ) / (m * (1 / ρ - 1))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hf) (by positivity)
    _ = (2 * j * (Real.sqrt (Real.pi / (m * N)) / (1 - ρ))) *
        Real.exp (2 * N * m * (1 - ρ) ^ 2 * eta m ρ) := by
      have hne := hp.ne'
      field_simp [hne]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by positivity) hf)

/-- Fix an integer `k ≥ 2` and a real `C ≥ 0`. For all sufficiently large integers `M`, put
`N = (kM)²`, `m = 1/k`, `ρ = 1−1/M`, `j = k`. Then `1/2 ≤ ρ < 1`, `Nm = kM²`,
`Nm(1−ρ)² = k`, `j ≤ N`, and `Eⱼ[T₀] > C` times the proposed right side of (3.13).
Taking `k → ∞` and choosing `M` sufficiently large at each `k` gives arbitrarily large
violations in the exponential regime, with diverging but small initial counts.
Sources: Derived here from the Green lower bound and the bound on (3.13) above. Compare
Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3, Theorem 3.4(b). -/
theorem exponential_small_start_obstruction {k : ℕ} (hk : 2 ≤ k) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ M : ℕ in atTop, let N := (k * M) ^ 2
                        let m : ℝ := 1 / k
                        let ρ : ℝ := 1 - 1 / M
                        ρ ∈ Set.Ico (1 / 2) 1 ∧ (N : ℝ) * m = k * (M : ℝ) ^ 2 ∧
                          N * m * (1 - ρ) ^ 2 = k ∧ k ≤ N ∧
                          C * extinctionScale N m ρ k < meanExtinctionTime N m ρ k := by
  let B : ℝ := 2 * Real.sqrt Real.pi * Real.exp (4 * k)
  let g (n : ℕ) := 1 / (n : ℝ)
  have hsum : Tendsto (fun t => ∑ n ∈ range t, g n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by dsimp [g]; positivity)).1
      Real.not_summable_one_div_natCast
  have htail := (hsum.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop
    (C * B + ∑ n ∈ range k, g n)
  filter_upwards [htail, eventually_ge_atTop k] with M htail hMk
  dsimp only [Function.comp_apply] at htail
  let N := (k * M) ^ 2
  let m : ℝ := 1 / k
  let ρ : ℝ := 1 - 1 / M
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast (hk.trans hMk)
  have hkpos : (0 : ℝ) < k := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hm : 0 < m := by dsimp [m]; positivity
  have hm' : m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk'
  have hρ : 1 / 2 ≤ ρ := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hM'
    dsimp [ρ]; linarith
  have hρ' : ρ < 1 := by
    have hpos : 0 < 1 / (M : ℝ) := by positivity
    dsimp [ρ]; linarith
  have hgap : 1 - ρ = 1 / (M : ℝ) := by simp [ρ]
  have hNm : (N : ℝ) * m = k * (M : ℝ) ^ 2 := by
    dsimp [N, m]; push_cast; field_simp; ring
  have hz : (N : ℝ) * m * (1 - ρ) ^ 2 = k := by rw [hNm, hgap]; field_simp
  have hKM : M ≤ k * M := by simpa using Nat.mul_le_mul_right M (show 1 ≤ k by omega)
  have hMN : M ≤ N := hKM.trans (by dsimp [N]; exact Nat.le_self_pow (by decide) _)
  have hc : (M : ℝ) ≤ (1 - ρ) * N := by
    rw [hgap, one_div_mul_eq_div, le_div_iff₀ hMpos]
    dsimp [N]; push_cast
    have h' : (M : ℝ) ≤ k * (M : ℝ) := by exact_mod_cast hKM
    nlinarith [sq_nonneg ((k : ℝ) * M - M), mul_nonneg (sub_nonneg.mpr h') hMpos.le]
  have harg := meanExtinctionTime_lower (by omega : 0 < k) hMk hMN hc hm hm' (by linarith : 0 < ρ)
  have hsplit := sum_range_add_sum_Ico g (show k ≤ M + 1 by omega)
  have hset : Ico k (M + 1) = Icc k M := by ext i; simp; omega
  rw [hset] at hsplit
  have hpartial : C * B < ∑ n ∈ Icc k M, g n := by linarith
  have hroot : (M : ℝ) ≤ Real.sqrt ((k : ℝ) * M ^ 2) := by
    apply (Real.sqrt_sq hMpos.le).ge.trans
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (by linarith : 0 ≤ (k : ℝ) - 1) (sq_nonneg (M : ℝ))]
  have hfac : Real.sqrt (Real.pi / (m * N)) / (1 - ρ) ≤ Real.sqrt Real.pi := by
    rw [mul_comm m, hNm, hgap, div_div_eq_mul_div, div_one, Real.sqrt_div Real.pi_pos.le]
    calc _ ≤ (Real.sqrt Real.pi / M) * M := mul_le_mul_of_nonneg_right
           (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hMpos hroot) hMpos.le
         _ = _ := div_mul_cancel₀ _ hMpos.ne'
  have hU := extinctionScale_le N k hm hρ hρ'
  have hfactor : 4 * (N : ℝ) * m * (1 - ρ) ^ 2 = 4 * k := by linarith only [hz]
  rw [hfactor] at hU
  have hu : extinctionScale N m ρ k ≤ k * B := hU.trans (by
    calc _ ≤ 2 * (k : ℝ) * Real.sqrt Real.pi * Real.exp (4 * k) := by gcongr
         _ = _ := by dsimp [B]; ring)
  refine ⟨⟨hρ, hρ'⟩, hNm, hz, hMk.trans hMN, ?_⟩
  calc C * extinctionScale N m ρ k ≤ C * (k * B) := mul_le_mul_of_nonneg_left hu hC
       _ = (k : ℝ) * (C * B) := by ring
       _ < _ := (mul_lt_mul_of_pos_left hpartial hkpos).trans_le harg

end TournamentRatchet
