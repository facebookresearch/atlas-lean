/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Probability.BranchingProcess.KilledLinearBirthDeath

import Mathlib.Tactic
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# The killing probability of the linear birth–death process with killing

Every individual independently gives birth at rate `b`, dies at rate `d` and, at rate `κ`, sends
the whole process to the cemetery state `Δ` (`MathlibExt.Probability.KilledLinearBirthDeath`).
The laws `p t m` of the number of individuals solve the forward equations (`IsForwardSolution`),
and the cemetery carries the mass `1 - ∑ m, p t m`. As `Δ` is absorbing, this mass is the
probability that the process has been killed by time `t`, and its limit as `t → ∞` is the
probability `killingProb b d κ n` that the process started from `n` individuals is ever killed.

For `b, d ≥ 0` and `κ > 0` this probability is `1 - a ^ n`, where
`a = riccatiRoot b d κ = 2 d / (b + d + κ + √((b + d + κ)² - 4 b d))` is the least zero of the
Riccati field `riccati b d κ z = b z² - (b + d + κ) z + d`
(`IsForwardSolution.tendsto_one_sub_tsum`, `killingProb_eq`): by the duality,
`∑ m, p t m = φ(t) ^ n`, where `φ' = riccati φ` and `φ 0 = 1`, and `φ` decreases to `a`. From
one individual the killing probability `P = 1 - a` solves the first-step equation
`(b + d + κ) P = d · 0 + b (1 - (1 - P)²) + κ · 1`, and it is the only number in `[0, 1]` that
does (`killingProb_one_first_step`); from `n` individuals it is `1 - (1 - P) ^ n`
(`killingProb_eq_one_sub_pow`). For `b > 0` and `d, κ ≥ 0` with `κ > 0` or `b ≤ d`,
`P = (b - d - κ + √((b + d + κ)² - 4 b d)) / (2 b)` (`killingProb_one_eq`). Without killing,
`κ = 0`, and for `b, d ≥ 0`, the process is never killed (`killingProb_eq_zero`).

## Main definitions

* `riccatiRoot b d κ`: the least zero of the Riccati field, for `b, d, κ ≥ 0` with `b + d + κ > 0`.
* `killingProb b d κ n`: the probability that the process started from `n` individuals is ever
  killed.

## Main results

* `IsForwardSolution.tendsto_one_sub_tsum`: for `b, d ≥ 0` and `κ > 0`, the mass of the cemetery
  tends to `1 - (riccatiRoot b d κ) ^ n`.
* `killingProb_eq`, `killingProb_eq_zero`, `killingProb_one_eq`: the killing probability.
* `killingProb_one_first_step`: the first-step equation and its uniqueness in `[0, 1]`.
* `killingProb_eq_one_sub_pow`: from `n` individuals, `1 - (1 - P) ^ n`.

## Implementation notes

The process is described by the forward equations of its laws, as in
`MathlibExt.Probability.KilledLinearBirthDeath`, and `killingProb` is defined from the solution of
these equations that `Classical.epsilon` chooses; two solutions agree at every time `t ≥ 0`
(`IsForwardSolution.eq`). The limit of the solution `φ` of the Riccati equation from `1` is
`MathlibExt.Analysis.ODE.tendsto_of_forall_mem_Ioc_neg`, as the field is negative on
`(riccatiRoot b d κ, 1]` (`riccati_neg_of_riccatiRoot_lt`).

## References

* D. B. Weissman, M. M. Desai, D. S. Fisher and M. W. Feldman, *The rate at which asexual
  populations cross fitness valleys*, Theor. Popul. Biol. 75 (2009), 286–300,
  doi:10.1016/j.tpb.2009.02.006: Section IV.A, Eqs. (8)–(12), Appendix A, Eqs. (42)–(45), and
  Appendix C, Eq. (50), with birth rate `1 - δ`, death rate `1` and killing rate `y`.
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Probability.KilledLinearBirthDeath

/-- The number `riccatiRoot b d κ = 2 d / (b + d + κ + √((b + d + κ)² - 4 b d))`, for the Riccati
field `riccati b d κ z = b z² - (b + d + κ) z + d` of the linear birth–death process with killing,
with birth rate `b`, death rate `d` and killing rate `κ` per individual. For `b, d, κ ≥ 0` it lies
in `[0, 1]` (`riccatiRoot_nonneg`, `riccatiRoot_le_one`). If moreover `b + d + κ > 0`, it is the
least zero of the field: it is a zero, and the field is positive at every `z < riccatiRoot b d κ`
(`riccati_riccatiRoot`, `riccati_pos_of_lt_riccatiRoot`). For `b > 0` and `d, κ ≥ 0` it is
`(b + d + κ - √((b + d + κ)² - 4 b d)) / (2 b)` (`riccatiRoot_eq_of_pos`). -/
noncomputable def riccatiRoot (b d κ : ℝ) : ℝ :=
  2 * d / (b + d + κ + √((b + d + κ) ^ 2 - 4 * b * d))

/-- **The killing probability of the linear birth–death process with killing.** For a birth rate
`b`, a death rate `d` and a killing rate `κ` per individual and an initial number `n` of
individuals, the probability that the process is ever sent to the cemetery `Δ`: the limit as
`t → ∞` of the mass `1 - ∑ m, p t m` of the cemetery at time `t`, where `p` is the solution of the
forward equations from `n` individuals (`IsForwardSolution b d κ n p`) that `Classical.epsilon`
chooses. As `Δ` is absorbing, that mass is the probability that the process has been killed by
time `t`. For `b, d ≥ 0` and `κ > 0` the limit exists and is `1 - (riccatiRoot b d κ) ^ n`
(`IsForwardSolution.tendsto_one_sub_tsum`, `killingProb_eq`); for `b, d ≥ 0` and `κ = 0` it is
`0` (`killingProb_eq_zero`). -/
noncomputable def killingProb (b d κ : ℝ) (n : ℕ) : ℝ :=
  limUnder atTop fun t ↦ 1 - ∑' m, Classical.epsilon (IsForwardSolution b d κ n) t m

variable {b d κ : ℝ}

/-! ### The least zero of the Riccati field -/

-- Given a zero `a` of the Riccati field, `riccati z = (z - a) (b (z + a) - (b + d + κ))`.
theorem riccati_eq_mul_of_riccati_eq_zero {a : ℝ} (ha : riccati b d κ a = 0) (z : ℝ) :
    riccati b d κ z = (z - a) * (b * (z + a) - (b + d + κ)) := by
  unfold riccati at ha ⊢
  linear_combination ha

-- The radicand `(b + d + κ)² - 4 b d = (b - d)² + κ² + 2 κ (b + d)` is nonnegative.
theorem riccatiRadicand_nonneg (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) :
    0 ≤ (b + d + κ) ^ 2 - 4 * b * d := by
  nlinarith [sq_nonneg (b - d), sq_nonneg κ, mul_nonneg hκ (add_nonneg hb hd)]

-- `riccatiRoot b d κ ≥ 0` (`b, d, κ ≥ 0`).
theorem riccatiRoot_nonneg (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) : 0 ≤ riccatiRoot b d κ := by
  unfold riccatiRoot
  have := Real.sqrt_nonneg ((b + d + κ) ^ 2 - 4 * b * d)
  positivity

-- `riccatiRoot b d κ ≤ 1` (`b, d, κ ≥ 0`): `d - b - κ ≤ √((b + d + κ)² - 4 b d)`, as the two
-- squares differ by `4 d κ ≥ 0`.
theorem riccatiRoot_le_one (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) : riccatiRoot b d κ ≤ 1 := by
  unfold riccatiRoot
  set D := √((b + d + κ) ^ 2 - 4 * b * d) with hDdef
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hle : d - b - κ ≤ D :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [mul_nonneg hd hκ]))
  rcases (show 0 ≤ b + d + κ + D by linarith).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · rw [div_le_one h]
    linarith

-- `riccatiRoot b d κ` is a zero of the Riccati field (`b, d, κ ≥ 0`, `b + d + κ > 0`).
theorem riccati_riccatiRoot (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) (hc : 0 < b + d + κ) :
    riccati b d κ (riccatiRoot b d κ) = 0 := by
  have hD := Real.sq_sqrt (riccatiRadicand_nonneg hb hd hκ)
  have hD0 := Real.sqrt_nonneg ((b + d + κ) ^ 2 - 4 * b * d)
  unfold riccatiRoot
  set D := √((b + d + κ) ^ 2 - 4 * b * d)
  have hpos : b + d + κ + D ≠ 0 := by linarith
  have key : riccati b d κ (2 * d / (b + d + κ + D)) =
      d * (4 * b * d - (b + d + κ) ^ 2 + D ^ 2) / (b + d + κ + D) ^ 2 := by
    unfold riccati
    field_simp
    ring
  rw [key, hD]
  ring

-- `2 b · riccatiRoot b d κ ≤ b + d + κ` (`b, d, κ ≥ 0`).
private lemma two_mul_mul_riccatiRoot_le (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) :
    2 * b * riccatiRoot b d κ ≤ b + d + κ := by
  have hD := Real.sq_sqrt (riccatiRadicand_nonneg hb hd hκ)
  have hD0 := Real.sqrt_nonneg ((b + d + κ) ^ 2 - 4 * b * d)
  unfold riccatiRoot
  set D := √((b + d + κ) ^ 2 - 4 * b * d)
  rcases (show 0 ≤ b + d + κ + D by linarith).eq_or_lt with h | h
  · rw [← h, div_zero, mul_zero]
    linarith
  · rw [mul_div_assoc', div_le_iff₀ h]
    nlinarith [mul_nonneg (show 0 ≤ b + d + κ by linarith) hD0]

-- The field is positive below `riccatiRoot b d κ` (`b, d, κ ≥ 0`, `b + d + κ > 0`).
theorem riccati_pos_of_lt_riccatiRoot (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (hc : 0 < b + d + κ) {z : ℝ} (hz : z < riccatiRoot b d κ) : 0 < riccati b d κ z := by
  rw [riccati_eq_mul_of_riccati_eq_zero (riccati_riccatiRoot hb hd hκ hc) z]
  have h2 := two_mul_mul_riccatiRoot_le hb hd hκ
  have hneg : b * (z + riccatiRoot b d κ) - (b + d + κ) < 0 := by
    rcases hb.eq_or_lt with hb0 | hb0
    · rw [← hb0]
      linarith
    · nlinarith
  nlinarith

-- The field is negative on `(riccatiRoot b d κ, 1]` (`b, d ≥ 0`, `κ > 0`).
theorem riccati_neg_of_riccatiRoot_lt (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 < κ) {z : ℝ}
    (hz : riccatiRoot b d κ < z) (hz1 : z ≤ 1) : riccati b d κ z < 0 := by
  have hc : 0 < b + d + κ := by linarith
  have ha := riccati_riccatiRoot hb hd hκ.le hc
  set a := riccatiRoot b d κ
  have h1 := riccati_eq_mul_of_riccati_eq_zero ha 1
  rw [riccati_one] at h1
  rw [riccati_eq_mul_of_riccati_eq_zero ha z]
  have ha1 : a < 1 := hz.trans_le hz1
  have hneg1 : b * (1 + a) - (b + d + κ) < 0 := by nlinarith
  have hneg : b * (z + a) - (b + d + κ) < 0 := by nlinarith
  nlinarith

-- For `b > 0` and `d, κ ≥ 0`, `riccatiRoot b d κ = (b + d + κ - √((b + d + κ)² - 4 b d)) / (2 b)`.
theorem riccatiRoot_eq_of_pos (hb : 0 < b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) :
    riccatiRoot b d κ = (b + d + κ - √((b + d + κ) ^ 2 - 4 * b * d)) / (2 * b) := by
  have hD := Real.sq_sqrt (riccatiRadicand_nonneg hb.le hd hκ)
  have hD0 := Real.sqrt_nonneg ((b + d + κ) ^ 2 - 4 * b * d)
  unfold riccatiRoot
  set D := √((b + d + κ) ^ 2 - 4 * b * d)
  rw [div_eq_div_iff (by linarith) (by positivity)]
  linear_combination hD

/-! ### The killing probability -/

/-- **The probability that the linear birth–death process with killing is ever killed.** Let the
birth and death rates `b`, `d` be nonnegative and the killing rate `κ` positive, and let `p` solve
the forward equations from `n` individuals (`IsForwardSolution b d κ n p`). Then the mass
`1 - ∑ m, p t m` of the cemetery at time `t` tends to `1 - a ^ n` as `t → ∞`, where
`a = riccatiRoot b d κ` is the least zero of the Riccati field (`riccati_riccatiRoot`,
`riccati_pos_of_lt_riccatiRoot`). -/
theorem IsForwardSolution.tendsto_one_sub_tsum (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 < κ) {n : ℕ}
    {p : ℝ → ℕ → ℝ} (hp : IsForwardSolution b d κ n p) :
    Tendsto (fun t ↦ 1 - ∑' m, p t m) atTop (𝓝 (1 - riccatiRoot b d κ ^ n)) := by
  obtain ⟨φ, hφ, hφ0, -⟩ := exists_isIntegralCurveOn_riccati (b := b) hd hκ.le
    (z₀ := 1) ⟨zero_le_one, le_rfl⟩
  have hsum : ∀ t, 0 ≤ t → ∑' m, p t m = φ t ^ n := fun t ht ↦ by
    have h := hp.hasSum_pow hb hd hκ.le hφ (by rw [hφ0]; exact ⟨zero_le_one, le_rfl⟩) ht
    simp only [hφ0, one_pow, mul_one] at h
    exact h.tsum_eq
  have hc : 0 < b + d + κ := by linarith
  obtain ⟨-, -, hlim⟩ := MathlibExt.Analysis.ODE.tendsto_of_forall_mem_Ioc_neg
    (locallyLipschitz_riccati b d κ) hφ ((riccatiRoot_le_one hb hd hκ.le).trans_eq hφ0.symm)
    (riccati_riccatiRoot hb hd hκ.le hc)
    (fun y hy ↦ riccati_neg_of_riccatiRoot_lt hb hd hκ hy.1 (hy.2.trans_eq hφ0))
  refine ((hlim.pow n).const_sub 1).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hsum t ht]

/-- **The killing probability.** For nonnegative birth and death rates `b`, `d` and a positive
killing rate `κ`, the linear birth–death process with killing started from `n` individuals is
ever killed with probability `1 - a ^ n`, where `a = riccatiRoot b d κ`. -/
theorem killingProb_eq (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 < κ) (n : ℕ) :
    killingProb b d κ n = 1 - riccatiRoot b d κ ^ n :=
  (IsForwardSolution.tendsto_one_sub_tsum hb hd hκ
    (Classical.epsilon_spec (exists_isForwardSolution hb hd hκ.le n))).limUnder_eq

/-- **No killing.** For nonnegative birth and death rates `b`, `d` and no killing (`κ = 0`), the
linear birth–death process with killing started from `n` individuals is never killed:
`killingProb b d 0 n = 0`. -/
theorem killingProb_eq_zero (hb : 0 ≤ b) (hd : 0 ≤ d) (n : ℕ) : killingProb b d 0 n = 0 := by
  have hone : IsIntegralCurveOn (fun _ ↦ (1 : ℝ)) (fun _ ↦ riccati b d 0) (Ici 0) := fun t _ ↦ by
    simpa [riccati_one] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ)
  have hp := Classical.epsilon_spec (exists_isForwardSolution hb hd le_rfl n)
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h := hp.hasSum_pow hb hd le_rfl hone ⟨zero_le_one, le_rfl⟩ ht
  simp only [one_pow, mul_one] at h
  rw [h.tsum_eq]
  ring

-- The killing probability lies in `[0, 1]` (`b, d, κ ≥ 0`).
theorem killingProb_mem_Icc (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) (n : ℕ) :
    killingProb b d κ n ∈ Icc (0 : ℝ) 1 := by
  rcases hκ.eq_or_lt with rfl | hκ
  · rw [killingProb_eq_zero hb hd]
    exact ⟨le_rfl, zero_le_one⟩
  rw [killingProb_eq hb hd hκ]
  have h0 := riccatiRoot_nonneg hb hd hκ.le
  have h1 := riccatiRoot_le_one hb hd hκ.le
  exact ⟨sub_nonneg.2 (pow_le_one₀ h0 h1), sub_le_self _ (pow_nonneg h0 n)⟩

/-- **The killing probability from one individual in closed form.** For a positive birth rate
`b`, a nonnegative death rate `d` and a nonnegative killing rate `κ` with `κ > 0` or `b ≤ d`, the
linear birth–death process with killing started from one individual is ever killed with
probability `(b - d - κ + √((b + d + κ)² - 4 b d)) / (2 b)`. -/
theorem killingProb_one_eq (hb : 0 < b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) (h : 0 < κ ∨ b ≤ d) :
    killingProb b d κ 1 = (b - d - κ + √((b + d + κ) ^ 2 - 4 * b * d)) / (2 * b) := by
  rcases hκ.eq_or_lt with rfl | hκ'
  · have hbd : b ≤ d := h.resolve_left (lt_irrefl 0)
    rw [killingProb_eq_zero hb.le hd]
    have : (b + d + 0) ^ 2 - 4 * b * d = (d - b) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by linarith)]
    ring
  rw [killingProb_eq hb.le hd hκ', pow_one, riccatiRoot_eq_of_pos hb hd hκ]
  field_simp
  ring

/-- **First-step equation for the killing probability.** For nonnegative birth and death rates
`b`, `d` and a positive killing rate `κ`, the probability `P = killingProb b d κ 1` that the linear
birth–death process with killing started from one individual is ever killed solves the first-step
equation `(b + d + κ) P = d · 0 + b (1 - (1 - P)²) + κ · 1`, and it is the only number in
`[0, 1]` that solves it. The equation is the first-step analysis of Weissman, Desai, Fisher and
Feldman (2009, Appendix C, Eq. (50)): its terms are the first event, at total rate `b + d + κ`, a
death (after which the process is never killed), a birth (after which each of the two individuals
is killed with probability `P`, independently) or a killing. -/
theorem killingProb_one_first_step (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 < κ) :
    (b + d + κ) * killingProb b d κ 1 =
        d * 0 + b * (1 - (1 - killingProb b d κ 1) ^ 2) + κ * 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, (b + d + κ) * x = d * 0 + b * (1 - (1 - x) ^ 2) + κ * 1 →
        x = killingProb b d κ 1 := by
  have hc : 0 < b + d + κ := by linarith
  have hP : killingProb b d κ 1 = 1 - riccatiRoot b d κ := by
    rw [killingProb_eq hb hd hκ, pow_one]
  have key : ∀ x : ℝ, (b + d + κ) * x = d * 0 + b * (1 - (1 - x) ^ 2) + κ * 1 ↔
      riccati b d κ (1 - x) = 0 := by
    intro x
    unfold riccati
    constructor <;> intro h <;> linear_combination h
  refine ⟨(key _).2 ?_, fun x hx hxeq ↦ ?_⟩
  · rw [hP, sub_sub_cancel]
    exact riccati_riccatiRoot hb hd hκ.le hc
  have h0 := (key x).1 hxeq
  rw [hP]
  rcases lt_trichotomy (1 - x) (riccatiRoot b d κ) with hlt | heq | hgt
  · exact absurd h0 (riccati_pos_of_lt_riccatiRoot hb hd hκ.le hc hlt).ne'
  · linarith
  · exact absurd h0 (riccati_neg_of_riccatiRoot_lt hb hd hκ hgt (by linarith [hx.1])).ne

/-- **Independent lineages.** For nonnegative birth, death and killing rates `b`, `d`, `κ`, the
linear birth–death process with killing started from `n` individuals is ever killed with
probability `1 - (1 - P) ^ n`, where `P = killingProb b d κ 1` is the killing probability from one
individual. -/
theorem killingProb_eq_one_sub_pow (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) (n : ℕ) :
    killingProb b d κ n = 1 - (1 - killingProb b d κ 1) ^ n := by
  rcases hκ.eq_or_lt with rfl | hκ
  · rw [killingProb_eq_zero hb hd, killingProb_eq_zero hb hd]
    simp
  rw [killingProb_eq hb hd hκ, killingProb_eq hb hd hκ, pow_one, sub_sub_cancel]

end MathlibExt.Probability.KilledLinearBirthDeath
