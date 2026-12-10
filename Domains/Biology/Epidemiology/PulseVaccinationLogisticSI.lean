/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Logistic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Pulse vaccination of an SI model with logistic susceptibles

Maurício de Carvalho and Rodrigues (2024) study susceptibles `S` with logistic growth and
infected `I` removed at rate `σ + g`, a fraction `p` of the susceptibles being vaccinated at every
time `nT`:

  `S' = S (A - S) - β₀ I S`, `I' = β₀ I S - (σ + g) I` for `t ≠ nT`,
  `S(nT) = (1 - p) S(nT⁻)`, `I(nT) = I(nT⁻)`

(`Params.IsSolution`, their system (8), the case `γ = 0` without seasonality). Below, `A`, `β₀`,
`σ + g` and `T` are positive and `0 ≤ p < 1` unless another range is given; each theorem states
the hypotheses it uses. With `S_c = (σ + g) / β₀` and `R₀ = A β₀ / (σ + g) = A / S_c`, the
bifurcation diagram in the `(T, p)` plane is cut by the curves `p₁(T) = 1 - e^{-AT}` and
`p₂(T) = 1 - e^{-(A - S_c) T}`, and `0 < p₂(T) < p₁(T) < 1` when `S_c < A`.

Without infection the susceptibles follow the logistic equation between the pulses
(`MathlibExt.Biology.Dynamics.Logistic`), so for `S(nT) > 0` the time-`T` map is
`F_S(x) = A x (1 - p) e^{AT} / (x (e^{AT} - 1) + A)` (Lemma 5 (1),
`Params.IsSolution.succ_eq_strobe`); for `x ≥ 0` its fixed points are `0` and
`x₁* = A (1 - p e^{AT} / (e^{AT} - 1))`, and `x₁* > 0` exactly when `p < p₁(T)`. Starting the
logistic solution at `x₁*` gives the disease-free periodic solution `(𝒮, 0)` (Lemma 6,
`Params.isSolution_diseaseFree`), whose mean is `(1/T) ∫₀ᵀ 𝒮 = A + log (1 - p) / T`, so that the
basic reproduction number `R_p = (1 / (S_c T)) ∫₀ᵀ 𝒮` of Eq. (18) equals
`R₀ (log (1 - p) / (A T) + 1)` and exceeds `1` exactly when `p < p₂(T)` (Lemmas 7 and 8,
Theorem A (7)).

The Floquet multipliers of a disease-free periodic solution `(S, 0)` are
`λ₁ = (1 - p) exp (A T - 2 ∫₀ᵀ S)` and `λ₂ = exp (β₀ ∫₀ᵀ S - (σ + g) T)` (Eqs. (21) and (22)).
For `S` continuous on `(0, T)` and interval integrable on `[0, T]`, `λ₂` is the period map of
the infected component of the variational equation along `(S, 0)`, and `λ₁` that of its
susceptible component when the infected component starts at `0`
(`Params.IsLinearizedSolution.infected_period`,
`Params.IsLinearizedSolution.susceptible_period`). At `(𝒮, 0)` they are `e^{-AT} / (1 - p)`
and `exp (β₀ (A T + log (1 - p)) - (σ + g) T)`, both below one exactly when
`p₂(T) < p < p₁(T)`; at `(0, 0)` they are `(1 - p) e^{AT}`, below one exactly when
`p > p₁(T)`, and `e^{-(σ + g) T} < 1` (the computations of Proposition 3).

For `p₁(T) < p ≤ 1` and `β₀ ≥ 0`, every solution that is nonnegative on `[0, ∞)` tends to
`(0, 0)` (Theorem A (1) and (2), `Params.IsSolution.tendsto_of_p₁_lt`): between the pulses
`(S e^{-At})' ≤ 0`, so `S(nT) ≤ ((1 - p) e^{AT})ⁿ S(0)`, and once `β₀ S < (σ + g) / 2` the
function `I e^{(σ + g) t / 2}` is nonincreasing.

Global convergence to `(𝒮, 0)` for `p₂(T) < p < p₁(T)` (Theorem A (3)) is proved in
`Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt`, and permanence
for `0 < p < p₂(T)` (the first half of Theorem A (4)) is in
`WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted`. Convergence to the endemic
equilibrium for `p = 0` (Theorem A (5)) is proved in
`Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoEndemicOfPEqZero`.

## Main definitions

* `Params`, `Params.IsSolution`: the parameters and the solutions of system (8).
* `Params.criticalLevel`, `Params.basicReproductionNumber`, `Params.p₁`, `Params.p₂`: `S_c`,
  `R₀` and the two curves of the bifurcation diagram.
* `Params.strobe`, `Params.fixedPoint`, `Params.diseaseFree`: `F_S`, `x₁*` and `𝒮`.
* `Params.pulseReproductionNumber`: `R_p`.
* `Params.floquetSusceptible`, `Params.floquetInfected`, `Params.IsLinearizedSolution`: the
  Floquet multipliers `λ₁`, `λ₂` and the variational equation.

## Main results

* `Params.criticalLevel_lt_iff`: Lemma 3.
* `Params.p₂_pos`, `Params.p₂_lt_p₁`, `Params.p₁_lt_one`: `0 < p₂(T) < p₁(T) < 1`.
* `Params.strobe_eq_self_iff`, `Params.fixedPoint_pos_iff`, `Params.fixedPoint_neg_of_lt`,
  `Params.IsSolution.succ_eq_strobe`: Lemma 5.
* `Params.isSolution_diseaseFree`, `Params.diseaseFree_eq_logistic`,
  `Params.diseaseFree_add_period`, `Params.diseaseFree_zero`, `Params.diseaseFree_pos_iff`:
  Lemma 6.
* `Params.intervalIntegral_diseaseFree`, `Params.pulseReproductionNumber_eq`,
  `Params.pulseReproductionNumber_zero_right`, `Params.tendsto_pulseReproductionNumber_atTop`,
  `Params.hasDerivAt_pulseReproductionNumber_period`,
  `Params.hasDerivAt_pulseReproductionNumber_fraction`,
  `Params.strictMonoOn_pulseReproductionNumber_period`,
  `Params.strictAntiOn_pulseReproductionNumber_fraction`: Lemma 7 (1) and (3)–(5).
* `Params.floquetInfected_diseaseFree_eq_one_iff`: `λ₂ = 1` at `(𝒮, 0)` exactly when `R_p = 1`
  (the proof of Lemma 7 (2)).
* `Params.pulseReproductionNumber_lt_one_iff`, `Params.one_lt_pulseReproductionNumber_iff`:
  Lemma 8 and Theorem A (7).
* `Params.floquet_diseaseFree_lt_one_iff`, `Params.floquetSusceptible_zero_lt_one_iff`,
  `Params.floquetInfected_zero_lt_one` and the closed forms of the multipliers: the Floquet
  computations of Proposition 3.
* `Params.IsSolution.tendsto_of_p₁_lt`: Theorem A (1) and (2).

Not formalized: the local asymptotic stability conclusions of Proposition 3, the bifurcation
types of Theorem A (6), convergence to an endemic periodic solution in Theorem A (4), the
seasonal Corollary 1 and Theorem B.

## References

* J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
  dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Sections 3–9; published in
  Communications in Nonlinear Science and Numerical Simulation 139 (2024), 108272.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open MathlibExt.Biology.Dynamics.Logistic (logistic hasDerivAt_logistic)

namespace Domains.Biology.Epidemiology.PulseVaccinationLogisticSI

/-- **Pulse-vaccinated SI model with logistic susceptibles: parameters.** The carrying capacity `A`
of the susceptibles (which also sets their intrinsic growth rate in `S' = S (A - S)`), the
transmission rate `β₀`, the removal rate `σ = μ + d` of the infected by natural and disease-induced
death, and the cure rate `g`. The source assumes all of them nonnegative, with `A ∈ (0, 1]`;
theorems here state the sign conditions they use.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Sections 3.1–3.2 (system (3),
the parameter list and hypothesis (C1)) and system (8). -/
structure Params where
  /-- Carrying capacity of the susceptibles. -/
  A : ℝ
  /-- Transmission rate. -/
  β₀ : ℝ
  /-- Removal rate of the infected by natural and disease-induced death, `σ = μ + d`. -/
  σ : ℝ
  /-- Cure rate. -/
  g : ℝ

namespace Params

variable (P : Params) {T p : ℝ}

/-- **Epidemic critical threshold.** `S_c = (σ + g) / β₀`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Eq. (10). -/
noncomputable def criticalLevel : ℝ := (P.σ + P.g) / P.β₀

/-- **Basic reproduction number without vaccination.** `R₀ = A β₀ / (σ + g)`, the value of Eq. (6)
without seasonality (`γ = 0`).

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.3, Eq. (6). -/
noncomputable def basicReproductionNumber : ℝ := P.A * P.β₀ / (P.σ + P.g)

/-- **Saddle-node curve of the bifurcation diagram.** `p₁(T) = 1 - e^{-AT}`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A. -/
noncomputable def p₁ (T : ℝ) : ℝ := 1 - exp (-(P.A * T))

/-- **Transcritical curve of the bifurcation diagram.** `p₂(T) = 1 - e^{-(A - S_c) T}`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A. -/
noncomputable def p₂ (T : ℝ) : ℝ := 1 - exp (-((P.A - P.criticalLevel) * T))

/-- **Stroboscopic map of the susceptibles without infection.**
`F_S(x) = A x (1 - p) e^{AT} / (x (e^{AT} - 1) + A)`; for `A > 0` and `T > 0` it maps `S(nT)` to
`S((n + 1) T)` for every solution `(S, 0)` with `S(nT) > 0` (`IsSolution.succ_eq_strobe`).

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 5 (1). -/
noncomputable def strobe (T p x : ℝ) : ℝ :=
  P.A * x * (1 - p) * exp (P.A * T) / (x * (exp (P.A * T) - 1) + P.A)

/-- **Nontrivial fixed point of the stroboscopic map.** `x₁* = A (1 - p e^{AT} / (e^{AT} - 1))`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 5 (2). -/
noncomputable def fixedPoint (T p : ℝ) : ℝ :=
  P.A * (1 - p * exp (P.A * T) / (exp (P.A * T) - 1))

/-- **Disease-free periodic susceptibles.** For `T > 0`,
`𝒮(t) = A (e^{AT} (1 - p) - 1) / (e^{AT} (1 - p) - 1 + p e^{A (T - (t - nT))})` for
`nT ≤ t < (n + 1) T`, where `n = ⌊t / T⌋`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 6. -/
noncomputable def diseaseFree (T p t : ℝ) : ℝ :=
  P.A * (exp (P.A * T) * (1 - p) - 1) /
    (exp (P.A * T) * (1 - p) - 1 + p * exp (P.A * (T - (t - ⌊t / T⌋ * T))))

/-- **Basic reproduction number as a ratio of levels.** `R₀ = A / S_c` (with Lean's `x / 0 = 0`, for
all parameters).

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.3, Eqs. (6) and (10).
-/
theorem basicReproductionNumber_eq_div : P.basicReproductionNumber = P.A / P.criticalLevel := by
  rw [basicReproductionNumber, criticalLevel, div_div_eq_mul_div]

/-- **Lemma 3.** For `β₀ > 0` and `σ + g > 0`, `S_c < A` if and only if `R₀ > 1`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 4, Lemma 3. -/
theorem criticalLevel_lt_iff (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) :
    P.criticalLevel < P.A ↔ 1 < P.basicReproductionNumber := by
  rw [criticalLevel, basicReproductionNumber, div_lt_iff₀ hβ, one_lt_div hσg]

/-- **The saddle-node curve stays below one.** `p₁(T) < 1`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A. -/
theorem p₁_lt_one : P.p₁ T < 1 := by
  rw [p₁]; linarith [exp_pos (-(P.A * T))]

/-- **The transcritical curve is positive.** For `T > 0` and `S_c < A`, `0 < p₂(T)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A. -/
theorem p₂_pos (hT : 0 < T) (h : P.criticalLevel < P.A) : 0 < P.p₂ T := by
  have h1 := exp_lt_exp.2 (show -((P.A - P.criticalLevel) * T) < 0 by
    have := mul_pos (sub_pos.2 h) hT
    linarith)
  rw [exp_zero] at h1
  rw [p₂]
  linarith

/-- **The transcritical curve lies below the saddle-node curve.** For `T > 0` and `S_c > 0`,
`p₂(T) < p₁(T)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A. -/
theorem p₂_lt_p₁ (hT : 0 < T) (hc : 0 < P.criticalLevel) : P.p₂ T < P.p₁ T := by
  rw [p₂, p₁, sub_lt_sub_iff_left, exp_lt_exp]
  nlinarith

private theorem one_lt_exp (hA : 0 < P.A) (hT : 0 < T) : 1 < exp (P.A * T) := by
  have := exp_lt_exp.2 (mul_pos hA hT)
  rwa [exp_zero] at this

/-- **Fixed point in closed form.** For `A > 0` and `T > 0`,
`x₁* = A (e^{AT} (1 - p) - 1) / (e^{AT} - 1)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 5 (2). -/
theorem fixedPoint_eq (hA : 0 < P.A) (hT : 0 < T) :
    P.fixedPoint T p = P.A * (exp (P.A * T) * (1 - p) - 1) / (exp (P.A * T) - 1) := by
  have h := sub_pos.2 (P.one_lt_exp hA hT)
  rw [fixedPoint]
  field_simp
  ring

private theorem one_lt_mul_iff :
    1 < exp (P.A * T) * (1 - p) ↔ p < P.p₁ T := by
  rw [p₁, exp_neg, ← div_lt_iff₀' (exp_pos _), lt_sub_comm, one_div]

private theorem mul_lt_one_iff :
    exp (P.A * T) * (1 - p) < 1 ↔ P.p₁ T < p := by
  rw [p₁, exp_neg, ← lt_div_iff₀' (exp_pos _), sub_lt_comm, one_div]

/-- **Positivity of the fixed point.** For `A > 0` and `T > 0`, `x₁* > 0` if and only if
`p < p₁(T)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, proof of Lemma 5 (2).
-/
theorem fixedPoint_pos_iff (hA : 0 < P.A) (hT : 0 < T) :
    0 < P.fixedPoint T p ↔ p < P.p₁ T := by
  have h := sub_pos.2 (P.one_lt_exp hA hT)
  rw [P.fixedPoint_eq hA hT, div_pos_iff_of_pos_right h, mul_pos_iff_of_pos_left hA, sub_pos,
    P.one_lt_mul_iff]

/-- **Negativity of the fixed point beyond the saddle-node curve.** For `A > 0`, `T > 0` and
`p > p₁(T)`, `x₁* < 0`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 5 (2). -/
theorem fixedPoint_neg_of_lt (hA : 0 < P.A) (hT : 0 < T) (hp : P.p₁ T < p) :
    P.fixedPoint T p < 0 := by
  have h := sub_pos.2 (P.one_lt_exp hA hT)
  rw [P.fixedPoint_eq hA hT]
  apply div_neg_of_neg_of_pos _ h
  apply mul_neg_of_pos_of_neg hA
  rw [sub_neg]
  exact P.mul_lt_one_iff.2 hp

/-- **Fixed points of the stroboscopic map.** For `A > 0`, `T > 0` and `x ≥ 0`, `F_S(x) = x` if and
only if `x = 0` or `x = x₁*`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 5 (2). -/
theorem strobe_eq_self_iff (hA : 0 < P.A) (hT : 0 < T) {x : ℝ} (hx : 0 ≤ x) :
    P.strobe T p x = x ↔ x = 0 ∨ x = P.fixedPoint T p := by
  have hE := sub_pos.2 (P.one_lt_exp hA hT)
  have hd : 0 < x * (exp (P.A * T) - 1) + P.A := by positivity
  rw [strobe, div_eq_iff hd.ne', P.fixedPoint_eq hA hT, eq_div_iff hE.ne']
  constructor
  · intro h
    rcases eq_or_ne x 0 with h0 | h0
    · exact Or.inl h0
    · right
      have := mul_left_cancel₀ h0 (show x * (P.A * (1 - p) * exp (P.A * T)) =
        x * (x * (exp (P.A * T) - 1) + P.A) by linear_combination h)
      linear_combination -this
  · rintro (rfl | h)
    · ring
    · linear_combination (-x) * h

section DiseaseFree

variable {P}

private theorem floor_eq (hT : 0 < T) {n : ℕ} {t : ℝ} (ht : t ∈ Ico ((n : ℝ) * T) ((n + 1) * T)) :
    ⌊t / T⌋ = n := by
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hT]; exact_mod_cast ht.1
  · rw [div_lt_iff₀ hT]; exact_mod_cast ht.2

private theorem diseaseFree_of_mem_Ico (hT : 0 < T) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ico ((n : ℝ) * T) ((n + 1) * T)) :
    P.diseaseFree T p t = P.A * (exp (P.A * T) * (1 - p) - 1) /
      (exp (P.A * T) * (1 - p) - 1 + p * exp (P.A * (T - (t - n * T)))) := by
  rw [diseaseFree, floor_eq hT ht]
  norm_cast

private theorem den_pos (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) {s : ℝ}
    (hs : s ≤ T) : 0 < exp (P.A * T) * (1 - p) - 1 + p * exp (P.A * (T - s)) := by
  have hE := P.one_lt_exp hA hT
  have hu : 1 ≤ exp (P.A * (T - s)) := by
    have := exp_le_exp.2 (mul_nonneg hA.le (sub_nonneg.2 hs))
    rwa [exp_zero] at this
  nlinarith [mul_le_mul_of_nonneg_left hu hp0]

private theorem logistic_den_pos (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1)
    {s : ℝ} (hs : s ≤ T) :
    0 < P.A + P.fixedPoint T p * (exp (P.A * s) - 1) := by
  have hE := P.one_lt_exp hA hT
  have hE1 := sub_pos.2 hE
  have hd := den_pos hA hT hp0 hp1 hs
  have hus : exp (P.A * (T - s)) = exp (P.A * T) / exp (P.A * s) := by
    rw [← exp_sub]; ring_nf
  have hu := exp_pos (P.A * s)
  rw [hus] at hd
  have key : P.A + P.fixedPoint T p * (exp (P.A * s) - 1) =
      P.A * exp (P.A * s) * (exp (P.A * T) * (1 - p) - 1 + p * (exp (P.A * T) / exp (P.A * s))) /
        (exp (P.A * T) - 1) := by
    rw [P.fixedPoint_eq hA hT]
    field_simp
    ring
  rw [key]
  positivity

/-- **Initial value of the disease-free periodic solution.** For `A > 0` and `T > 0`, `𝒮(0) = x₁*`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 6 and its
proof. -/
theorem diseaseFree_zero (hA : 0 < P.A) (hT : 0 < T) : P.diseaseFree T p 0 = P.fixedPoint T p := by
  rw [diseaseFree, P.fixedPoint_eq hA hT]
  simp only [zero_div, Int.floor_zero, Int.cast_zero, zero_mul, sub_zero]
  congr 1
  ring

/-- **Periodicity of the disease-free solution.** For `T ≠ 0`, `𝒮(t + T) = 𝒮(t)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 6. -/
theorem diseaseFree_add_period (hT : T ≠ 0) (t : ℝ) :
    P.diseaseFree T p (t + T) = P.diseaseFree T p t := by
  have h : ⌊(t + T) / T⌋ = ⌊t / T⌋ + 1 := by
    rw [add_div, div_self hT, Int.floor_add_one]
  rw [diseaseFree, diseaseFree, h]
  push_cast
  ring_nf

/-- **The disease-free solution is logistic between pulses.** For `A > 0`, `T > 0`, `0 ≤ p < 1`,
`n ∈ ℕ` and `0 ≤ s < T`, `𝒮(nT + s)` is the logistic solution `logistic A A x₁* s` of
`x' = A x (1 - x / A)` with `x(0) = x₁*`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, proof of Lemma 6 (Eq.
(14) with `S₀ = x₁*`). -/
theorem diseaseFree_eq_logistic (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) (n : ℕ)
    {s : ℝ} (hs : s ∈ Ico 0 T) :
    P.diseaseFree T p (n * T + s) = logistic P.A P.A (P.fixedPoint T p) s := by
  have hmem : (n : ℝ) * T + s ∈ Ico ((n : ℝ) * T) ((n + 1) * T) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [diseaseFree_of_mem_Ico hT hmem, logistic]
  have hE := sub_pos.2 (P.one_lt_exp hA hT)
  have hd := den_pos hA hT hp0 hp1 (s := s) hs.2.le
  have hl := logistic_den_pos hA hT hp0 hp1 hs.2.le
  have hu := exp_pos (P.A * s)
  have hus : exp (P.A * (T - s)) = exp (P.A * T) / exp (P.A * s) := by
    rw [← exp_sub]; ring_nf
  have hns : (n : ℝ) * T + s - n * T = s := by ring
  rw [hns]
  rw [div_eq_div_iff hd.ne' hl.ne', hus, P.fixedPoint_eq hA hT]
  field_simp
  ring

/-- **Positivity of the disease-free solution.** For `A > 0`, `T > 0` and `0 ≤ p < 1`, `𝒮(t) > 0` if
and only if `p < p₁(T)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemmas 5 (2) and 6.
-/
theorem diseaseFree_pos_iff (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℝ) :
    0 < P.diseaseFree T p t ↔ p < P.p₁ T := by
  have hd : 0 < exp (P.A * T) * (1 - p) - 1 + p * exp (P.A * (T - (t - ⌊t / T⌋ * T))) := by
    apply den_pos hA hT hp0 hp1
    have := Int.lt_floor_add_one (t / T)
    rw [div_lt_iff₀ hT] at this
    nlinarith
  rw [diseaseFree, div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left hA, sub_pos,
    P.one_lt_mul_iff]

end DiseaseFree

/-- **Solution of the pulse-vaccinated SI model.** `(S, I)` solves `S' = S (A - S) - β₀ I S`,
`I' = β₀ I S - (σ + g) I` on every open interval `(nT, (n + 1) T)`, `n ≥ 0`, is right-continuous at
every pulse time `nT`, `n ≥ 0`, and at every pulse time `(n + 1) T` the susceptibles have a left
limit `S((n + 1) T⁻)` with `S((n + 1) T) = (1 - p) S((n + 1) T⁻)`, while the infected are
left-continuous there. For `T > 0`, values at negative times are unconstrained.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, system (8). -/
structure IsSolution (T p : ℝ) (S I : ℝ → ℝ) : Prop where
  /-- The susceptible equation between the pulses. -/
  hasDerivAt_S : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
    HasDerivAt S (S t * (P.A - S t) - P.β₀ * I t * S t) t
  /-- The infected equation between the pulses. -/
  hasDerivAt_I : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
    HasDerivAt I (P.β₀ * I t * S t - (P.σ + P.g) * I t) t
  /-- Right continuity of the susceptibles at the pulse times. -/
  right_S : ∀ n : ℕ, ContinuousWithinAt S (Ici ((n : ℝ) * T)) (n * T)
  /-- Right continuity of the infected at the pulse times. -/
  right_I : ∀ n : ℕ, ContinuousWithinAt I (Ici ((n : ℝ) * T)) (n * T)
  /-- The pulse: a left limit `L` with `S((n + 1) T) = (1 - p) L`. -/
  pulse_S : ∀ n : ℕ, ∃ L, Tendsto S (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 L) ∧
    S ((n + 1) * T) = (1 - p) * L
  /-- The infected do not jump: left continuity at the pulse times. -/
  pulse_I : ∀ n : ℕ, Tendsto I (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 (I ((n + 1) * T)))

section DiseaseFreeSolution

variable {P}

private theorem hasDerivAt_piece (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) (c : ℝ)
    {t : ℝ} (ht : t - c ≤ T) :
    HasDerivAt (fun t => logistic P.A P.A (P.fixedPoint T p) (t - c))
      (P.A * logistic P.A P.A (P.fixedPoint T p) (t - c) *
        (1 - logistic P.A P.A (P.fixedPoint T p) (t - c) / P.A)) t :=
  (hasDerivAt_logistic hA.ne' (logistic_den_pos hA hT hp0 hp1 ht).ne').comp_sub_const t c

private theorem eqOn_piece (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) (n : ℕ) :
    EqOn (P.diseaseFree T p) (fun t => logistic P.A P.A (P.fixedPoint T p) (t - n * T))
      (Ico ((n : ℝ) * T) ((n + 1) * T)) := by
  intro t ht
  have := diseaseFree_eq_logistic hA hT hp0 hp1 n (s := t - n * T)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rwa [add_sub_cancel] at this

private theorem one_sub_mul_logistic (hA : 0 < P.A) (hT : 0 < T) (hp1 : p < 1) :
    (1 - p) * logistic P.A P.A (P.fixedPoint T p) T = P.fixedPoint T p := by
  have hE := sub_pos.2 (P.one_lt_exp hA hT)
  have h : P.A + P.fixedPoint T p * (exp (P.A * T) - 1) = P.A * exp (P.A * T) * (1 - p) := by
    rw [P.fixedPoint_eq hA hT]
    field_simp
    ring
  have hq : 0 < 1 - p := sub_pos.2 hp1
  rw [logistic, h]
  field_simp

/-- **The disease-free periodic solution.** For `A > 0`, `T > 0` and `0 ≤ p < 1`, `(𝒮, 0)` is a
solution of system (8); `𝒮` is positive exactly when `p < p₁(T)` (`diseaseFree_pos_iff`).

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 6. -/
theorem isSolution_diseaseFree (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    P.IsSolution T p (P.diseaseFree T p) 0 where
  hasDerivAt_S n t ht := by
    have hev : P.diseaseFree T p =ᶠ[𝓝 t]
        fun t => logistic P.A P.A (P.fixedPoint T p) (t - n * T) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
        fun x hx => eqOn_piece hA hT hp0 hp1 n (Ioo_subset_Ico_self hx)
    have hd := (hasDerivAt_piece hA hT hp0 hp1 (n * T) (t := t)
      (by linarith [ht.2])).congr_of_eventuallyEq hev
    convert hd using 1
    rw [eqOn_piece hA hT hp0 hp1 n (Ioo_subset_Ico_self ht)]
    simp only [Pi.zero_apply]
    field_simp
    ring
  hasDerivAt_I n t _ := by
    simp
  right_S n := by
    have hlt : (n : ℝ) * T < (n + 1) * T := by nlinarith
    have hc := (hasDerivAt_piece hA hT hp0 hp1 (n * T) (t := n * T) (by linarith)).continuousAt
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · exact Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hlt) (eqOn_piece hA hT hp0 hp1 n)
    · exact eqOn_piece hA hT hp0 hp1 n ⟨le_rfl, hlt⟩
  right_I n := continuousWithinAt_const
  pulse_S n := by
    have hlt : (n : ℝ) * T < (n + 1) * T := by nlinarith
    refine ⟨logistic P.A P.A (P.fixedPoint T p) T, ?_, ?_⟩
    · have hc := (hasDerivAt_piece hA hT hp0 hp1 (n * T) (t := (n + 1) * T)
        (by linarith)).continuousAt
      have h1 : ((n : ℝ) + 1) * T - n * T = T := by ring
      have ht := hc.tendsto
      simp only [h1] at ht
      refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
      exact Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hlt)
        fun x hx => (eqOn_piece hA hT hp0 hp1 n (Ioo_subset_Ico_self hx)).symm
    · have := diseaseFree_eq_logistic hA hT hp0 hp1 (n + 1) (s := 0) ⟨le_rfl, hT⟩
      push_cast at this
      rw [add_zero, MathlibExt.Biology.Dynamics.Logistic.logistic_zero _ hA.ne'] at this
      rw [this, one_sub_mul_logistic hA hT hp1]
  pulse_I n := tendsto_const_nhds

end DiseaseFreeSolution

section Integral

variable {P}

private theorem integral_piece (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IntervalIntegrable (fun s => P.A * (exp (P.A * T) * (1 - p) - 1) /
        (exp (P.A * T) * (1 - p) - 1 + p * exp (P.A * (T - s)))) volume 0 T ∧
      ∫ s in (0 : ℝ)..T, P.A * (exp (P.A * T) * (1 - p) - 1) /
        (exp (P.A * T) * (1 - p) - 1 + p * exp (P.A * (T - s))) = P.A * T + log (1 - p) := by
  set E := exp (P.A * T) with hEdef
  set c := E * (1 - p) - 1 with hc
  have hE1 := P.one_lt_exp hA hT
  rw [← hEdef] at hE1
  have hq : 0 < 1 - p := sub_pos.2 hp1
  have hden : ∀ s ∈ uIcc 0 T, 0 < c + p * exp (P.A * (T - s)) := fun s hs =>
    den_pos hA hT hp0 hp1 (by rw [uIcc_of_le hT.le] at hs; exact hs.2)
  have hcont : ContinuousOn (fun s => P.A * c / (c + p * exp (P.A * (T - s)))) (uIcc 0 T) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun s hs => (hden s hs).ne'
  have hint : IntervalIntegrable (fun s => P.A * c / (c + p * exp (P.A * (T - s)))) volume 0 T :=
    hcont.intervalIntegrable
  refine ⟨hint, ?_⟩
  have hG : ∀ s ∈ uIcc 0 T, HasDerivAt (fun s => log (c * exp (P.A * s) + p * E))
      (P.A * c / (c + p * exp (P.A * (T - s)))) s := by
    intro s hs
    have hu := exp_pos (P.A * s)
    have hus : exp (P.A * (T - s)) = E / exp (P.A * s) := by
      rw [hEdef, ← exp_sub]; ring_nf
    have hpos : 0 < c * exp (P.A * s) + p * E := by
      have := hden s hs
      rw [hus] at this
      have h2 : c * exp (P.A * s) + p * E = exp (P.A * s) * (c + p * (E / exp (P.A * s))) := by
        field_simp
      rw [h2]; positivity
    have hd : HasDerivAt (fun s => c * exp (P.A * s) + p * E) (c * (exp (P.A * s) * P.A)) s := by
      have := ((hasDerivAt_id s).const_mul P.A).exp.const_mul c
      simpa using this.add_const (p * E)
    convert hd.log hpos.ne' using 1
    rw [hus]
    have := hden s hs
    rw [hus] at this
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  simp only [mul_zero, exp_zero, mul_one]
  have h1 : c * E + p * E = E * (E - 1) * (1 - p) := by rw [hc]; ring
  have h2 : c + p * E = E - 1 := by rw [hc]; ring
  rw [h1, h2, log_mul (by positivity) hq.ne', log_mul (by positivity) (by linarith),
    hEdef, log_exp]
  ring

private theorem ae_eq_piece (hT : 0 < T) :
    ∀ᵐ t ∂volume, t ∈ uIoc 0 T → P.A * (exp (P.A * T) * (1 - p) - 1) /
        (exp (P.A * T) * (1 - p) - 1 + p * exp (P.A * (T - t))) = P.diseaseFree T p t := by
  filter_upwards [(Set.countable_singleton T).ae_notMem volume] with t ht hmem
  rw [uIoc_of_le hT.le] at hmem
  have hmem' : t ∈ Ico ((0 : ℕ) * T) (((0 : ℕ) + 1) * T) := by
    simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul]
    exact ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht⟩
  rw [diseaseFree_of_mem_Ico hT hmem']
  simp

/-- **Integrability of the disease-free solution.** For `A > 0`, `T > 0` and `0 ≤ p < 1`, `𝒮` is
interval integrable on `[0, T]`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, proof of Lemma 7 (1).
-/
theorem intervalIntegrable_diseaseFree (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IntervalIntegrable (P.diseaseFree T p) volume 0 T :=
  (integral_piece hA hT hp0 hp1).1.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 (ae_eq_piece hT))

/-- **Mean of the disease-free solution.** For `A > 0`, `T > 0` and `0 ≤ p < 1`,
`∫₀ᵀ 𝒮(t) dt = A T + log (1 - p)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, proof of Lemma 7 (1).
-/
theorem intervalIntegral_diseaseFree (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∫ t in (0 : ℝ)..T, P.diseaseFree T p t = P.A * T + log (1 - p) := by
  rw [← (integral_piece hA hT hp0 hp1).2]
  exact intervalIntegral.integral_congr_ae ((ae_eq_piece hT).mono fun t ht h => (ht h).symm)

end Integral

/-- **Basic reproduction number of the pulsed system.** `R_p = (1 / (S_c T)) ∫₀ᵀ 𝒮(t) dt`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, Eq. (18). -/
noncomputable def pulseReproductionNumber (T p : ℝ) : ℝ :=
  1 / (P.criticalLevel * T) * ∫ t in (0 : ℝ)..T, P.diseaseFree T p t

/-- **Susceptible Floquet multiplier of a disease-free periodic solution.**
`λ₁ = (1 - p) exp (A T - 2 ∫₀ᵀ S(t) dt)` for a disease-free periodic solution `(S, 0)`; the source
evaluates it at `S = 𝒮` and at `S = 0`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3, Eq. (21). -/
noncomputable def floquetSusceptible (T p : ℝ) (S : ℝ → ℝ) : ℝ :=
  (1 - p) * exp (P.A * T - 2 * ∫ t in (0 : ℝ)..T, S t)

/-- **Infected Floquet multiplier of a disease-free periodic solution.**
`λ₂ = exp (β₀ ∫₀ᵀ S(t) dt - (σ + g) T)` for a disease-free periodic solution `(S, 0)`; the source
evaluates it at `S = 𝒮` and at `S = 0`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3, Eq. (22). -/
noncomputable def floquetInfected (T : ℝ) (S : ℝ → ℝ) : ℝ :=
  exp (P.β₀ * (∫ t in (0 : ℝ)..T, S t) - (P.σ + P.g) * T)

section ReproductionNumber

variable {P}

/-- **Lemma 7 (1).** For `A > 0`, `T > 0` and `0 ≤ p < 1`, `R_p = R₀ (log (1 - p) / (A T) + 1)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, Lemma 7 (1), and
Theorem A (7). -/
theorem pulseReproductionNumber_eq (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    P.pulseReproductionNumber T p =
      P.basicReproductionNumber * (log (1 - p) / (P.A * T) + 1) := by
  rw [pulseReproductionNumber, intervalIntegral_diseaseFree hA hT hp0 hp1, criticalLevel,
    basicReproductionNumber, one_div, mul_inv, inv_div, mul_div_assoc]
  generalize P.β₀ / (P.σ + P.g) = k
  field_simp
  ring

/-- **Lemma 7 (5).** For `A > 0` and `T > 0`, `R_p = R₀` when `p = 0`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, Lemma 7 (5). -/
theorem pulseReproductionNumber_zero_right (hA : 0 < P.A) (hT : 0 < T) :
    P.pulseReproductionNumber T 0 = P.basicReproductionNumber := by
  rw [pulseReproductionNumber_eq hA hT le_rfl zero_lt_one]
  simp

private theorem pulseReproductionNumber_eq_div (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p)
    (hp1 : p < 1) :
    P.pulseReproductionNumber T p = (P.A * T + log (1 - p)) / (P.criticalLevel * T) := by
  rw [pulseReproductionNumber, intervalIntegral_diseaseFree hA hT hp0 hp1, one_div_mul_eq_div]

/-- **Theorem A (7).** For `A, β₀, σ + g, T > 0` and `0 ≤ p < 1`, `R_p > 1` if and only if
`p < p₂(T)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A (7). -/
theorem one_lt_pulseReproductionNumber_iff (hA : 0 < P.A) (hβ : 0 < P.β₀)
    (hσg : 0 < P.σ + P.g) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    1 < P.pulseReproductionNumber T p ↔ p < P.p₂ T := by
  have hc : 0 < P.criticalLevel := div_pos hσg hβ
  rw [pulseReproductionNumber_eq_div hA hT hp0 hp1, one_lt_div (mul_pos hc hT), p₂,
    lt_sub_comm, ← lt_log_iff_exp_lt (sub_pos.2 hp1)]
  constructor <;> intro h <;> linarith

/-- **Lemma 8.** For `A, β₀, σ + g, T > 0` and `0 ≤ p < 1`, `R_p < 1` if and only if `p > p₂(T)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, Lemma 8. -/
theorem pulseReproductionNumber_lt_one_iff (hA : 0 < P.A) (hβ : 0 < P.β₀)
    (hσg : 0 < P.σ + P.g) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    P.pulseReproductionNumber T p < 1 ↔ P.p₂ T < p := by
  have hc : 0 < P.criticalLevel := div_pos hσg hβ
  rw [pulseReproductionNumber_eq_div hA hT hp0 hp1, div_lt_one (mul_pos hc hT), p₂,
    sub_lt_comm, ← log_lt_iff_lt_exp (sub_pos.2 hp1)]
  constructor <;> intro h <;> linarith

/-- **Lemma 7 (4).** For `A > 0` and `0 ≤ p < 1`, `R_p → R₀` as `T → ∞`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, Lemma 7 (4). -/
theorem tendsto_pulseReproductionNumber_atTop (hA : 0 < P.A) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Tendsto (fun T => P.pulseReproductionNumber T p) atTop (𝓝 P.basicReproductionNumber) := by
  have h : Tendsto (fun T => P.basicReproductionNumber * (log (1 - p) / (P.A * T) + 1)) atTop
      (𝓝 (P.basicReproductionNumber * (0 + 1))) :=
    ((tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hA)).add_const 1).const_mul _
  rw [zero_add, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [pulseReproductionNumber_eq hA hT hp0 hp1]

/-- **Lemma 7 (3), derivative in the period.** For `A > 0`, `T > 0` and `0 ≤ p < 1`,
`∂R_p/∂T = -R₀ log (1 - p) / (A T²)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, proof of Lemma 7 (3).
-/
theorem hasDerivAt_pulseReproductionNumber_period (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p)
    (hp1 : p < 1) :
    HasDerivAt (fun T => P.pulseReproductionNumber T p)
      (-(P.basicReproductionNumber * log (1 - p)) / (P.A * T ^ 2)) T := by
  have hd : HasDerivAt (fun T => P.basicReproductionNumber * (log (1 - p) / P.A * T⁻¹ + 1))
      (P.basicReproductionNumber * (log (1 - p) / P.A * -(T ^ 2)⁻¹)) T :=
    (((hasDerivAt_inv hT.ne').const_mul (log (1 - p) / P.A)).add_const 1).const_mul _
  have hev : (fun T => P.pulseReproductionNumber T p) =ᶠ[𝓝 T]
      fun T => P.basicReproductionNumber * (log (1 - p) / P.A * T⁻¹ + 1) := by
    filter_upwards [Ioi_mem_nhds hT] with T' hT'
    rw [pulseReproductionNumber_eq hA hT' hp0 hp1]
    congr 2
    field_simp
  convert hd.congr_of_eventuallyEq hev using 1
  field_simp

/-- **Lemma 7 (3), derivative in the vaccinated fraction.** For `A > 0`, `T > 0` and `0 < p < 1`,
`∂R_p/∂p = -R₀ / (A T (1 - p))`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, proof of Lemma 7 (3).
-/
theorem hasDerivAt_pulseReproductionNumber_fraction (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 < p)
    (hp1 : p < 1) :
    HasDerivAt (fun p => P.pulseReproductionNumber T p)
      (-P.basicReproductionNumber / (P.A * T * (1 - p))) p := by
  have hq : 0 < 1 - p := sub_pos.2 hp1
  have hl : HasDerivAt (fun p => log (1 - p)) (-1 / (1 - p)) p := by
    simpa using ((hasDerivAt_id p).const_sub 1).log hq.ne'
  have hd : HasDerivAt (fun p => P.basicReproductionNumber * (log (1 - p) / (P.A * T) + 1))
      (P.basicReproductionNumber * (-1 / (1 - p) / (P.A * T))) p :=
    ((hl.div_const (P.A * T)).add_const 1).const_mul _
  have hev : (fun p => P.pulseReproductionNumber T p) =ᶠ[𝓝 p]
      fun p => P.basicReproductionNumber * (log (1 - p) / (P.A * T) + 1) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with q hq'
    exact pulseReproductionNumber_eq hA hT hq'.1.le hq'.2
  convert hd.congr_of_eventuallyEq hev using 1
  field_simp

/-- **Lemma 7 (3), monotonicity in the period.** For `A > 0`, `R₀ > 0` and `0 < p < 1`, `R_p` is
strictly increasing in `T > 0`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, Lemma 7 (3). -/
theorem strictMonoOn_pulseReproductionNumber_period (hA : 0 < P.A)
    (hR : 0 < P.basicReproductionNumber) (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (fun T => P.pulseReproductionNumber T p) (Ioi 0) := by
  intro T₁ hT₁ T₂ hT₂ h
  simp only [mem_Ioi] at hT₁ hT₂
  simp only [pulseReproductionNumber_eq hA hT₁ hp0.le hp1,
    pulseReproductionNumber_eq hA hT₂ hp0.le hp1]
  have hl : log (1 - p) < 0 := log_neg (by linarith) (by linarith)
  have h1 : log (1 - p) / (P.A * T₁) < log (1 - p) / (P.A * T₂) := by
    rw [div_lt_div_iff₀ (mul_pos hA hT₁) (mul_pos hA hT₂)]
    have := mul_lt_mul_of_pos_left h hA
    nlinarith
  exact mul_lt_mul_of_pos_left (by linarith) hR

/-- **Lemma 7 (3), monotonicity in the vaccinated fraction.** For `A > 0`, `T > 0` and `R₀ > 0`,
`R_p` is strictly decreasing in `p ∈ [0, 1)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, Lemma 7 (3). -/
theorem strictAntiOn_pulseReproductionNumber_fraction (hA : 0 < P.A) (hT : 0 < T)
    (hR : 0 < P.basicReproductionNumber) :
    StrictAntiOn (fun p => P.pulseReproductionNumber T p) (Ico 0 1) := by
  intro p₁ hp₁ p₂ hp₂ h
  simp only [pulseReproductionNumber_eq hA hT hp₁.1 hp₁.2,
    pulseReproductionNumber_eq hA hT hp₂.1 hp₂.2]
  have hl : log (1 - p₂) < log (1 - p₁) := log_lt_log (by linarith [hp₂.2]) (by linarith)
  have h1 := div_lt_div_of_pos_right hl (mul_pos hA hT)
  exact mul_lt_mul_of_pos_left (by linarith) hR

end ReproductionNumber

section Floquet

variable {P}

/-- **Susceptible Floquet multiplier of the disease-free periodic solution.** For `A > 0`, `T > 0`
and `0 ≤ p < 1`, `λ₁ = e^{-AT} / (1 - p)` at `(𝒮, 0)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3, Eq. (21). -/
theorem floquetSusceptible_diseaseFree (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    P.floquetSusceptible T p (P.diseaseFree T p) = exp (-(P.A * T)) / (1 - p) := by
  have hq : 0 < 1 - p := sub_pos.2 hp1
  rw [floquetSusceptible, intervalIntegral_diseaseFree hA hT hp0 hp1,
    show P.A * T - 2 * (P.A * T + log (1 - p)) = -(P.A * T) - log (1 - p) - log (1 - p) by ring,
    exp_sub, exp_sub, exp_log hq]
  field_simp

/-- **Susceptible multiplier of the disease-free periodic solution below one.** For `A > 0`, `T > 0`
and `0 ≤ p < 1`, `λ₁ < 1` at `(𝒮, 0)` if and only if `p < p₁(T)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3. -/
theorem floquetSusceptible_diseaseFree_lt_one_iff (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p)
    (hp1 : p < 1) : P.floquetSusceptible T p (P.diseaseFree T p) < 1 ↔ p < P.p₁ T := by
  rw [floquetSusceptible_diseaseFree hA hT hp0 hp1, div_lt_one (sub_pos.2 hp1), p₁]
  constructor <;> intro h <;> linarith

/-- **Infected Floquet multiplier of the disease-free periodic solution.** For `A > 0`, `T > 0` and
`0 ≤ p < 1`, `λ₂ = exp (β₀ (A T + log (1 - p)) - (σ + g) T)` at `(𝒮, 0)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3, Eq. (22). -/
theorem floquetInfected_diseaseFree (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    P.floquetInfected T (P.diseaseFree T p) =
      exp (P.β₀ * (P.A * T + log (1 - p)) - (P.σ + P.g) * T) := by
  rw [floquetInfected, intervalIntegral_diseaseFree hA hT hp0 hp1]

private theorem exp_lt_one_iff' (x : ℝ) : exp x < 1 ↔ x < 0 := by
  rw [← exp_zero, exp_lt_exp]

/-- **Infected multiplier of the disease-free periodic solution below one.** For
`A, β₀, σ + g, T > 0` and `0 ≤ p < 1`, `λ₂ < 1` at `(𝒮, 0)` if and only if `R_p < 1`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3. -/
theorem floquetInfected_diseaseFree_lt_one_iff (hA : 0 < P.A) (hβ : 0 < P.β₀)
    (hσg : 0 < P.σ + P.g) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    P.floquetInfected T (P.diseaseFree T p) < 1 ↔ P.pulseReproductionNumber T p < 1 := by
  have hc : 0 < P.criticalLevel := div_pos hσg hβ
  have hS : P.criticalLevel * P.β₀ = P.σ + P.g := div_mul_cancel₀ _ hβ.ne'
  rw [floquetInfected_diseaseFree hA hT hp0 hp1, exp_lt_one_iff',
    pulseReproductionNumber_eq_div hA hT hp0 hp1, div_lt_one (mul_pos hc hT)]
  constructor
  · intro h
    by_contra h'
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h') hβ.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hβ]

/-- **Infected multiplier of the disease-free periodic solution equal to one.** For
`A, β₀, σ + g, T > 0` and `0 ≤ p < 1`, `λ₂ = 1` at `(𝒮, 0)` if and only if `R_p = 1`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 6, proof of Lemma 7 (2).
-/
theorem floquetInfected_diseaseFree_eq_one_iff (hA : 0 < P.A) (hβ : 0 < P.β₀)
    (hσg : 0 < P.σ + P.g) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    P.floquetInfected T (P.diseaseFree T p) = 1 ↔ P.pulseReproductionNumber T p = 1 := by
  have hc : 0 < P.criticalLevel := div_pos hσg hβ
  have hS : P.criticalLevel * P.β₀ = P.σ + P.g := div_mul_cancel₀ _ hβ.ne'
  rw [floquetInfected_diseaseFree hA hT hp0 hp1, exp_eq_one_iff,
    pulseReproductionNumber_eq_div hA hT hp0 hp1, div_eq_one_iff_eq (mul_pos hc hT).ne']
  constructor
  · intro h
    have h2 : P.β₀ * (P.A * T + log (1 - p) - P.criticalLevel * T) = 0 := by
      linear_combination h - T * hS
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hβ.ne'
    · linarith
  · intro h
    linear_combination P.β₀ * h + T * hS

/-- **Floquet criterion for the disease-free periodic solution.** For `A, β₀, σ + g, T > 0` and
`0 ≤ p < 1`, both multipliers `λ₁` and `λ₂` of `(𝒮, 0)` are below one if and only if
`p₂(T) < p < p₁(T)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, Proposition 3 (2) and
its proof. -/
theorem floquet_diseaseFree_lt_one_iff (hA : 0 < P.A) (hβ : 0 < P.β₀)
    (hσg : 0 < P.σ + P.g) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    P.floquetSusceptible T p (P.diseaseFree T p) < 1 ∧
        P.floquetInfected T (P.diseaseFree T p) < 1 ↔ P.p₂ T < p ∧ p < P.p₁ T := by
  rw [floquetSusceptible_diseaseFree_lt_one_iff hA hT hp0 hp1,
    floquetInfected_diseaseFree_lt_one_iff hA hβ hσg hT hp0 hp1,
    pulseReproductionNumber_lt_one_iff hA hβ hσg hT hp0 hp1, and_comm]

/-- **Susceptible Floquet multiplier of the trivial solution.** `λ₁ = (1 - p) e^{AT}` at `(0, 0)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3. -/
theorem floquetSusceptible_zero : P.floquetSusceptible T p 0 = (1 - p) * exp (P.A * T) := by
  simp [floquetSusceptible]

/-- **Susceptible multiplier of the trivial solution below one.** `λ₁ < 1` at `(0, 0)` if and only
if `p > p₁(T)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3 (1). -/
theorem floquetSusceptible_zero_lt_one_iff :
    P.floquetSusceptible T p 0 < 1 ↔ P.p₁ T < p := by
  rw [floquetSusceptible_zero, mul_comm]
  exact P.mul_lt_one_iff

/-- **Infected Floquet multiplier of the trivial solution.** `λ₂ = e^{-(σ + g) T}` at `(0, 0)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3. -/
theorem floquetInfected_zero : P.floquetInfected T 0 = exp (-((P.σ + P.g) * T)) := by
  simp [floquetInfected]

/-- **Infected multiplier of the trivial solution below one.** For `σ + g > 0` and `T > 0`, `λ₂ < 1`
at `(0, 0)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3 (1). -/
theorem floquetInfected_zero_lt_one (hσg : 0 < P.σ + P.g) (hT : 0 < T) :
    P.floquetInfected T 0 < 1 := by
  rw [floquetInfected_zero, exp_lt_one_iff']
  nlinarith

end Floquet

/-- **Solution of the variational equation along a disease-free state.** `(s, i)` solves the linear
part of system (20), with a disease-free state `S` in place of `𝒮`: `s' = (A - 2 S) s - β₀ S i` and
`i' = (β₀ S - (σ + g)) i` (the matrix `𝒥(t)` of the source) on every open interval
`(nT, (n + 1) T)`, `n ≥ 0`. It is right-continuous at every pulse time `nT`, `n ≥ 0`, and at every
pulse time `(n + 1) T` the component `s` has a left limit `s((n + 1) T⁻)` with
`s((n + 1) T) = (1 - p) s((n + 1) T⁻)`, while `i` is left-continuous there.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3, system (20) and the matrix `𝒥(t)`. -/
structure IsLinearizedSolution (T p : ℝ) (S s i : ℝ → ℝ) : Prop where
  /-- The susceptible variational equation between the pulses. -/
  hasDerivAt_s : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
    HasDerivAt s ((P.A - 2 * S t) * s t - P.β₀ * S t * i t) t
  /-- The infected variational equation between the pulses. -/
  hasDerivAt_i : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
    HasDerivAt i ((P.β₀ * S t - (P.σ + P.g)) * i t) t
  /-- Right continuity of `s` at the pulse times. -/
  right_s : ∀ n : ℕ, ContinuousWithinAt s (Ici ((n : ℝ) * T)) (n * T)
  /-- Right continuity of `i` at the pulse times. -/
  right_i : ∀ n : ℕ, ContinuousWithinAt i (Ici ((n : ℝ) * T)) (n * T)
  /-- The pulse: a left limit `L` with `s((n + 1) T) = (1 - p) L`. -/
  pulse_s : ∀ n : ℕ, ∃ L, Tendsto s (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 L) ∧
    s ((n + 1) * T) = (1 - p) * L
  /-- `i` does not jump: left continuity at the pulse times. -/
  pulse_i : ∀ n : ℕ, Tendsto i (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 (i ((n + 1) * T)))

section Monodromy

private theorem linear_aux {x a : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (ha : ContinuousOn a (Ioo l r)) (hai : IntervalIntegrable a volume l r)
    (hx : ∀ t ∈ Ioo l r, HasDerivAt x (a t * x t) t)
    (hl : ContinuousWithinAt x (Ici l) l) :
    ContinuousOn (fun t => ∫ s in l..t, a s) (Icc l r) ∧
      ∀ t ∈ Ioo l r, x t * exp (-∫ s in l..t, a s) = x l := by
  set F : ℝ → ℝ := fun t => ∫ s in l..t, a s with hF
  have hFc : ContinuousOn F (Icc l r) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := a) (a := l)
      (b := r) ((intervalIntegrable_iff_integrableOn_Icc_of_le hlr.le).1 hai |>.mono_set
        (by rw [uIcc_of_le hlr.le]))
    rwa [uIcc_of_le hlr.le] at this
  refine ⟨hFc, ?_⟩
  have hFd : ∀ t ∈ Ioo l r, HasDerivAt F (a t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right
      (hai.mono_set (by
        rw [uIcc_of_le hlr.le, uIcc_of_le ht.1.le]
        exact Icc_subset_Icc_right ht.2.le))
      (ha.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (ha.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  set h : ℝ → ℝ := fun t => x t * exp (-F t) with hh
  have hhd : ∀ t ∈ Ioo l r, HasDerivAt h 0 t := by
    intro t ht
    have := (hx t ht).mul ((hFd t ht).neg.exp)
    convert this using 1
    ring
  have hconst : ∀ t ∈ Ioo l r, ∀ u ∈ Ioo l r, h t = h u := fun t ht u hu =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hhd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hhd y hy).deriv) ht hu
  have hFl : F l = 0 := by simp [hF]
  have hcl : ContinuousWithinAt h (Ioi l) l := by
    have h1 : ContinuousWithinAt F (Ici l) l :=
      (hFc l ⟨le_rfl, hlr.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hlr)
    exact (hl.mul h1.neg.rexp).mono Ioi_subset_Ici_self
  intro t ht
  have hlim : Tendsto h (𝓝[>] l) (𝓝 (h t)) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hlr)
      fun u hu => hconst t ht u hu)
  have := tendsto_nhds_unique hlim hcl.tendsto
  simpa [hh, hFl] using this

private theorem linear_formula {x a : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (ha : ContinuousOn a (Ioo l r)) (hai : IntervalIntegrable a volume l r)
    (hx : ∀ t ∈ Ioo l r, HasDerivAt x (a t * x t) t)
    (hl : ContinuousWithinAt x (Ici l) l) {L : ℝ} (hr : Tendsto x (𝓝[<] r) (𝓝 L)) :
    L = x l * exp (∫ s in l..r, a s) := by
  obtain ⟨hFc, hconst⟩ := linear_aux hlr ha hai hx hl
  have hFr : ContinuousWithinAt (fun t => ∫ s in l..t, a s) (Iio r) r :=
    ((hFc r ⟨hlr.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hlr)).mono
      Iio_subset_Iic_self
  have h1 : Tendsto (fun t => x t * exp (-∫ s in l..t, a s)) (𝓝[<] r)
      (𝓝 (L * exp (-∫ s in l..r, a s))) := hr.mul hFr.tendsto.neg.rexp
  have h2 : Tendsto (fun t => x t * exp (-∫ s in l..t, a s)) (𝓝[<] r) (𝓝 (x l)) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hlr)
      fun u hu => (hconst u hu).symm)
  have := tendsto_nhds_unique h1 h2
  rw [← this, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

variable {P}

/-- **The infected Floquet multiplier is the period map of the variational equation.** For `T > 0`
and a disease-free state `S` continuous on `(0, T)` and interval integrable on `[0, T]`, every
solution `(s, i)` of the variational equation satisfies `i(T) = λ₂ i(0)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3 (the monodromy matrix). -/
theorem IsLinearizedSolution.infected_period {S s i : ℝ → ℝ}
    (h : P.IsLinearizedSolution T p S s i) (hT : 0 < T) (hS : ContinuousOn S (Ioo 0 T))
    (hSi : IntervalIntegrable S volume 0 T) :
    i T = P.floquetInfected T S * i 0 := by
  have h0 := h.pulse_i 0
  have hr := h.right_i 0
  simp only [CharP.cast_eq_zero, zero_add, one_mul, zero_mul] at h0 hr
  have hai : IntervalIntegrable (fun t => P.β₀ * S t - (P.σ + P.g)) volume 0 T :=
    (hSi.const_mul P.β₀).sub intervalIntegrable_const
  have hx : ∀ t ∈ Ioo 0 T, HasDerivAt i ((P.β₀ * S t - (P.σ + P.g)) * i t) t := fun t ht =>
    h.hasDerivAt_i 0 t (by simpa using ht)
  rw [linear_formula (a := fun t => P.β₀ * S t - (P.σ + P.g)) hT
      ((continuousOn_const.mul hS).sub continuousOn_const) hai hx hr h0,
    floquetInfected, intervalIntegral.integral_sub (hSi.const_mul P.β₀) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm (P.σ + P.g), mul_comm (i 0)]

/-- **The susceptible Floquet multiplier is the period map of the variational equation.** Under the
same hypotheses, every solution `(s, i)` of the variational equation with `i(0) = 0` satisfies
`s(T) = λ₁ s(0)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 7, proof of Proposition
3 (the monodromy matrix). -/
theorem IsLinearizedSolution.susceptible_period {S s i : ℝ → ℝ}
    (h : P.IsLinearizedSolution T p S s i) (hT : 0 < T) (hS : ContinuousOn S (Ioo 0 T))
    (hSi : IntervalIntegrable S volume 0 T) (hi : i 0 = 0) :
    s T = P.floquetSusceptible T p S * s 0 := by
  have hr := h.right_i 0
  simp only [CharP.cast_eq_zero, zero_mul] at hr
  have hai : IntervalIntegrable (fun t => P.β₀ * S t - (P.σ + P.g)) volume 0 T :=
    (hSi.const_mul P.β₀).sub intervalIntegrable_const
  have hx : ∀ t ∈ Ioo 0 T, HasDerivAt i ((P.β₀ * S t - (P.σ + P.g)) * i t) t := fun t ht =>
    h.hasDerivAt_i 0 t (by simpa using ht)
  have hi0 : ∀ t ∈ Ioo 0 T, i t = 0 := by
    intro t ht
    have := (linear_aux (a := fun t => P.β₀ * S t - (P.σ + P.g)) hT
      ((continuousOn_const.mul hS).sub continuousOn_const) hai hx hr).2 t ht
    rw [hi] at this
    simpa [(exp_pos _).ne'] using this
  obtain ⟨L, hL, hsT⟩ := h.pulse_s 0
  have hrs := h.right_s 0
  simp only [CharP.cast_eq_zero, zero_add, one_mul, zero_mul] at hL hsT hrs
  have hbi : IntervalIntegrable (fun t => P.A - 2 * S t) volume 0 T :=
    intervalIntegrable_const.sub (hSi.const_mul 2)
  have hxs : ∀ t ∈ Ioo 0 T, HasDerivAt s ((P.A - 2 * S t) * s t) t := by
    intro t ht
    have := h.hasDerivAt_s 0 t (by simpa using ht)
    rwa [hi0 t ht, mul_zero, sub_zero] at this
  rw [hsT, linear_formula (a := fun t => P.A - 2 * S t) hT
      (continuousOn_const.sub (continuousOn_const.mul hS)) hbi hxs hrs hL,
    floquetSusceptible, intervalIntegral.integral_sub intervalIntegrable_const (hSi.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm T P.A]
  ring

/-- **Continuity of the disease-free solution between pulses.** For `A > 0`, `T > 0` and
`0 ≤ p < 1`, `𝒮` is continuous on `(0, T)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 6. -/
theorem continuousOn_diseaseFree (hA : 0 < P.A) (hT : 0 < T) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ContinuousOn (P.diseaseFree T p) (Ioo 0 T) := fun t ht =>
  ((isSolution_diseaseFree hA hT hp0 hp1).hasDerivAt_S 0 t
    (by simpa using ht)).continuousAt.continuousWithinAt

end Monodromy

section Eradication

variable {P} {S I : ℝ → ℝ}

private theorem mem_Ico_floor (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Ico ((⌊t / T⌋₊ : ℝ) * T) ((⌊t / T⌋₊ + 1) * T) := by
  constructor
  · have := Nat.floor_le (div_nonneg ht hT.le)
    rwa [le_div_iff₀ hT] at this
  · have := Nat.lt_floor_add_one (t / T)
    rwa [div_lt_iff₀ hT] at this

private theorem IsSolution.susceptible_le (h : P.IsSolution T p S I) (hβ : 0 ≤ P.β₀)
    (hT : 0 < T) (hp1 : p ≤ 1) (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (n : ℕ) :
    (∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T), S t ≤ exp (P.A * (t - n * T)) * S (n * T)) ∧
      S ((n + 1) * T) ≤ (1 - p) * exp (P.A * T) * S (n * T) := by
  have hab : (n : ℝ) * T < (n + 1) * T := by nlinarith
  have ha0 : 0 ≤ (n : ℝ) * T := by positivity
  set f : ℝ → ℝ := fun t => S t * exp (-(P.A * t)) with hf
  have hd : ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T), HasDerivAt f
      ((S t * (P.A - S t) - P.β₀ * I t * S t) * exp (-(P.A * t)) +
        S t * (exp (-(P.A * t)) * -(P.A * 1))) t := fun t ht =>
    (h.hasDerivAt_S n t ht).mul ((((hasDerivAt_id t).const_mul P.A).neg).exp)
  have hanti : AntitoneOn f (Ico ((n : ℝ) * T) ((n + 1) * T)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h1 | h1
      · rw [← h1]
        exact ((h.right_S n).mul (Continuous.continuousWithinAt (by fun_prop))).mono
          Ico_subset_Ici_self
      · exact (hd t ⟨h1, ht.2⟩).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      rw [(hd t ht).deriv]
      have h0 : 0 ≤ t := ha0.trans ht.1.le
      have := hS t h0
      have := hI t h0
      have := exp_pos (-(P.A * t))
      have : 0 ≤ P.β₀ * I t * S t := by positivity
      nlinarith [sq_nonneg (S t)]
  have hle : ∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T), S t ≤ exp (P.A * (t - n * T)) * S (n * T) := by
    intro t ht
    have h1 := hanti ⟨le_rfl, hab⟩ ht ht.1
    simp only [hf] at h1
    have h2 : exp (P.A * (t - n * T)) = exp (P.A * t) * exp (-(P.A * (n * T))) := by
      rw [← exp_add]; ring_nf
    rw [h2]
    have h3 := exp_pos (P.A * t)
    have h4 : S t = S t * exp (-(P.A * t)) * exp (P.A * t) := by
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    rw [h4]
    nlinarith
  refine ⟨hle, ?_⟩
  obtain ⟨L, hL, hSb⟩ := h.pulse_S n
  have hLle : L ≤ exp (P.A * T) * S (n * T) := by
    have hlim : Tendsto S (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 L) := hL
    have hc : ContinuousWithinAt (fun t => exp (P.A * (t - n * T)) * S (n * T)) (Iio ((n + 1) * T))
        ((n + 1) * T) := Continuous.continuousWithinAt (by fun_prop)
    have := le_of_tendsto_of_tendsto hlim hc.tendsto
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun t ht => hle t (Ioo_subset_Ico_self ht))
    convert this using 2
    ring_nf
  rw [hSb, mul_assoc]
  exact mul_le_mul_of_nonneg_left hLle (sub_nonneg.2 hp1)

/-- **Eradication of the susceptibles above the saddle-node curve.** For `A > 0`, `β₀ ≥ 0`, `T > 0`
and `p₁(T) < p ≤ 1`, the susceptibles of every solution that is nonnegative on `[0, ∞)` tend to `0`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A (1) and
(2). -/
theorem IsSolution.tendsto_susceptible_of_p₁_lt (h : P.IsSolution T p S I) (hA : 0 < P.A)
    (hβ : 0 ≤ P.β₀) (hT : 0 < T) (hp : P.p₁ T < p) (hp1 : p ≤ 1) (hS : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) : Tendsto S atTop (𝓝 0) := by
  set q := (1 - p) * exp (P.A * T) with hq
  have hq0 : 0 ≤ q := mul_nonneg (sub_nonneg.2 hp1) (exp_pos _).le
  have hq1 : q < 1 := by rw [hq, mul_comm]; exact P.mul_lt_one_iff.2 hp
  have hpow : ∀ n : ℕ, S (n * T) ≤ q ^ n * S 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := (h.susceptible_le hβ hT hp1 hS hI k).2
      push_cast
      calc S ((k + 1) * T) ≤ q * S (k * T) := this
        _ ≤ q * (q ^ k * S 0) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (k + 1) * S 0 := by ring
  have hbound : ∀ t, 0 ≤ t → S t ≤ exp (P.A * T) * S 0 * q ^ ⌊t / T⌋₊ := by
    intro t ht
    have hmem := mem_Ico_floor hT ht
    have h1 := (h.susceptible_le hβ hT hp1 hS hI ⌊t / T⌋₊).1 t hmem
    have h2 : exp (P.A * (t - ⌊t / T⌋₊ * T)) ≤ exp (P.A * T) := by
      apply exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ hA.le
      linarith [hmem.2]
    have hn0 : 0 ≤ S (⌊t / T⌋₊ * T) := hS _ (by positivity)
    calc S t ≤ exp (P.A * (t - ⌊t / T⌋₊ * T)) * S (⌊t / T⌋₊ * T) := h1
      _ ≤ exp (P.A * T) * S (⌊t / T⌋₊ * T) := mul_le_mul_of_nonneg_right h2 hn0
      _ ≤ exp (P.A * T) * (q ^ ⌊t / T⌋₊ * S 0) :=
          mul_le_mul_of_nonneg_left (hpow _) (exp_pos _).le
      _ = exp (P.A * T) * S 0 * q ^ ⌊t / T⌋₊ := by ring
  have hlim : Tendsto (fun t => exp (P.A * T) * S 0 * q ^ ⌊t / T⌋₊) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
      (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT))).const_mul
        (exp (P.A * T) * S 0)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using hS t ht
  · filter_upwards [eventually_ge_atTop 0] with t ht using hbound t ht

private theorem continuousOn_Icc_of_isSolution (h : P.IsSolution T p S I) (n : ℕ) :
    ContinuousOn I (Icc ((n : ℝ) * T) ((n + 1) * T)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · rw [← h1]
    exact (h.right_I n).mono Icc_subset_Ici_self
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · rw [h2]
    exact (continuousWithinAt_Iio_iff_Iic.1 (h.pulse_I n)).mono Icc_subset_Iic_self
  exact (h.hasDerivAt_I n t ⟨h1, h2⟩).continuousAt.continuousWithinAt

/-- **Extinction of the infected once the susceptibles vanish.** For `σ + g > 0` and `T > 0`, if the
susceptibles of a solution tend to `0` and its infected are nonnegative on `[0, ∞)`, then the
infected tend to `0`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 9, proof of Lemma 9 (the
same estimate with `𝒮 + ε` replaced by `ε`). -/
theorem IsSolution.tendsto_infected_of_tendsto_susceptible (h : P.IsSolution T p S I)
    (hσg : 0 < P.σ + P.g) (hT : 0 < T) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hS0 : Tendsto S atTop (𝓝 0)) : Tendsto I atTop (𝓝 0) := by
  set c := (P.σ + P.g) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hev : ∀ᶠ t in atTop, P.β₀ * S t < c := by
    have h0 : Tendsto (fun t => P.β₀ * S t) atTop (𝓝 0) := by simpa using hS0.const_mul P.β₀
    exact h0.eventually (gt_mem_nhds hc0)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 hev
  set N := ⌈max t₁ 0 / T⌉₊ with hN
  have hNT : max t₁ 0 ≤ N * T := by
    have := Nat.le_ceil (max t₁ 0 / T)
    rwa [div_le_iff₀ hT] at this
  set G : ℝ → ℝ := fun t => I t * exp (c * t) with hG
  have hstep : ∀ n : ℕ, N ≤ n → AntitoneOn G (Icc ((n : ℝ) * T) ((n + 1) * T)) := by
    intro n hn
    have hnT : (N : ℝ) * T ≤ n * T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hT.le
    have hd : ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T), HasDerivAt G
        ((P.β₀ * I t * S t - (P.σ + P.g) * I t) * exp (c * t) + I t * (exp (c * t) * (c * 1))) t :=
      fun t ht => (h.hasDerivAt_I n t ht).mul (((hasDerivAt_id t).const_mul c).exp)
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (continuousOn_Icc_of_isSolution h n).mul (Continuous.continuousOn (by fun_prop))
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hd t ht).deriv]
      have ht1 : t₁ ≤ t := by linarith [le_max_left t₁ 0, ht.1]
      have h0 : 0 ≤ t := by linarith [le_max_right t₁ 0, ht.1]
      have hb := ht₁ t ht1
      have hIt := hI t h0
      have he := exp_pos (c * t)
      have : I t * (P.β₀ * S t - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hIt (by linarith)
      have : 0 ≤ I t * exp (c * t) := mul_nonneg hIt he.le
      nlinarith
  have hchain : ∀ k : ℕ, G ((N + k : ℕ) * T) ≤ G (N * T) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : ((N + k : ℕ) : ℝ) * T ≤ ((N + k : ℕ) + 1) * T := by nlinarith
      have := hstep (N + k) (by omega) ⟨le_rfl, hlt⟩ ⟨hlt, le_rfl⟩ hlt
      have e : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e]
      exact this.trans ih
  have hbound : ∀ t, N * T ≤ t → I t ≤ G (N * T) * exp (-(c * t)) := by
    intro t ht
    have ht0 : 0 ≤ t := (le_max_right t₁ 0).trans (hNT.trans ht)
    have hmem := mem_Ico_floor hT ht0
    set n := ⌊t / T⌋₊ with hn
    have hNn : N ≤ n := by
      have : (N : ℝ) * T < (n + 1) * T := lt_of_le_of_lt ht hmem.2
      have : (N : ℝ) < n + 1 := lt_of_mul_lt_mul_right this hT.le
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have h1 := hstep n hNn ⟨le_rfl, by nlinarith⟩ ⟨hmem.1, hmem.2.le⟩ hmem.1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hNn
    rw [hk] at h1
    have h2 := (h1.trans (hchain k))
    simp only [hG] at h2
    have he := exp_pos (c * t)
    have h3 : I t = I t * exp (c * t) * exp (-(c * t)) := by
      rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [h3]
    exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le
  have hlim : Tendsto (fun t => G (N * T) * exp (-(c * t))) atTop (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc0)).const_mul
      (G (N * T))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using hI t ht
  · filter_upwards [eventually_ge_atTop ((N : ℝ) * T)] with t ht using hbound t ht

/-- **Theorem A (1) and (2).** For `A > 0`, `β₀ ≥ 0`, `σ + g > 0`, `T > 0` and `p₁(T) < p ≤ 1`,
every solution that is nonnegative on `[0, ∞)` tends to the trivial solution `(0, 0)`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A (1) and
(2). -/
theorem IsSolution.tendsto_of_p₁_lt (h : P.IsSolution T p S I) (hA : 0 < P.A)
    (hβ : 0 ≤ P.β₀) (hσg : 0 < P.σ + P.g) (hT : 0 < T) (hp : P.p₁ T < p) (hp1 : p ≤ 1)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) :
    Tendsto S atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0) := by
  have hS0 := h.tendsto_susceptible_of_p₁_lt hA hβ hT hp hp1 hS hI
  exact ⟨hS0, h.tendsto_infected_of_tendsto_susceptible hσg hT hI hS0⟩

end Eradication

section Stroboscopic

variable {P} {S : ℝ → ℝ}

/-- **Lemma 5 (1).** For `A > 0` and `T > 0`, if `(S, 0)` is a solution and `S(nT) > 0`, then
`S((n + 1) T) = F_S(S(nT))`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 5, Lemma 5 (1) and Eqs.
(12)–(17). -/
theorem IsSolution.succ_eq_strobe (h : P.IsSolution T p S 0) (hA : 0 < P.A) (hT : 0 < T)
    (n : ℕ) (hpos : 0 < S (n * T)) : S ((n + 1) * T) = P.strobe T p (S (n * T)) := by
  set x₀ := S (n * T) with hx₀
  set x : ℝ → ℝ := fun s => S (n * T + s) with hx
  have hxd : ∀ s ∈ Ioo 0 T, HasDerivAt x (P.A * x s * (1 - x s / P.A)) s := by
    intro s hs
    have h1 := h.hasDerivAt_S n (n * T + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := h1.comp_const_add (n * T) s
    convert h2 using 1
    simp only [Pi.zero_apply, hx]
    field_simp
    ring
  have hx0 : ContinuousWithinAt x (Ici 0) 0 :=
    (h.right_S n).comp_of_eq (f := fun s => (n : ℝ) * T + s)
      (continuousWithinAt_const.add continuousWithinAt_id)
      (fun s hs => by simp only [mem_Ici] at hs ⊢; linarith) (add_zero _)
  have hderiv0 : HasDerivWithinAt x (P.A * x 0 * (1 - x 0 / P.A)) (Ici 0) 0 := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 T)
    · exact fun s hs => (hxd s hs).differentiableAt.differentiableWithinAt
    · exact hx0.mono (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)
    · exact Ioo_mem_nhdsGT hT
    · have hc : ContinuousWithinAt (fun s => P.A * x s * (1 - x s / P.A)) (Ioi 0) 0 :=
        ((continuousWithinAt_const.mul (hx0.mono Ioi_subset_Ici_self)).mul
          (continuousWithinAt_const.sub ((hx0.mono Ioi_subset_Ici_self).div_const _)))
      exact hc.tendsto.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hT)
        fun s hs => ((hxd s hs).deriv).symm)
  have heq : ∀ s ∈ Ico 0 T, x s = logistic P.A P.A x₀ s := by
    intro s hs
    have hτ : s < (s + T) / 2 := by linarith [hs.2]
    have hτT : (s + T) / 2 < T := by linarith [hs.2]
    refine MathlibExt.Biology.Dynamics.Logistic.eqOn_logistic_of_hasDerivWithinAt hA hpos hA.le
      ?_ ?_ (by simp [hx, hx₀]) ⟨hs.1, hτ.le⟩
    · intro u hu
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0]; exact hx0.mono Icc_subset_Ici_self
      · exact (hxd u ⟨h0, by linarith [hu.2]⟩).continuousAt.continuousWithinAt
    · intro u hu
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0]; exact hderiv0
      · exact (hxd u ⟨h0, by linarith [hu.2]⟩).hasDerivWithinAt
  have hden : 0 < P.A + x₀ * (exp (P.A * T) - 1) :=
    MathlibExt.Biology.Dynamics.Logistic.logistic_denom_pos hA hpos
      (Or.inl (mul_pos hA hT).le)
  obtain ⟨L, hL, hSb⟩ := h.pulse_S n
  have hlim : Tendsto x (𝓝[<] T) (𝓝 L) := by
    refine hL.comp (f := fun s => (n : ℝ) * T + s) (x := 𝓝[<] T) ?_
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s => (n : ℝ) * T + s) (𝓝[<] T) (𝓝 ((n * T + T))) :=
          (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
        convert this using 2; ring
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [mem_Iio] at hs ⊢; linarith
  have hlog : Tendsto x (𝓝[<] T) (𝓝 (logistic P.A P.A x₀ T)) := by
    have hc := (hasDerivAt_logistic hA.ne' hden.ne').continuousAt
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    exact Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hT) fun s hs => (heq s ⟨hs.1.le, hs.2⟩).symm
  have hLeq := tendsto_nhds_unique hlim hlog
  rw [hSb, hLeq, logistic, strobe]
  ring

end Stroboscopic

end Params

end Domains.Biology.Epidemiology.PulseVaccinationLogisticSI
