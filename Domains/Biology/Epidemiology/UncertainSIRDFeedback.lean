/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.TimeVaryingScalarRecursion
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.IdentDistrib

/-!
# Linear feedback control of an uncertain discrete-time SIRD model

On day `k = 0, 1, …` the susceptible, infected, recovered and deceased counts
`S(k), I(k), R(k), D(k)` of Hsieh's uncertain SIRD model evolve under a control `u(k)` by

`S(k + 1) = S(k) - δ(k) I(k)`, `I(k + 1) = (1 + δ(k)) I(k) - v(k) u(k) - d(k) I(k)`,
`R(k + 1) = R(k) + v(k) u(k)`, `D(k + 1) = D(k) + d(k) I(k)`,

from `(S₀, I₀, 0, 0)`, where `δ(k) ∈ [0, δ_max]` is the growth rate of undetected or asymptomatic
infections, `v(k) ∈ [v_min, v_max]` with `0 < v_min ≤ v_max ≤ 1` the effectiveness of the
control and `d(k) ∈ [0, d_max]` with `d_max < 1` the death rate. Under the linear feedback
`u(k) = K I(k)` the infected count is `I(k) = I₀ ∏_{j < k} (1 + δ(j) - v(j) K - d(j))`.

In the random model the three rate sequences are random variables on a probability space. The
structure `IsUncertainNoise` asks that they be measurable, take values in their ranges almost
surely, be identically distributed over days, that the daily triples `(δ(k), v(k), d(k))` be
independent over days, and that the three rates of each day be independent. Their laws are
otherwise arbitrary; no statement here asks the endpoints of the ranges to lie in the supports.

## Main definitions

* `Bounds`: the range bounds `δ_max`, `v_min`, `v_max`, `d_max` with their sign conditions.
* `InRanges`: deterministic rate sequences that stay in these ranges.
* `State`, `step`: the four counts and one day of the model under a control `u`.
* `trajectory`: the model under the linear feedback `u(k) = K I(k)`.
* `multiplier`: the daily factor `1 + δ - v K - d` of the infected count.
* `reproductionRatio`: the ratio `δ (S + I) / S / (v K + d)`.
* `IsUncertainNoise`, `randomTrajectory`: the random rates and the resulting random trajectory.

## Main results

* `ae_infected_gain_window`: if `δ_max / v_min < K < (1 - d_max) / v_max` and `I₀ > 0`, then
  almost surely `I(k) / I₀ → 0` and `I(k) < I₀` for every `k ≥ 1`.
* `ae_infected_le_initial_of_gain_eq`: if `δ_max < v_min (1 - d_max) / v_max`, `I₀ ≥ 0` and
  `K = δ_max / v_min`, then almost surely `I(k) ≤ I₀` for every `k`.
* `gain_window_nonempty_iff`: the almost-sure gain window is nonempty exactly when
  `δ_max < v_min (1 - d_max) / v_max`.
* `integral_infected`: `𝔼[I(k)] = I₀ (1 + δ̄ - v̄ K - d̄) ^ k` for every gain `K`, with `δ̄`,
  `v̄`, `d̄` the means of the rates.
* `integral_infected_gain_window`: if `(δ̄ - d̄) / v̄ < K < (1 - d_max) / v_max` and `I₀ > 0`,
  then `𝔼[I(k)] / I₀ → 0` and `𝔼[I(k)] ≤ I₀` for every `k`.
* `integral_infected_tendsto_zero_iff`: for `K < (1 - d_max) / v_max` and `I₀ > 0`, the ratio
  `𝔼[I(k)] / I₀` tends to `0` exactly when `K > (δ̄ - d̄) / v̄`.
* `integral_infected_eq_of_gain_eq`: at `K = (δ̄ - d̄) / v̄`, `𝔼[I(k)] = I₀` for every `k`.
* `mean_gain_window_nonempty`: if `δ̄ < (1 - d_max) v̄ / v_max`, the mean gain window is nonempty.
* Deterministic statements for rate sequences in the ranges: the product formula
  `infected_eq_prod`, positivity `infected_pos`, the geometric bound `infected_le_geometric`,
  `infected_lt_initial`, `tendsto_infected_div`, `summable_infected`, the telescoping sums
  `susceptible_eq`, `recovered_eq`, `deceased_eq`, the bounds `compartments_bounded` and the
  limits `tendsto_compartments` of the other three counts, and the comparisons
  `newInfections_lt_treated` and `treated_add_deaths_lt` behind the two ends of the gain window.
* `exists_gain_window_one_lt_reproductionRatio`: the gain window does not keep
  `reproductionRatio` less than one; for constant rates `δ = δ_max`, `v = v_min`, `d = 0` some
  gain in the window gives a ratio greater than one on day `0`.

## References

* C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020):
  Section 2.1 and Eq. (1) (model and assumptions), Sections 2.2–2.3 (control problems),
  Section 3.6 (linear policy), Lemmas 3.4, 3.5, 4.1, 4.3, 4.4 and 5.1, Theorem 4.2 with
  condition (7), Theorem 5.2 with condition (11) and Eq. (12).
  https://doi.org/10.48550/arXiv.2011.00790
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open MathlibExt.Analysis.ODE

namespace Domains.Biology.Epidemiology.UncertainSIRDFeedback

/-- **Range bounds of the uncertain SIRD model.** The bounds `δmax`, `vmin`, `vmax` and `dmax`
of the growth rate `δ(k) ∈ [0, δmax]` of undetected or asymptomatic infections, the control
effectiveness `v(k) ∈ [vmin, vmax]` and the death rate `d(k) ∈ [0, dmax]`, with
`0 ≤ δmax`, `0 < vmin ≤ vmax ≤ 1` and `0 ≤ dmax < 1`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
structure Bounds where
  δmax : ℝ
  vmin : ℝ
  vmax : ℝ
  dmax : ℝ
  δmax_nonneg : 0 ≤ δmax
  vmin_pos : 0 < vmin
  vmin_le_vmax : vmin ≤ vmax
  vmax_le_one : vmax ≤ 1
  dmax_nonneg : 0 ≤ dmax
  dmax_lt_one : dmax < 1

/-- **Rate sequences within the range bounds.** For bounds `B` and sequences `δ v d : ℕ → ℝ`,
`InRanges B δ v d` means that for every day `k`, `0 ≤ δ k ≤ B.δmax`,
`B.vmin ≤ v k ≤ B.vmax` and `0 ≤ d k ≤ B.dmax`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
def InRanges (B : Bounds) (δ v d : ℕ → ℝ) : Prop :=
  ∀ k, δ k ∈ Set.Icc 0 B.δmax ∧ v k ∈ Set.Icc B.vmin B.vmax ∧ d k ∈ Set.Icc 0 B.dmax

/-- **State of the SIRD model.** The susceptible, infected, recovered and deceased counts
`S`, `I`, `R`, `D` on one day.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
structure State where
  S : ℝ
  I : ℝ
  R : ℝ
  D : ℝ

/-- **One day of the uncertain SIRD model.** For the rates `δ v d : ℝ` of a day, a control
`u : ℝ` and a state `x = (S, I, R, D)`, `step δ v d u x` is the state of the next day,

`(S - δ I, (1 + δ) I - v u - d I, R + v u, D + d I)`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1, Eq. (1).
https://doi.org/10.48550/arXiv.2011.00790 -/
def step (δ v d u : ℝ) (x : State) : State :=
  ⟨x.S - δ * x.I, (1 + δ) * x.I - v * u - d * x.I, x.R + v * u, x.D + d * x.I⟩

/-- **Uncertain SIRD model under linear feedback.** For rate sequences `δ v d : ℕ → ℝ`, a gain
`K` and initial counts `S₀`, `I₀`, `trajectory δ v d K S₀ I₀ k` is the state on day `k` started
from `(S₀, I₀, 0, 0)` on day `0`, where day `k` applies `step (δ k) (v k) (d k) (K * I)` to the
state of that day, `I` being its infected count.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1, Eq. (1), and Section 3.6.
https://doi.org/10.48550/arXiv.2011.00790 -/
def trajectory (δ v d : ℕ → ℝ) (K S₀ I₀ : ℝ) : ℕ → State
  | 0 => ⟨S₀, I₀, 0, 0⟩
  | k + 1 => step (δ k) (v k) (d k) (K * (trajectory δ v d K S₀ I₀ k).I)
      (trajectory δ v d K S₀ I₀ k)

/-- **Daily multiplier of the infected count.** For rates `δ v d` and a gain `K`,
`multiplier δ v d K = 1 + δ - v * K - d`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1 (the factor `f(i)`).
https://doi.org/10.48550/arXiv.2011.00790 -/
def multiplier (δ v d K : ℝ) : ℝ := 1 + δ - v * K - d

/-- **Reproduction ratio of the controlled model.** For rates `δ v d`, a gain `K` and counts
`S`, `I`, `reproductionRatio δ v d K S I = δ * (S + I) / S / (v * K + d)`, with Lean's
convention that division by `0` gives `0`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1, remark on the epidemiology model (the ratio `R_0(k)`).
https://doi.org/10.48550/arXiv.2011.00790 -/
noncomputable def reproductionRatio (δ v d K S I : ℝ) : ℝ := δ * (S + I) / S / (v * K + d)

section Deterministic

variable {δ v d : ℕ → ℝ} {K S₀ I₀ : ℝ}

/-- **Infected count after one day of linear feedback.** For rate sequences `δ v d`, a gain
`K`, initial counts `S₀`, `I₀` and every day `k`, the infected count of
`trajectory δ v d K S₀ I₀` satisfies `I(k + 1) = multiplier (δ k) (v k) (d k) K * I(k)`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem infected_succ (k : ℕ) :
    (trajectory δ v d K S₀ I₀ (k + 1)).I =
      multiplier (δ k) (v k) (d k) K * (trajectory δ v d K S₀ I₀ k).I := by
  simp only [trajectory, step, multiplier]
  ring

/-- **Product formula for the infected count.** For rate sequences `δ v d`, a gain `K`,
initial counts `S₀`, `I₀` and every day `k`, the infected count of `trajectory δ v d K S₀ I₀` is
`I(k) = I₀ * ∏ j ∈ range k, multiplier (δ j) (v j) (d j) K`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem infected_eq_prod (k : ℕ) :
    (trajectory δ v d K S₀ I₀ k).I = I₀ * ∏ j ∈ range k, multiplier (δ j) (v j) (d j) K :=
  TimeVaryingScalarRecursion.eq_mul_prod_range (x := fun n => (trajectory δ v d K S₀ I₀ n).I)
    (fun n => infected_succ n) k

/-- **Susceptible count as a telescoping sum.** For rate sequences `δ v d`, a gain `K`, initial
counts `S₀`, `I₀` and every day `k`, the counts of `trajectory δ v d K S₀ I₀` satisfy
`S(k) = S₀ - ∑ j ∈ range k, δ j * I(j)`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.3.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem susceptible_eq (k : ℕ) :
    (trajectory δ v d K S₀ I₀ k).S =
      S₀ - ∑ j ∈ range k, δ j * (trajectory δ v d K S₀ I₀ j).I := by
  induction k with
  | zero => simp [trajectory]
  | succ k ih =>
    rw [sum_range_succ, ← sub_sub, ← ih]
    simp only [trajectory, step]

/-- **Recovered count as a telescoping sum.** For rate sequences `δ v d`, a gain `K`, initial
counts `S₀`, `I₀` and every day `k`, the counts of `trajectory δ v d K S₀ I₀` satisfy
`R(k) = ∑ j ∈ range k, v j * (K * I(j))`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Lemma 3.4.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem recovered_eq (k : ℕ) :
    (trajectory δ v d K S₀ I₀ k).R =
      ∑ j ∈ range k, v j * (K * (trajectory δ v d K S₀ I₀ j).I) := by
  induction k with
  | zero => simp [trajectory]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    simp only [trajectory, step]

/-- **Deceased count as a telescoping sum.** For rate sequences `δ v d`, a gain `K`, initial
counts `S₀`, `I₀` and every day `k`, the counts of `trajectory δ v d K S₀ I₀` satisfy
`D(k) = ∑ j ∈ range k, d j * I(j)`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Lemma 3.5, Eq. (5).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem deceased_eq (k : ℕ) :
    (trajectory δ v d K S₀ I₀ k).D = ∑ j ∈ range k, d j * (trajectory δ v d K S₀ I₀ j).I := by
  induction k with
  | zero => simp [trajectory]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    simp only [trajectory, step]

private lemma vmax_pos (B : Bounds) : 0 < B.vmax := B.vmin_pos.trans_le B.vmin_le_vmax

/-- **Positive daily multiplier for gains under the upper end.** For bounds `B`, rate
sequences `δ v d` with `InRanges B δ v d`, a gain `K < (1 - B.dmax) / B.vmax` and every day
`k`, `0 < multiplier (δ k) (v k) (d k) K`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1 (ii).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem multiplier_pos (B : Bounds) (hr : InRanges B δ v d) (hK : K < (1 - B.dmax) / B.vmax)
    (k : ℕ) : 0 < multiplier (δ k) (v k) (d k) K := by
  obtain ⟨⟨hδ0, -⟩, ⟨hv1, hv2⟩, ⟨-, hd2⟩⟩ := hr k
  have hK' : K * B.vmax < 1 - B.dmax := (lt_div_iff₀ (vmax_pos B)).1 hK
  have hvK : v k * K < 1 - B.dmax := by
    rcases le_or_gt 0 K with h | h
    · have := mul_le_mul_of_nonneg_right hv2 h
      linarith
    · have : v k * K < 0 := mul_neg_of_pos_of_neg (B.vmin_pos.trans_le hv1) h
      linarith [B.dmax_lt_one]
  unfold multiplier
  linarith

/-- **Worst-case bound on the daily multiplier.** For bounds `B`, rate sequences `δ v d` with
`InRanges B δ v d`, a gain `0 ≤ K` and every day `k`,
`multiplier (δ k) (v k) (d k) K ≤ 1 + B.δmax - B.vmin * K`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1 (i).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem multiplier_le (B : Bounds) (hr : InRanges B δ v d) (hK : 0 ≤ K) (k : ℕ) :
    multiplier (δ k) (v k) (d k) K ≤ 1 + B.δmax - B.vmin * K := by
  obtain ⟨⟨-, hδ2⟩, ⟨hv1, -⟩, ⟨hd0, -⟩⟩ := hr k
  have := mul_le_mul_of_nonneg_right hv1 hK
  unfold multiplier
  linarith

private lemma gain_nonneg (B : Bounds) (hK₁ : B.δmax / B.vmin < K) : 0 ≤ K :=
  (div_nonneg B.δmax_nonneg B.vmin_pos.le).trans hK₁.le

private lemma rate_lt_one (B : Bounds) (hK₁ : B.δmax / B.vmin < K) :
    1 + B.δmax - B.vmin * K < 1 := by
  have := (div_lt_iff₀ B.vmin_pos).1 hK₁
  linarith

/-- **Treatment outpaces new infections past the lower end.** For bounds `B`, rate sequences
`δ v d` with `InRanges B δ v d`, a gain `K > B.δmax / B.vmin`, an infected count `I > 0` and
every day `k`, the new infections are fewer than the treated cases: `δ k * I < v k * (K * I)`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Theorem 4.2 and its proof.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem newInfections_lt_treated (B : Bounds) (hr : InRanges B δ v d)
    (hK₁ : B.δmax / B.vmin < K) {I : ℝ} (hI : 0 < I) (k : ℕ) : δ k * I < v k * (K * I) := by
  obtain ⟨⟨-, hδ2⟩, ⟨hv1, -⟩, -⟩ := hr k
  have h1 := (div_lt_iff₀ B.vmin_pos).1 hK₁
  have h2 := mul_le_mul_of_nonneg_right hv1 (gain_nonneg B hK₁)
  have h3 : δ k < v k * K := by linarith
  calc δ k * I < (v k * K) * I := mul_lt_mul_of_pos_right h3 hI
    _ = v k * (K * I) := by ring

/-- **The control removes fewer than the infected under the upper end.** For bounds `B`, rate
sequences `δ v d` with `InRanges B δ v d`, a gain `K < (1 - B.dmax) / B.vmax`, an infected count
`I > 0` and every day `k`, treatment and deaths remove fewer than the infected count after new
infections: `v k * (K * I) + d k * I < (1 + δ k) * I`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.1 (ii).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem treated_add_deaths_lt (B : Bounds) (hr : InRanges B δ v d)
    (hK₂ : K < (1 - B.dmax) / B.vmax) {I : ℝ} (hI : 0 < I) (k : ℕ) :
    v k * (K * I) + d k * I < (1 + δ k) * I := by
  have h := mul_pos (multiplier_pos B hr hK₂ k) hI
  unfold multiplier at h
  nlinarith

/-- **Positivity of the infected count under the upper end.** For bounds `B`, rate sequences
`δ v d` with `InRanges B δ v d`, initial counts `S₀` and `I₀ > 0`, a gain
`K < (1 - B.dmax) / B.vmax` and every day `k`, `0 < I(k)` for `trajectory δ v d K S₀ I₀`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Lemma 4.1 (ii).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem infected_pos (B : Bounds) (hr : InRanges B δ v d) (hI₀ : 0 < I₀)
    (hK₂ : K < (1 - B.dmax) / B.vmax) (k : ℕ) : 0 < (trajectory δ v d K S₀ I₀ k).I :=
  TimeVaryingScalarRecursion.pos_of_pos (x := fun n => (trajectory δ v d K S₀ I₀ n).I)
    (fun n => infected_succ n) hI₀ (fun j => multiplier_pos B hr hK₂ j) k

/-- **Geometric decay of the infected count in the gain window.** For bounds `B`, rate
sequences `δ v d` with `InRanges B δ v d`, initial counts `S₀` and `I₀ > 0`, a gain `K` with
`B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax` and every day `k`, the infected count of
`trajectory δ v d K S₀ I₀` satisfies `I(k) ≤ I₀ * (1 + B.δmax - B.vmin * K) ^ k`, where
`0 ≤ 1 + B.δmax - B.vmin * K < 1`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Lemma 4.1 (i) and Theorem 4.2.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem infected_le_geometric (B : Bounds) (hr : InRanges B δ v d) (hI₀ : 0 < I₀)
    (hK₁ : B.δmax / B.vmin < K) (hK₂ : K < (1 - B.dmax) / B.vmax) (k : ℕ) :
    (trajectory δ v d K S₀ I₀ k).I ≤ I₀ * (1 + B.δmax - B.vmin * K) ^ k ∧
      0 ≤ 1 + B.δmax - B.vmin * K ∧ 1 + B.δmax - B.vmin * K < 1 := by
  have hK0 := gain_nonneg B hK₁
  have hle : ∀ j, |multiplier (δ j) (v j) (d j) K| ≤ 1 + B.δmax - B.vmin * K := fun j => by
    rw [abs_of_pos (multiplier_pos B hr hK₂ j)]
    exact multiplier_le B hr hK0 j
  have h := TimeVaryingScalarRecursion.abs_le_abs_mul_pow
    (x := fun n => (trajectory δ v d K S₀ I₀ n).I) (fun n => infected_succ n) hle k
  have h0 : (trajectory δ v d K S₀ I₀ 0).I = I₀ := rfl
  simp only [h0, abs_of_pos hI₀, abs_of_pos (infected_pos B hr hI₀ hK₂ k)] at h
  exact ⟨h, (abs_nonneg _).trans (hle 0), rate_lt_one B hK₁⟩

/-- **Strict drop of the infected count in the gain window.** For bounds `B`, rate
sequences `δ v d` with `InRanges B δ v d`, initial counts `S₀` and `I₀ > 0` and a gain `K` with
`B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax`, the infected count of
`trajectory δ v d K S₀ I₀` satisfies `I(k) < I₀` for every day `k ≥ 1`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Theorem 4.2 (ii).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem infected_lt_initial (B : Bounds) (hr : InRanges B δ v d) (hI₀ : 0 < I₀)
    (hK₁ : B.δmax / B.vmin < K) (hK₂ : K < (1 - B.dmax) / B.vmax) {k : ℕ} (hk : 1 ≤ k) :
    (trajectory δ v d K S₀ I₀ k).I < I₀ :=
  TimeVaryingScalarRecursion.lt_of_mem_Ico (x := fun n => (trajectory δ v d K S₀ I₀ n).I)
    (fun n => infected_succ n) hI₀
    (fun j => ⟨(multiplier_pos B hr hK₂ j).le,
      (multiplier_le B hr (gain_nonneg B hK₁) j).trans_lt (rate_lt_one B hK₁)⟩) hk

/-- **Decay of the infected ratio in the gain window.** For bounds `B`, rate sequences `δ v d`
with `InRanges B δ v d`, initial counts `S₀`, `I₀` and a gain `K` with
`B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax`, the infected count of
`trajectory δ v d K S₀ I₀` satisfies `I(k) / I₀ → 0` as `k → ∞`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Theorem 4.2 (i).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem tendsto_infected_div (B : Bounds) (hr : InRanges B δ v d)
    (hK₁ : B.δmax / B.vmin < K) (hK₂ : K < (1 - B.dmax) / B.vmax) :
    Tendsto (fun k => (trajectory δ v d K S₀ I₀ k).I / I₀) atTop (𝓝 0) := by
  have hle : ∀ j, |multiplier (δ j) (v j) (d j) K| ≤ 1 + B.δmax - B.vmin * K := fun j => by
    rw [abs_of_pos (multiplier_pos B hr hK₂ j)]
    exact multiplier_le B hr (gain_nonneg B hK₁) j
  have h := TimeVaryingScalarRecursion.tendsto_zero
    (x := fun n => (trajectory δ v d K S₀ I₀ n).I) (fun n => infected_succ n) hle
    (rate_lt_one B hK₁)
  simpa using h.div_const I₀

/-- **Summability of the infected count in the gain window.** For bounds `B`, rate sequences
`δ v d` with `InRanges B δ v d`, initial counts `S₀`, `I₀` and a gain `K` with
`B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax`, the infected counts `I(k)` of
`trajectory δ v d K S₀ I₀` are summable.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), proof of Lemma 4.4.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem summable_infected (B : Bounds) (hr : InRanges B δ v d) (hK₁ : B.δmax / B.vmin < K)
    (hK₂ : K < (1 - B.dmax) / B.vmax) :
    Summable (fun k => (trajectory δ v d K S₀ I₀ k).I) := by
  have hle : ∀ j, |multiplier (δ j) (v j) (d j) K| ≤ 1 + B.δmax - B.vmin * K := fun j => by
    rw [abs_of_pos (multiplier_pos B hr hK₂ j)]
    exact multiplier_le B hr (gain_nonneg B hK₁) j
  exact TimeVaryingScalarRecursion.summable (x := fun n => (trajectory δ v d K S₀ I₀ n).I)
    (fun n => infected_succ n) hle (rate_lt_one B hK₁)

private lemma sum_infected_le (B : Bounds) (hr : InRanges B δ v d) (hI₀ : 0 < I₀)
    (hK₁ : B.δmax / B.vmin < K) (hK₂ : K < (1 - B.dmax) / B.vmax) (k : ℕ) :
    ∑ j ∈ range k, (trajectory δ v d K S₀ I₀ j).I ≤ I₀ / (B.vmin * K - B.δmax) := by
  have hle : ∀ j, |multiplier (δ j) (v j) (d j) K| ≤ 1 + B.δmax - B.vmin * K := fun j => by
    rw [abs_of_pos (multiplier_pos B hr hK₂ j)]
    exact multiplier_le B hr (gain_nonneg B hK₁) j
  have h := TimeVaryingScalarRecursion.sum_range_abs_le
    (x := fun n => (trajectory δ v d K S₀ I₀ n).I) (fun n => infected_succ n) hle
    (rate_lt_one B hK₁) k
  have h0 : (trajectory δ v d K S₀ I₀ 0).I = I₀ := rfl
  have hsum : ∑ j ∈ range k, |(trajectory δ v d K S₀ I₀ j).I| =
      ∑ j ∈ range k, (trajectory δ v d K S₀ I₀ j).I :=
    sum_congr rfl fun j _ => abs_of_pos (infected_pos B hr hI₀ hK₂ j)
  have hden : 1 - (1 + B.δmax - B.vmin * K) = B.vmin * K - B.δmax := by ring
  simp only [h0, abs_of_pos hI₀, hden] at h
  rwa [hsum] at h

/-- **Bounds on the other counts in the gain window.** For bounds `B`, rate sequences `δ v d`
with `InRanges B δ v d`, initial counts `S₀` and `I₀ > 0`, a gain `K` with
`B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax` and every day `k`, writing
`c = B.vmin * K - B.δmax > 0`, the counts of `trajectory δ v d K S₀ I₀` satisfy
`S₀ - B.δmax * I₀ / c ≤ S(k) ≤ S₀`, `0 ≤ R(k) ≤ B.vmax * K * I₀ / c` and
`0 ≤ D(k) ≤ B.dmax * I₀ / c`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Lemmas 4.3 and 4.4 and their proofs.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem compartments_bounded (B : Bounds) (hr : InRanges B δ v d) (hI₀ : 0 < I₀)
    (hK₁ : B.δmax / B.vmin < K) (hK₂ : K < (1 - B.dmax) / B.vmax) (k : ℕ) :
    0 < B.vmin * K - B.δmax ∧
    (S₀ - B.δmax * I₀ / (B.vmin * K - B.δmax) ≤ (trajectory δ v d K S₀ I₀ k).S ∧
      (trajectory δ v d K S₀ I₀ k).S ≤ S₀) ∧
    (0 ≤ (trajectory δ v d K S₀ I₀ k).R ∧
      (trajectory δ v d K S₀ I₀ k).R ≤ B.vmax * K * I₀ / (B.vmin * K - B.δmax)) ∧
    (0 ≤ (trajectory δ v d K S₀ I₀ k).D ∧
      (trajectory δ v d K S₀ I₀ k).D ≤ B.dmax * I₀ / (B.vmin * K - B.δmax)) := by
  have hc : 0 < B.vmin * K - B.δmax := by linarith [rate_lt_one B hK₁]
  have hK0 := gain_nonneg B hK₁
  have hsum := sum_infected_le (S₀ := S₀) B hr hI₀ hK₁ hK₂ k
  have hpos := fun j => (infected_pos (S₀ := S₀) B hr hI₀ hK₂ j).le
  set I := fun j => (trajectory δ v d K S₀ I₀ j).I with hIdef
  have hS : ∑ j ∈ range k, δ j * I j ≤ B.δmax * (I₀ / (B.vmin * K - B.δmax)) := by
    calc ∑ j ∈ range k, δ j * I j ≤ ∑ j ∈ range k, B.δmax * I j :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j).1.2 (hpos j)
      _ = B.δmax * ∑ j ∈ range k, I j := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum B.δmax_nonneg
  have hS0 : 0 ≤ ∑ j ∈ range k, δ j * I j :=
    sum_nonneg fun j _ => mul_nonneg (hr j).1.1 (hpos j)
  have hR : ∑ j ∈ range k, v j * (K * I j) ≤ B.vmax * K * (I₀ / (B.vmin * K - B.δmax)) := by
    calc ∑ j ∈ range k, v j * (K * I j) ≤ ∑ j ∈ range k, B.vmax * K * I j :=
          sum_le_sum fun j _ => by
            have := mul_le_mul_of_nonneg_right (hr j).2.1.2 (mul_nonneg hK0 (hpos j))
            linarith
      _ = B.vmax * K * ∑ j ∈ range k, I j := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (mul_nonneg (vmax_pos B).le hK0)
  have hR0 : 0 ≤ ∑ j ∈ range k, v j * (K * I j) :=
    sum_nonneg fun j _ =>
      mul_nonneg (B.vmin_pos.le.trans (hr j).2.1.1) (mul_nonneg hK0 (hpos j))
  have hD : ∑ j ∈ range k, d j * I j ≤ B.dmax * (I₀ / (B.vmin * K - B.δmax)) := by
    calc ∑ j ∈ range k, d j * I j ≤ ∑ j ∈ range k, B.dmax * I j :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j).2.2.2 (hpos j)
      _ = B.dmax * ∑ j ∈ range k, I j := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum B.dmax_nonneg
  have hD0 : 0 ≤ ∑ j ∈ range k, d j * I j :=
    sum_nonneg fun j _ => mul_nonneg (hr j).2.2.1 (hpos j)
  rw [susceptible_eq, recovered_eq, deceased_eq]
  simp only [mul_div_assoc] at hS hR hD ⊢
  exact ⟨hc, ⟨by linarith, by linarith⟩, ⟨hR0, hR⟩, ⟨hD0, hD⟩⟩

/-- **Limits of the other counts in the gain window.** For bounds `B`, rate sequences `δ v d`
with `InRanges B δ v d`, initial counts `S₀` and `I₀ > 0` and a gain `K` with
`B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax`, the susceptible, recovered and deceased counts of
`trajectory δ v d K S₀ I₀` converge as `k → ∞`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.2 (iii), Lemmas 4.3 and 4.4.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem tendsto_compartments (B : Bounds) (hr : InRanges B δ v d) (hI₀ : 0 < I₀)
    (hK₁ : B.δmax / B.vmin < K) (hK₂ : K < (1 - B.dmax) / B.vmax) :
    (∃ S, Tendsto (fun k => (trajectory δ v d K S₀ I₀ k).S) atTop (𝓝 S)) ∧
    (∃ R, Tendsto (fun k => (trajectory δ v d K S₀ I₀ k).R) atTop (𝓝 R)) ∧
    ∃ D, Tendsto (fun k => (trajectory δ v d K S₀ I₀ k).D) atTop (𝓝 D) := by
  have hI := summable_infected (S₀ := S₀) (I₀ := I₀) B hr hK₁ hK₂
  have hpos := fun j => (infected_pos (S₀ := S₀) B hr hI₀ hK₂ j).le
  have hK0 := gain_nonneg B hK₁
  have hSs : Summable fun j => δ j * (trajectory δ v d K S₀ I₀ j).I :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hr j).1.1 (hpos j))
      (fun j => mul_le_mul_of_nonneg_right (hr j).1.2 (hpos j)) (hI.mul_left B.δmax)
  have hRs : Summable fun j => v j * (K * (trajectory δ v d K S₀ I₀ j).I) :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (B.vmin_pos.le.trans (hr j).2.1.1) (mul_nonneg hK0 (hpos j)))
      (fun j => mul_le_mul_of_nonneg_right (hr j).2.1.2 (mul_nonneg hK0 (hpos j)))
      ((hI.mul_left K).mul_left B.vmax)
  have hDs : Summable fun j => d j * (trajectory δ v d K S₀ I₀ j).I :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hr j).2.2.1 (hpos j))
      (fun j => mul_le_mul_of_nonneg_right (hr j).2.2.2 (hpos j)) (hI.mul_left B.dmax)
  refine ⟨⟨S₀ - ∑' j, δ j * (trajectory δ v d K S₀ I₀ j).I, ?_⟩,
    ⟨∑' j, v j * (K * (trajectory δ v d K S₀ I₀ j).I), ?_⟩,
    ⟨∑' j, d j * (trajectory δ v d K S₀ I₀ j).I, ?_⟩⟩
  · simp only [susceptible_eq]
    exact hSs.hasSum.tendsto_sum_nat.const_sub S₀
  · simp only [recovered_eq]
    exact hRs.hasSum.tendsto_sum_nat
  · simp only [deceased_eq]
    exact hDs.hasSum.tendsto_sum_nat

private lemma gain_lt_of_rate (B : Bounds) (hδ : B.δmax < B.vmin * (1 - B.dmax) / B.vmax) :
    B.δmax / B.vmin < (1 - B.dmax) / B.vmax := by
  rw [div_lt_div_iff₀ B.vmin_pos (vmax_pos B)]
  have := (lt_div_iff₀ (vmax_pos B)).1 hδ
  linarith

/-- **Nonempty almost-sure gain window.** For bounds `B`, some gain `K` satisfies
`B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax` if and only if
`B.δmax < B.vmin * (1 - B.dmax) / B.vmax`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Theorem 4.2 and condition (7).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem gain_window_nonempty_iff (B : Bounds) :
    (∃ K, B.δmax / B.vmin < K ∧ K < (1 - B.dmax) / B.vmax) ↔
      B.δmax < B.vmin * (1 - B.dmax) / B.vmax := by
  constructor
  · rintro ⟨K, h₁, h₂⟩
    have h := h₁.trans h₂
    rw [div_lt_div_iff₀ B.vmin_pos (vmax_pos B)] at h
    rw [lt_div_iff₀ (vmax_pos B)]
    linarith
  · intro hδ
    exact exists_between (gain_lt_of_rate B hδ)

/-- **Boundary gain keeps the infected count at most its start.** For bounds `B` with
`B.δmax < B.vmin * (1 - B.dmax) / B.vmax`, rate sequences `δ v d` with `InRanges B δ v d`,
initial counts `S₀` and `I₀ ≥ 0` and every day `k`, the infected count of
`trajectory δ v d (B.δmax / B.vmin) S₀ I₀` satisfies `I(k) ≤ I₀`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Theorem 4.2 (ii).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem infected_le_initial_of_gain_eq (B : Bounds) (hr : InRanges B δ v d) (hI₀ : 0 ≤ I₀)
    (hδ : B.δmax < B.vmin * (1 - B.dmax) / B.vmax) (k : ℕ) :
    (trajectory δ v d (B.δmax / B.vmin) S₀ I₀ k).I ≤ I₀ := by
  have hK0 : 0 ≤ B.δmax / B.vmin := div_nonneg B.δmax_nonneg B.vmin_pos.le
  have hone : 1 + B.δmax - B.vmin * (B.δmax / B.vmin) = 1 := by
    field_simp [B.vmin_pos.ne']
    ring
  exact TimeVaryingScalarRecursion.le_of_mem_Icc
    (x := fun n => (trajectory δ v d (B.δmax / B.vmin) S₀ I₀ n).I)
    (fun n => infected_succ n) hI₀
    (fun j => ⟨(multiplier_pos B hr (gain_lt_of_rate B hδ) j).le,
      (multiplier_le B hr hK0 j).trans hone.le⟩) k

/-- **The gain window does not bound the reproduction ratio.** For bounds `B` with
`0 < B.δmax` and `B.δmax < B.vmin * (1 - B.dmax) / B.vmax`, and initial counts `I₀ > 0` and
`S₀ > I₀ * B.δmax`, the constant rates `δ = B.δmax`, `v = B.vmin`, `d = 0` stay in the ranges
of `B`, and some gain `K` with `B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax` gives
`1 < reproductionRatio (δ 0) (v 0) (d 0) K S(0) I(0)` for the day-`0` counts of
`trajectory δ v d K S₀ I₀`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1, remark on the epidemiology model, and Theorem 4.2.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem exists_gain_window_one_lt_reproductionRatio (B : Bounds) (hδ0 : 0 < B.δmax)
    (hδ : B.δmax < B.vmin * (1 - B.dmax) / B.vmax) {S₀ I₀ : ℝ} (hI₀ : 0 < I₀)
    (hS₀ : I₀ * B.δmax < S₀) :
    InRanges B (fun _ => B.δmax) (fun _ => B.vmin) (fun _ => 0) ∧
    ∃ K, B.δmax / B.vmin < K ∧ K < (1 - B.dmax) / B.vmax ∧
      1 < reproductionRatio B.δmax B.vmin 0 K
        (trajectory (fun _ => B.δmax) (fun _ => B.vmin) (fun _ => 0) K S₀ I₀ 0).S
        (trajectory (fun _ => B.δmax) (fun _ => B.vmin) (fun _ => 0) K S₀ I₀ 0).I := by
  refine ⟨fun _ => ⟨⟨B.δmax_nonneg, le_rfl⟩, ⟨le_rfl, B.vmin_le_vmax⟩,
    ⟨le_rfl, B.dmax_nonneg⟩⟩, ?_⟩
  have hS0 : 0 < S₀ := lt_of_le_of_lt (mul_nonneg hI₀.le B.δmax_nonneg) hS₀
  set c := B.δmax * (S₀ + I₀) / S₀ with hc
  have hδc : B.δmax < c := by
    rw [hc, lt_div_iff₀ hS0]
    nlinarith
  have h1 : B.δmax / B.vmin < c / B.vmin := div_lt_div_of_pos_right hδc B.vmin_pos
  have h2 := gain_lt_of_rate B hδ
  obtain ⟨K, hK₁, hK₂⟩ := exists_between (lt_min h2 h1)
  refine ⟨K, hK₁, hK₂.trans_le (min_le_left _ _), ?_⟩
  have hK0 : 0 < K := lt_of_le_of_lt (div_nonneg B.δmax_nonneg B.vmin_pos.le) hK₁
  have hvK : B.vmin * K < c := by
    have := (lt_div_iff₀ B.vmin_pos).1 (hK₂.trans_le (min_le_right _ _))
    linarith
  change 1 < B.δmax * (S₀ + I₀) / S₀ / (B.vmin * K + 0)
  rw [add_zero, ← hc]
  exact (one_lt_div (mul_pos B.vmin_pos hK0)).2 hvK

end Deterministic

section Random

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Random rates of the uncertain SIRD model.** For a measure `P` on `Ω`, bounds `B` and
random rate sequences `δ v d : ℕ → Ω → ℝ`, `IsUncertainNoise P B δ v d` asks that every
`δ k`, `v k` and `d k` be measurable; that for every day `k`, almost surely
`δ k ∈ [0, B.δmax]`, `v k ∈ [B.vmin, B.vmax]` and `d k ∈ [0, B.dmax]`; that the daily triples
`(δ k, v k, d k)` be mutually independent over days; that for every day `k` the three
variables `δ k`, `v k`, `d k` be mutually independent; and that `δ k`, `v k`, `d k` have the
laws of `δ 0`, `v 0`, `d 0` for every `k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1.
https://doi.org/10.48550/arXiv.2011.00790 -/
structure IsUncertainNoise (P : Measure Ω) (B : Bounds) (δ v d : ℕ → Ω → ℝ) : Prop where
  measurable_δ : ∀ k, Measurable (δ k)
  measurable_v : ∀ k, Measurable (v k)
  measurable_d : ∀ k, Measurable (d k)
  ae_mem : ∀ k, ∀ᵐ ω ∂P,
    δ k ω ∈ Set.Icc 0 B.δmax ∧ v k ω ∈ Set.Icc B.vmin B.vmax ∧ d k ω ∈ Set.Icc 0 B.dmax
  iIndepFun_days : iIndepFun (fun k ω => (δ k ω, v k ω, d k ω)) P
  iIndepFun_rates : ∀ k, iIndepFun ![δ k, v k, d k] P
  identDistrib_δ : ∀ k, IdentDistrib (δ k) (δ 0) P P
  identDistrib_v : ∀ k, IdentDistrib (v k) (v 0) P P
  identDistrib_d : ∀ k, IdentDistrib (d k) (d 0) P P

/-- **Random trajectory under linear feedback.** For random rate sequences
`δ v d : ℕ → Ω → ℝ`, a gain `K` and initial counts `S₀`, `I₀`,
`randomTrajectory δ v d K S₀ I₀ k ω` is the state on day `k` of
`trajectory (fun j => δ j ω) (fun j => v j ω) (fun j => d j ω) K S₀ I₀`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Section 2.1, Eq. (1), and Section 3.6.
https://doi.org/10.48550/arXiv.2011.00790 -/
def randomTrajectory (δ v d : ℕ → Ω → ℝ) (K S₀ I₀ : ℝ) (k : ℕ) (ω : Ω) : State :=
  trajectory (fun j => δ j ω) (fun j => v j ω) (fun j => d j ω) K S₀ I₀ k

variable {P : Measure Ω} {B : Bounds} {δ v d : ℕ → Ω → ℝ} {K S₀ I₀ : ℝ}

private lemma ae_inRanges (hn : IsUncertainNoise P B δ v d) :
    ∀ᵐ ω ∂P, InRanges B (fun j => δ j ω) (fun j => v j ω) (fun j => d j ω) :=
  ae_all_iff.2 hn.ae_mem

/-- **Almost-sure control of the infected count in the gain window.** Let `P` be a measure on
`Ω`, `B` bounds and `δ v d` random rates with `IsUncertainNoise P B δ v d`, and let `S₀` and
`I₀ > 0` be initial counts and `K` a gain with `B.δmax / B.vmin < K < (1 - B.dmax) / B.vmax`.
Then, for `P`-almost every `ω`, the infected count `I(k)` of
`randomTrajectory δ v d K S₀ I₀ · ω` satisfies `I(k) / I₀ → 0` as `k → ∞` and `I(k) < I₀` for
every `k ≥ 1`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Theorem 4.2 with condition (7).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem ae_infected_gain_window (hn : IsUncertainNoise P B δ v d) (hI₀ : 0 < I₀)
    (hK₁ : B.δmax / B.vmin < K) (hK₂ : K < (1 - B.dmax) / B.vmax) :
    ∀ᵐ ω ∂P, Tendsto (fun k => (randomTrajectory δ v d K S₀ I₀ k ω).I / I₀) atTop (𝓝 0) ∧
      ∀ k, 1 ≤ k → (randomTrajectory δ v d K S₀ I₀ k ω).I < I₀ := by
  filter_upwards [ae_inRanges hn] with ω hω
  exact ⟨tendsto_infected_div B hω hK₁ hK₂,
    fun k hk => infected_lt_initial B hω hI₀ hK₁ hK₂ hk⟩

/-- **Almost-sure bound at the boundary gain.** Let `P` be a measure on `Ω`, `B` bounds with
`B.δmax < B.vmin * (1 - B.dmax) / B.vmax`, `δ v d` random rates with
`IsUncertainNoise P B δ v d`, and `S₀`, `I₀ ≥ 0` initial counts. Then, for `P`-almost every
`ω`, the infected count of `randomTrajectory δ v d (B.δmax / B.vmin) S₀ I₀ · ω` satisfies
`I(k) ≤ I₀` for every `k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Theorem 4.2 (ii).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem ae_infected_le_initial_of_gain_eq (hn : IsUncertainNoise P B δ v d) (hI₀ : 0 ≤ I₀)
    (hδ : B.δmax < B.vmin * (1 - B.dmax) / B.vmax) :
    ∀ᵐ ω ∂P, ∀ k, (randomTrajectory δ v d (B.δmax / B.vmin) S₀ I₀ k ω).I ≤ I₀ := by
  filter_upwards [ae_inRanges hn] with ω hω
  exact fun k => infected_le_initial_of_gain_eq B hω hI₀ hδ k

private lemma integrable_of_ae_mem {X : Ω → ℝ} [IsFiniteMeasure P] (hX : Measurable X) {a b : ℝ}
    (h : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) : Integrable X P :=
  Integrable.of_mem_Icc a b hX.aemeasurable h

private lemma integral_mem_Icc_of_ae {X : Ω → ℝ} [IsProbabilityMeasure P] (hX : Measurable X)
    {a b : ℝ} (h : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) : ∫ ω, X ω ∂P ∈ Set.Icc a b := by
  have hi := integrable_of_ae_mem hX h
  constructor
  · have := integral_mono_ae (integrable_const a) hi (h.mono fun ω hω => hω.1)
    simpa using this
  · have := integral_mono_ae hi (integrable_const b) (h.mono fun ω hω => hω.2)
    simpa using this

private lemma mean_bounds [IsProbabilityMeasure P] (hn : IsUncertainNoise P B δ v d) :
    ∫ ω, δ 0 ω ∂P ∈ Set.Icc 0 B.δmax ∧ ∫ ω, v 0 ω ∂P ∈ Set.Icc B.vmin B.vmax ∧
      ∫ ω, d 0 ω ∂P ∈ Set.Icc 0 B.dmax :=
  ⟨integral_mem_Icc_of_ae (hn.measurable_δ 0) ((hn.ae_mem 0).mono fun _ h => h.1),
    integral_mem_Icc_of_ae (hn.measurable_v 0) ((hn.ae_mem 0).mono fun _ h => h.2.1),
    integral_mem_Icc_of_ae (hn.measurable_d 0) ((hn.ae_mem 0).mono fun _ h => h.2.2)⟩

private lemma integral_multiplier [IsProbabilityMeasure P] (hn : IsUncertainNoise P B δ v d)
    (K : ℝ) (j : ℕ) :
    ∫ ω, multiplier (δ j ω) (v j ω) (d j ω) K ∂P =
      multiplier (∫ ω, δ 0 ω ∂P) (∫ ω, v 0 ω ∂P) (∫ ω, d 0 ω ∂P) K := by
  have hδi := integrable_of_ae_mem (hn.measurable_δ j) ((hn.ae_mem j).mono fun _ h => h.1)
  have hvi := integrable_of_ae_mem (hn.measurable_v j) ((hn.ae_mem j).mono fun _ h => h.2.1)
  have hdi := integrable_of_ae_mem (hn.measurable_d j) ((hn.ae_mem j).mono fun _ h => h.2.2)
  have h1 : Integrable (fun ω => 1 + δ j ω) P := (integrable_const 1).add hδi
  have h2 : Integrable (fun ω => 1 + δ j ω - v j ω * K) P := h1.sub (hvi.mul_const K)
  unfold multiplier
  rw [integral_sub h2 hdi, integral_sub h1 (hvi.mul_const K),
    integral_add (integrable_const 1) hδi, integral_mul_const,
    (hn.identDistrib_δ j).integral_eq, (hn.identDistrib_v j).integral_eq,
    (hn.identDistrib_d j).integral_eq]
  simp

/-- **Mean of the infected count under linear feedback.** Let `P` be a probability measure on
`Ω`, `B` bounds and `δ v d` random rates with `IsUncertainNoise P B δ v d`, and let `K`, `S₀`,
`I₀` be real numbers. Then, writing `δ̄`, `v̄`, `d̄` for the means of `δ 0`, `v 0`, `d 0`, the
infected count of `randomTrajectory δ v d K S₀ I₀` has mean
`𝔼[I(k)] = I₀ * multiplier δ̄ v̄ d̄ K ^ k = I₀ * (1 + δ̄ - v̄ * K - d̄) ^ k` for every `k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Lemma 5.1 and Eq. (12).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem integral_infected [IsProbabilityMeasure P] (hn : IsUncertainNoise P B δ v d)
    (K S₀ I₀ : ℝ) (k : ℕ) :
    ∫ ω, (randomTrajectory δ v d K S₀ I₀ k ω).I ∂P =
      I₀ * multiplier (∫ ω, δ 0 ω ∂P) (∫ ω, v 0 ω ∂P) (∫ ω, d 0 ω ∂P) K ^ k := by
  have hg : ∀ _j : ℕ, Measurable fun p : ℝ × ℝ × ℝ => multiplier p.1 p.2.1 p.2.2 K :=
    fun _ => by unfold multiplier; fun_prop
  have hind : iIndepFun (fun j ω => multiplier (δ j ω) (v j ω) (d j ω) K) P :=
    hn.iIndepFun_days.comp (fun _ p => multiplier p.1 p.2.1 p.2.2 K) hg
  have hmeas : ∀ j, Measurable fun ω => multiplier (δ j ω) (v j ω) (d j ω) K := fun j => by
    have := hn.measurable_δ j
    have := hn.measurable_v j
    have := hn.measurable_d j
    unfold multiplier
    fun_prop
  exact TimeVaryingScalarRecursion.integral_eq_mul_pow hind hmeas (integral_multiplier hn K)
    (X := fun n ω => (randomTrajectory δ v d K S₀ I₀ n ω).I) (fun _ => rfl)
    (fun n ω => infected_succ n) k

private lemma mean_multiplier_pos [IsProbabilityMeasure P] (hn : IsUncertainNoise P B δ v d)
    (hK₂ : K < (1 - B.dmax) / B.vmax) :
    0 < multiplier (∫ ω, δ 0 ω ∂P) (∫ ω, v 0 ω ∂P) (∫ ω, d 0 ω ∂P) K :=
  multiplier_pos (δ := fun _ => ∫ ω, δ 0 ω ∂P) (v := fun _ => ∫ ω, v 0 ω ∂P)
    (d := fun _ => ∫ ω, d 0 ω ∂P) B (fun _ => mean_bounds hn) hK₂ 0

private lemma mean_multiplier_lt_one_iff [IsProbabilityMeasure P]
    (hn : IsUncertainNoise P B δ v d) :
    multiplier (∫ ω, δ 0 ω ∂P) (∫ ω, v 0 ω ∂P) (∫ ω, d 0 ω ∂P) K < 1 ↔
      (∫ ω, δ 0 ω ∂P - ∫ ω, d 0 ω ∂P) / ∫ ω, v 0 ω ∂P < K := by
  have hv : 0 < ∫ ω, v 0 ω ∂P := B.vmin_pos.trans_le (mean_bounds hn).2.1.1
  rw [div_lt_iff₀ hv]
  unfold multiplier
  constructor <;> intro h <;> linarith

/-- **Control of the mean infected count in the mean gain window.** Let `P` be a probability
measure on `Ω`, `B` bounds and `δ v d` random rates with `IsUncertainNoise P B δ v d`, write
`δ̄`, `v̄`, `d̄` for the means of `δ 0`, `v 0`, `d 0`, and let `S₀` and `I₀ > 0` be initial
counts and `K` a gain with `(δ̄ - d̄) / v̄ < K < (1 - B.dmax) / B.vmax`. Then the infected count
of `randomTrajectory δ v d K S₀ I₀` satisfies `𝔼[I(k)] / I₀ → 0` as `k → ∞` and
`𝔼[I(k)] ≤ I₀` for every `k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Theorem 5.2 (i), (ii) with condition (11).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem integral_infected_gain_window [IsProbabilityMeasure P] (hn : IsUncertainNoise P B δ v d)
    (hI₀ : 0 < I₀) (hK₁ : (∫ ω, δ 0 ω ∂P - ∫ ω, d 0 ω ∂P) / ∫ ω, v 0 ω ∂P < K)
    (hK₂ : K < (1 - B.dmax) / B.vmax) :
    Tendsto (fun k => (∫ ω, (randomTrajectory δ v d K S₀ I₀ k ω).I ∂P) / I₀) atTop (𝓝 0) ∧
      ∀ k, ∫ ω, (randomTrajectory δ v d K S₀ I₀ k ω).I ∂P ≤ I₀ := by
  set m := multiplier (∫ ω, δ 0 ω ∂P) (∫ ω, v 0 ω ∂P) (∫ ω, d 0 ω ∂P) K with hm
  have hm0 : 0 < m := mean_multiplier_pos hn hK₂
  have hm1 : m < 1 := (mean_multiplier_lt_one_iff hn).2 hK₁
  have hE : ∀ k, ∫ ω, (randomTrajectory δ v d K S₀ I₀ k ω).I ∂P = I₀ * m ^ k :=
    fun k => integral_infected hn K S₀ I₀ k
  refine ⟨?_, fun k => ?_⟩
  · have hdiv : (fun k => (∫ ω, (randomTrajectory δ v d K S₀ I₀ k ω).I ∂P) / I₀) =
        fun k => m ^ k := by
      funext k
      rw [hE, mul_div_cancel_left₀ _ hI₀.ne']
    rw [hdiv]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hm0.le hm1
  · rw [hE]
    calc I₀ * m ^ k ≤ I₀ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hm0.le hm1.le) hI₀.le
      _ = I₀ := mul_one _

/-- **The mean infected count decays exactly past the lower end.** Let `P` be a probability
measure on `Ω`, `B` bounds and `δ v d` random rates with `IsUncertainNoise P B δ v d`, write
`δ̄`, `v̄`, `d̄` for the means of `δ 0`, `v 0`, `d 0`, and let `S₀` and `I₀ > 0` be initial
counts and `K < (1 - B.dmax) / B.vmax` a gain. Then the infected count of
`randomTrajectory δ v d K S₀ I₀` satisfies `𝔼[I(k)] / I₀ → 0` as `k → ∞` if and only if
`(δ̄ - d̄) / v̄ < K`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Theorem 5.2 (i) and its proof.
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem integral_infected_tendsto_zero_iff [IsProbabilityMeasure P]
    (hn : IsUncertainNoise P B δ v d) (hI₀ : 0 < I₀) (hK₂ : K < (1 - B.dmax) / B.vmax) :
    Tendsto (fun k => (∫ ω, (randomTrajectory δ v d K S₀ I₀ k ω).I ∂P) / I₀) atTop (𝓝 0) ↔
      (∫ ω, δ 0 ω ∂P - ∫ ω, d 0 ω ∂P) / ∫ ω, v 0 ω ∂P < K := by
  set m := multiplier (∫ ω, δ 0 ω ∂P) (∫ ω, v 0 ω ∂P) (∫ ω, d 0 ω ∂P) K with hm
  have hm0 : 0 < m := mean_multiplier_pos hn hK₂
  have hdiv : (fun k => (∫ ω, (randomTrajectory δ v d K S₀ I₀ k ω).I ∂P) / I₀) =
      fun k => m ^ k := by
    funext k
    rw [integral_infected hn K S₀ I₀ k, mul_div_cancel_left₀ _ hI₀.ne']
  rw [hdiv, tendsto_pow_atTop_nhds_zero_iff, abs_of_pos hm0]
  exact mean_multiplier_lt_one_iff hn

/-- **Mean infected count at the lower end of the mean gain window.** Let `P` be a probability
measure on `Ω`, `B` bounds and `δ v d` random rates with `IsUncertainNoise P B δ v d`, write
`δ̄`, `v̄`, `d̄` for the means of `δ 0`, `v 0`, `d 0`, and let `S₀`, `I₀` be initial counts.
Then, for the gain `K = (δ̄ - d̄) / v̄`, the infected count of
`randomTrajectory δ v d K S₀ I₀` satisfies `𝔼[I(k)] = I₀` for every `k`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Theorem 5.2 (iii).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem integral_infected_eq_of_gain_eq [IsProbabilityMeasure P]
    (hn : IsUncertainNoise P B δ v d) (k : ℕ) :
    ∫ ω, (randomTrajectory δ v d
      ((∫ ω, δ 0 ω ∂P - ∫ ω, d 0 ω ∂P) / ∫ ω, v 0 ω ∂P) S₀ I₀ k ω).I ∂P = I₀ := by
  have hv : 0 < ∫ ω, v 0 ω ∂P := B.vmin_pos.trans_le (mean_bounds hn).2.1.1
  rw [integral_infected hn]
  have h1 : multiplier (∫ ω, δ 0 ω ∂P) (∫ ω, v 0 ω ∂P) (∫ ω, d 0 ω ∂P)
      ((∫ ω, δ 0 ω ∂P - ∫ ω, d 0 ω ∂P) / ∫ ω, v 0 ω ∂P) = 1 := by
    unfold multiplier
    field_simp [hv.ne']
    ring
  rw [h1, one_pow, mul_one]

/-- **Nonempty mean gain window.** Let `P` be a probability measure on `Ω`, `B` bounds and
`δ v d` random rates with `IsUncertainNoise P B δ v d`, and write `δ̄`, `v̄`, `d̄` for the means
of `δ 0`, `v 0`, `d 0`. If `δ̄ < (1 - B.dmax) * v̄ / B.vmax`, then
`(δ̄ - d̄) / v̄ < (1 - B.dmax) / B.vmax`.

Source: C.-H. Hsieh, "On control of epidemics with application to COVID-19",
arXiv:2011.00790 (2020), Theorem 5.2 and condition (11).
https://doi.org/10.48550/arXiv.2011.00790 -/
theorem mean_gain_window_nonempty [IsProbabilityMeasure P] (hn : IsUncertainNoise P B δ v d)
    (h : ∫ ω, δ 0 ω ∂P < (1 - B.dmax) * (∫ ω, v 0 ω ∂P) / B.vmax) :
    (∫ ω, δ 0 ω ∂P - ∫ ω, d 0 ω ∂P) / ∫ ω, v 0 ω ∂P < (1 - B.dmax) / B.vmax := by
  obtain ⟨-, ⟨hv1, -⟩, ⟨hd0, -⟩⟩ := mean_bounds hn
  have hv : 0 < ∫ ω, v 0 ω ∂P := B.vmin_pos.trans_le hv1
  rw [div_lt_div_iff₀ hv (vmax_pos B)]
  have := (lt_div_iff₀ (vmax_pos B)).1 h
  have := mul_nonneg hd0 (vmax_pos B).le
  linarith

end Random

end Domains.Biology.Epidemiology.UncertainSIRDFeedback
