/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BirthDeathTumourTree
public import Domains.Biology.Ecology.InverseSimpson
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Clone number and Simpson index at the recurrence of a resistant tumour

At time `0` a tumour consists of `n` drug-sensitive cells and treatment starts. The sensitive
cells form a birth–death process with birth rate `r₀`, death rate `d₀` and net rate
`λ₀ = r₀ - d₀`. Each living sensitive cell produces resistant mutants at rate `n^(-α)`, and each
mutant founds a clone, a birth–death process with birth rate `r₁`, death rate `d₁` and net rate
`λ₁ = r₁ - d₁`. The recurrence time `γ_n` is the first time the resistant population `Z₁ⁿ`
reaches `n`. Leder, Sun, Wang and Zhang study the number of resistant clones and their Simpson
index at `γ_n`; their limit theorems are stated in
`WantedExt.Biology.CancerGenomics.RecurrentTumourClonesWanted`. This file builds the model and
proves its deterministic part.

## The construction

The process is a deterministic function of independent noise (`Noise`, `noiseLaw`), built from
the cell forests of `Domains.Biology.CancerGenomics.BirthDeathTumourTree`.

* The sensitive cells are the forest with `n` founders, birth rate `r₀` and death rate `d₀`
  (`sensitiveSize`).
* Each potential sensitive cell `c` carries uniform coordinates `U_{c,0}, U_{c,1}, …`. Its `k`-th
  potential mutation time is its birth time plus `∑_{j ≤ k} -ln U_{c,j} / n^(-α)`
  (`mutationTime`), and the mutation happens when this time is before the cell dies
  (`IsMutant`).
* The clone `q = (c, k)` of a mutation is the forest with one founder, birth rate `r₁` and death
  rate `d₁`, driven by its own noise and started at the mutation time (`cloneSize`).

From these come the resistant population `Z₁ⁿ(t)` (`resistantSize`), the number `I_n(t)` of
clones born before `t` that never go extinct (`cloneCount`), the number `Î_n(t)` of clones born
before `t` and alive at `t` (`aliveCloneCount`), the Simpson index `R_n(t)` of the clone sizes
(`simpsonAt`, built on `simpsonIndex`), recurrence (`Recurs`) and the recurrence time `γ_n`
(`recurrenceTime`).

## Main results

* `recurrenceScale_spec`: for `n ≥ 1`, `λ₀ < 0` and `λ₁ > 0`, the deterministic recurrence
  scale `ζ_n` is the unique solution of `Φ₁ⁿ(t) = n`, where
  `Φ₁ⁿ(t) = n^(1-α) e^(λ₁ t) (1 - e^((λ₀-λ₁) t)) / (λ₁ - λ₀)` (`meanResistant`), and `ζ_n > 0`.
* `tendsto_recurrenceScale_sub_log` and `tendsto_recurrenceScale_div_log`: for `λ₀ < 0`,
  `λ₁ > 0` and `α > 0`, `ζ_n - (α / λ₁) log n → log (λ₁ - λ₀) / λ₁`, so
  `ζ_n ∼ (α / λ₁) log n`.
* `cloneNumberLimit_eq_integral` and `simpsonLimit_eq_integral`: for `λ₀ < 0`, the clone-number
  limit `-λ₁ / (λ₀ r₁)` is `(λ₁ / r₁) ∫₀^∞ e^(λ₀ s) ds`; if also `λ₁ > 0` and `r₁ > 0`, the
  Simpson limit `2 r₁ (λ₁ - λ₀)² / (λ₁ (2 λ₁ - λ₀))` is
  `(λ₁ - λ₀)² (λ₁ / r₁) · 2 (r₁ / λ₁)² · ∫₀^∞ e^((λ₀ - 2 λ₁) s) ds`.
* `simpsonIndex_le_one`: the Simpson index of finitely many nonzero clone sizes is at most `1`.
  For `S` clones with positive total, `simpsonIndex_eq_inv_inverseSimpson` identifies it with the
  reciprocal of `Domains.Biology.Ecology.InverseSimpson.inverseSimpson` of the relative sizes,
  `simpsonIndex_mem_Icc` places it in `[1 / S, 1]`, and `simpsonIndex_eq_one_iff` says it is `1`
  exactly when one clone holds every cell.
* `recurrenceTime_nonneg`, `recurrenceTime_of_not_recurs`, `simpsonAt_le_one` and
  `cloneCount_le_aliveCloneCount`: path-wise facts; the last two assume that only finitely many
  clones are nonempty, respectively alive, at the time considered.

## Conventions

The definitions are total. Counts use `Set.ncard` and sums use `finsum`, which are `0` when
infinitely many terms are nonzero. The recurrence time is an infimum in `ℝ`, so it is `0` when
the resistant population never reaches `n`; `Recurs` records whether it does. The Simpson index
of an empty population is `0`, as in the source.

## References

* K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient, single
  time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5) (2024),
  51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1:
  Section 2.1 (model), Eq. (2.1) with `β = 1` (recurrence time), Section 2.2 and Eq. (2.2)
  (clone numbers and Simpson index), Section 2.3 and Eq. (2.3) (`Φ₁ⁿ` and `ζ_n`).
* E. H. Simpson, *Measurement of Diversity*, Nature 163 (1949), p. 688 (the Simpson index).
-/

@[expose] public section

open MeasureTheory Filter Topology Real Convexity
open scoped unitInterval

namespace Domains.Biology.CancerGenomics.RecurrentTumourClones

/-- **Parameters of the recurrence model.** The birth and death rates `r₀`, `d₀` of sensitive
cells, the birth and death rates `r₁`, `d₁` of resistant cells, and the exponent `α` of the
per-cell mutation rate `n^(-α)` of a tumour of `n` sensitive cells.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.1. -/
structure Params where
  /-- The birth rate `r₀` of sensitive cells. -/
  r₀ : ℝ
  /-- The death rate `d₀` of sensitive cells. -/
  d₀ : ℝ
  /-- The birth rate `r₁` of resistant cells. -/
  r₁ : ℝ
  /-- The death rate `d₁` of resistant cells. -/
  d₁ : ℝ
  /-- The exponent `α` of the per-cell mutation rate `n^(-α)`. -/
  α : ℝ

namespace Params

/-- **Net growth rate of sensitive cells.** `λ₀ = r₀ - d₀`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.1. -/
def netRate₀ (P : Params) : ℝ := P.r₀ - P.d₀

/-- **Net growth rate of resistant cells.** `λ₁ = r₁ - d₁`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.1. -/
def netRate₁ (P : Params) : ℝ := P.r₁ - P.d₁

end Params

/-! ### The deterministic recurrence scale -/

/-- **Mean resistant population.** For `n` initial sensitive cells and time `t`,
`Φ₁ⁿ(t) = n^(1-α) e^(λ₁ t) (1 - e^((λ₀-λ₁) t)) / (λ₁ - λ₀)`, with `Real.rpow` for `n^(1-α)` and
Lean's `x / 0 = 0` when `λ₁ = λ₀`. It is the right-hand side of the source's Eq. (2.3).

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.3, Eq. (2.3). -/
noncomputable def meanResistant (P : Params) (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) ^ (1 - P.α) * exp (P.netRate₁ * t) * (1 - exp ((P.netRate₀ - P.netRate₁) * t)) /
    (P.netRate₁ - P.netRate₀)

/-- **Deterministic recurrence scale.** `ζ_n = inf {t ≥ 0 : n ≤ Φ₁ⁿ(t)}` with `Φ₁ⁿ` given by
`meanResistant`; as an infimum in `ℝ` it is `0` when that set is empty.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.3. -/
noncomputable def recurrenceScale (P : Params) (n : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ (n : ℝ) ≤ meanResistant P n t}

/-- **Clone-number limit.** `-λ₁ / (λ₀ r₁)`, with Lean's `x / 0 = 0`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.5) and Theorem 2. -/
noncomputable def cloneNumberLimit (P : Params) : ℝ :=
  -P.netRate₁ / (P.netRate₀ * P.r₁)

/-- **Simpson-index limit.** `2 r₁ (λ₁ - λ₀)² / (λ₁ (2 λ₁ - λ₀))`, with Lean's `x / 0 = 0`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.6) and Theorem 3. -/
noncomputable def simpsonLimit (P : Params) : ℝ :=
  2 * P.r₁ * (P.netRate₁ - P.netRate₀) ^ 2 / (P.netRate₁ * (2 * P.netRate₁ - P.netRate₀))

/-- **Difference form of the mean resistant population.** For all parameters, `n` and `t`,
`Φ₁ⁿ(t) = n^(1-α) (e^(λ₁ t) - e^(λ₀ t)) / (λ₁ - λ₀)`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.3). -/
theorem meanResistant_eq_sub (P : Params) (n : ℕ) (t : ℝ) :
    meanResistant P n t =
      (n : ℝ) ^ (1 - P.α) * (exp (P.netRate₁ * t) - exp (P.netRate₀ * t)) /
        (P.netRate₁ - P.netRate₀) := by
  have h : exp (P.netRate₁ * t) * exp ((P.netRate₀ - P.netRate₁) * t) =
      exp (P.netRate₀ * t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [meanResistant, mul_assoc ((n : ℝ) ^ (1 - P.α)), mul_sub, mul_one, h]

/-- **No resistant cells at the start.** For all parameters and `n`, `Φ₁ⁿ(0) = 0`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.1 and Eq. (2.3). -/
@[simp] theorem meanResistant_zero (P : Params) (n : ℕ) : meanResistant P n 0 = 0 := by
  simp [meanResistant]

/-- **Continuity of the mean resistant population.** For all parameters and `n`, `Φ₁ⁿ` is
continuous in `t`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.3). -/
theorem continuous_meanResistant (P : Params) (n : ℕ) : Continuous (meanResistant P n) := by
  unfold meanResistant
  fun_prop

private lemma rpow_one_sub_pos {n : ℕ} (hn : 1 ≤ n) (a : ℝ) : 0 < (n : ℝ) ^ a :=
  rpow_pos_of_pos (by exact_mod_cast hn) a

/-- **The mean resistant population increases strictly.** If `n ≥ 1`, `λ₀ ≤ 0` and `λ₁ > 0`,
then `Φ₁ⁿ` is strictly increasing on `ℝ`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.3. -/
theorem strictMono_meanResistant {P : Params} {n : ℕ} (hn : 1 ≤ n) (h₀ : P.netRate₀ ≤ 0)
    (h₁ : 0 < P.netRate₁) : StrictMono (meanResistant P n) := by
  have hc : 0 < (n : ℝ) ^ (1 - P.α) / (P.netRate₁ - P.netRate₀) :=
    div_pos (rpow_one_sub_pos hn _) (by linarith)
  intro s t hst
  rw [meanResistant_eq_sub, meanResistant_eq_sub, mul_div_right_comm, mul_div_right_comm]
  refine mul_lt_mul_of_pos_left ?_ hc
  have e₁ : exp (P.netRate₁ * s) < exp (P.netRate₁ * t) := exp_lt_exp.2 (by nlinarith)
  have e₀ : exp (P.netRate₀ * t) ≤ exp (P.netRate₀ * s) := exp_le_exp.2 (by nlinarith)
  linarith

/-- **The mean resistant population is unbounded.** If `n ≥ 1`, `λ₀ < 0` and `λ₁ > 0`, then
`Φ₁ⁿ(t) → ∞` as `t → ∞`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.3. -/
theorem tendsto_meanResistant_atTop {P : Params} {n : ℕ} (hn : 1 ≤ n) (h₀ : P.netRate₀ < 0)
    (h₁ : 0 < P.netRate₁) : Tendsto (meanResistant P n) atTop atTop := by
  have hc : 0 < (n : ℝ) ^ (1 - P.α) / (P.netRate₁ - P.netRate₀) :=
    div_pos (rpow_one_sub_pos hn _) (by linarith)
  have e₁ : Tendsto (fun t => exp (P.netRate₁ * t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h₁)
  have e₀ : Tendsto (fun t => exp (P.netRate₀ * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h₀)
  have hd : Tendsto (fun t => exp (P.netRate₁ * t) - exp (P.netRate₀ * t)) atTop atTop := by
    simpa [sub_eq_add_neg] using e₁.atTop_add e₀.neg
  refine (hd.const_mul_atTop hc).congr fun t => ?_
  rw [meanResistant_eq_sub, mul_div_right_comm]

/-- **The deterministic recurrence scale solves `Φ₁ⁿ(t) = n`.** If `n ≥ 1`, `λ₀ < 0` and
`λ₁ > 0`, then `ζ_n > 0`, `Φ₁ⁿ(ζ_n) = n`, and `ζ_n` is the only real `t` with `Φ₁ⁿ(t) = n`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.3. -/
theorem recurrenceScale_spec {P : Params} {n : ℕ} (hn : 1 ≤ n) (h₀ : P.netRate₀ < 0)
    (h₁ : 0 < P.netRate₁) :
    0 < recurrenceScale P n ∧ meanResistant P n (recurrenceScale P n) = n ∧
      ∀ t, meanResistant P n t = n → t = recurrenceScale P n := by
  have hmono := strictMono_meanResistant hn h₀.le h₁
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨T, hT⟩ :=
    ((tendsto_meanResistant_atTop hn h₀ h₁).eventually_ge_atTop (n : ℝ)).exists
  have hT0 : 0 ≤ T := by
    by_contra h
    have h' := hmono (lt_of_not_ge h)
    rw [meanResistant_zero] at h'
    linarith
  obtain ⟨c, ⟨hc0, -⟩, hc⟩ : (n : ℝ) ∈ meanResistant P n '' Set.Icc 0 T :=
    intermediate_value_Icc hT0 (continuous_meanResistant P n).continuousOn
      ⟨by rw [meanResistant_zero]; exact hn'.le, hT⟩
  have hset : {t : ℝ | 0 ≤ t ∧ (n : ℝ) ≤ meanResistant P n t} = Set.Ici c := by
    ext t
    constructor
    · rintro ⟨-, ht⟩
      have : meanResistant P n c ≤ meanResistant P n t := by rw [hc]; exact ht
      exact hmono.le_iff_le.1 this
    · intro ht
      have ht' : c ≤ t := ht
      exact ⟨hc0.trans ht', hc ▸ hmono.monotone ht'⟩
  have hζ : recurrenceScale P n = c := by rw [recurrenceScale, hset, csInf_Ici]
  rw [hζ]
  refine ⟨lt_of_le_of_ne hc0 fun h => ?_, hc, fun t ht => hmono.injective (ht.trans hc.symm)⟩
  rw [← h, meanResistant_zero] at hc
  linarith

private lemma recurrenceScale_log_identity {P : Params} {n : ℕ} (hn : 1 ≤ n)
    (h₀ : P.netRate₀ < 0) (h₁ : 0 < P.netRate₁) :
    P.netRate₁ * recurrenceScale P n +
        log (1 - exp ((P.netRate₀ - P.netRate₁) * recurrenceScale P n)) =
      log (P.netRate₁ - P.netRate₀) + P.α * log n := by
  obtain ⟨hpos, hval, -⟩ := recurrenceScale_spec hn h₀ h₁
  set z := recurrenceScale P n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hgap : 0 < P.netRate₁ - P.netRate₀ := by linarith
  have hE : 0 < 1 - exp ((P.netRate₀ - P.netRate₁) * z) := by
    have : exp ((P.netRate₀ - P.netRate₁) * z) < 1 :=
      Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (by linarith) hpos)
    linarith
  have hpow : 0 < (n : ℝ) ^ (1 - P.α) := rpow_one_sub_pos hn _
  have key : exp (P.netRate₁ * z) * (1 - exp ((P.netRate₀ - P.netRate₁) * z)) =
      (P.netRate₁ - P.netRate₀) * (n : ℝ) ^ P.α := by
    rw [meanResistant, div_eq_iff hgap.ne'] at hval
    have h2 : (n : ℝ) ^ (1 - P.α) *
          (exp (P.netRate₁ * z) * (1 - exp ((P.netRate₀ - P.netRate₁) * z))) =
        (n : ℝ) ^ (1 - P.α) * ((P.netRate₁ - P.netRate₀) * (n : ℝ) ^ P.α) := by
      rw [← mul_assoc, hval]
      calc (n : ℝ) * (P.netRate₁ - P.netRate₀)
          = (n : ℝ) ^ (1 - P.α) * (n : ℝ) ^ P.α * (P.netRate₁ - P.netRate₀) := by
            rw [← rpow_add hn', sub_add_cancel, rpow_one]
        _ = _ := by ring
    exact mul_left_cancel₀ hpow.ne' h2
  have := congrArg log key
  rw [log_mul (exp_pos _).ne' hE.ne', log_exp, log_mul hgap.ne' (rpow_one_sub_pos hn _).ne',
    log_rpow hn'] at this
  exact this

/-- **The deterministic recurrence scale grows without bound.** If `λ₀ < 0`, `λ₁ > 0` and
`α > 0`, then `ζ_n → ∞` as `n → ∞`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.3. -/
theorem tendsto_recurrenceScale_atTop {P : Params} (h₀ : P.netRate₀ < 0) (h₁ : 0 < P.netRate₁)
    (hα : 0 < P.α) : Tendsto (recurrenceScale P) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => (log (P.netRate₁ - P.netRate₀) + P.α * log n) / P.netRate₁)
      atTop atTop := by
    have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hα
    exact (tendsto_atTop_add_const_left _ _ h).atTop_div_const h₁
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨hpos, -, -⟩ := recurrenceScale_spec hn h₀ h₁
  have hid := recurrenceScale_log_identity hn h₀ h₁
  have hle : exp ((P.netRate₀ - P.netRate₁) * recurrenceScale P n) ≤ 1 :=
    exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)
  have hneg : log (1 - exp ((P.netRate₀ - P.netRate₁) * recurrenceScale P n)) ≤ 0 :=
    log_nonpos (by linarith) (by linarith [exp_pos ((P.netRate₀ - P.netRate₁) *
      recurrenceScale P n)])
  rw [div_le_iff₀ h₁]
  linarith

/-- **Recurrence scale minus its logarithmic order.** If `λ₀ < 0`, `λ₁ > 0` and `α > 0`, then
`ζ_n - (α / λ₁) log n → log (λ₁ - λ₀) / λ₁` as `n → ∞`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.3. -/
theorem tendsto_recurrenceScale_sub_log {P : Params} (h₀ : P.netRate₀ < 0)
    (h₁ : 0 < P.netRate₁) (hα : 0 < P.α) :
    Tendsto (fun n : ℕ => recurrenceScale P n - P.α / P.netRate₁ * log n) atTop
      (𝓝 (log (P.netRate₁ - P.netRate₀) / P.netRate₁)) := by
  have hz := tendsto_recurrenceScale_atTop h₀ h₁ hα
  have he : Tendsto (fun n : ℕ => exp ((P.netRate₀ - P.netRate₁) * recurrenceScale P n)) atTop
      (𝓝 0) :=
    tendsto_exp_atBot.comp (hz.const_mul_atTop_of_neg (by linarith))
  have h1 : Tendsto (fun n : ℕ => 1 - exp ((P.netRate₀ - P.netRate₁) * recurrenceScale P n))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub he
  have hl : Tendsto
      (fun n : ℕ => log (1 - exp ((P.netRate₀ - P.netRate₁) * recurrenceScale P n))) atTop
      (𝓝 0) := by
    have h2 := (continuousAt_log one_ne_zero).tendsto.comp h1
    rw [log_one] at h2
    exact h2
  have hlim : Tendsto (fun n : ℕ => (log (P.netRate₁ - P.netRate₀) -
      log (1 - exp ((P.netRate₀ - P.netRate₁) * recurrenceScale P n))) / P.netRate₁) atTop
      (𝓝 (log (P.netRate₁ - P.netRate₀) / P.netRate₁)) := by
    simpa using (tendsto_const_nhds.sub hl).div_const P.netRate₁
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hid := recurrenceScale_log_identity hn h₀ h₁
  field_simp
  linear_combination -hid

/-- **Logarithmic order of the recurrence scale.** If `λ₀ < 0`, `λ₁ > 0` and `α > 0`, then
`ζ_n / ((α / λ₁) log n) → 1` as `n → ∞`, that is `ζ_n ∼ (α / λ₁) log n`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.3. -/
theorem tendsto_recurrenceScale_div_log {P : Params} (h₀ : P.netRate₀ < 0)
    (h₁ : 0 < P.netRate₁) (hα : 0 < P.α) :
    Tendsto (fun n : ℕ => recurrenceScale P n / (P.α / P.netRate₁ * log n)) atTop (𝓝 1) := by
  have hL : Tendsto (fun n : ℕ => P.α / P.netRate₁ * log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (div_pos hα h₁)
  have hq := (tendsto_recurrenceScale_sub_log h₀ h₁ hα).div_atTop hL
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add hq
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  have hlog : log n ≠ 0 := fun h => by
    rw [h, mul_zero] at hn
    exact lt_irrefl 0 hn
  have hc : P.α / P.netRate₁ ≠ 0 := (div_pos hα h₁).ne'
  field_simp
  ring

/-- **Clone-number limit as an arrival integral.** If `λ₀ < 0`, then
`-λ₁ / (λ₀ r₁) = (λ₁ / r₁) ∫₀^∞ e^(λ₀ s) ds`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 6.3, Eq. (6.7). -/
theorem cloneNumberLimit_eq_integral {P : Params} (h₀ : P.netRate₀ < 0) :
    cloneNumberLimit P = P.netRate₁ / P.r₁ * ∫ s in Set.Ioi (0 : ℝ), exp (P.netRate₀ * s) := by
  rw [integral_exp_mul_Ioi h₀, mul_zero, exp_zero, cloneNumberLimit]
  ring

/-- **Simpson-index limit as an arrival integral.** If `λ₀ < 0`, `λ₁ > 0` and `r₁ > 0`, then
`2 r₁ (λ₁ - λ₀)² / (λ₁ (2 λ₁ - λ₀))` equals
`(λ₁ - λ₀)² (λ₁ / r₁) · 2 (r₁ / λ₁)² · ∫₀^∞ e^((λ₀ - 2 λ₁) s) ds`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.6). -/
theorem simpsonLimit_eq_integral {P : Params} (h₀ : P.netRate₀ < 0) (h₁ : 0 < P.netRate₁)
    (hr : 0 < P.r₁) :
    simpsonLimit P = (P.netRate₁ - P.netRate₀) ^ 2 * (P.netRate₁ / P.r₁) *
      (2 * (P.r₁ / P.netRate₁) ^ 2) *
        ∫ s in Set.Ioi (0 : ℝ), exp ((P.netRate₀ - 2 * P.netRate₁) * s) := by
  rw [integral_exp_mul_Ioi (by linarith), mul_zero, exp_zero, simpsonLimit]
  have h2 : 2 * P.netRate₁ - P.netRate₀ ≠ 0 := by linarith
  have h3 : P.netRate₀ - 2 * P.netRate₁ ≠ 0 := by linarith
  field_simp
  ring

/-- **The clone-number limit is positive.** If `λ₀ < 0`, `λ₁ > 0` and `r₁ > 0`, then
`-λ₁ / (λ₀ r₁) > 0`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Theorem 2. -/
theorem cloneNumberLimit_pos {P : Params} (h₀ : P.netRate₀ < 0) (h₁ : 0 < P.netRate₁)
    (hr : 0 < P.r₁) : 0 < cloneNumberLimit P :=
  div_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos h₀ hr)

/-- **The Simpson-index limit is positive.** If `λ₀ < 0`, `λ₁ > 0` and `r₁ > 0`, then
`2 r₁ (λ₁ - λ₀)² / (λ₁ (2 λ₁ - λ₀)) > 0`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Theorem 3. -/
theorem simpsonLimit_pos {P : Params} (h₀ : P.netRate₀ < 0) (h₁ : 0 < P.netRate₁)
    (hr : 0 < P.r₁) : 0 < simpsonLimit P := by
  have hg : 0 < P.netRate₁ - P.netRate₀ := by linarith
  exact div_pos (by positivity) (mul_pos h₁ (by linarith))

/-! ### The Simpson index of clone sizes -/

/-- **Simpson index of clone sizes.** For clone sizes `x : ι → ℕ`,
`R = ∑ᶠ i, (x i / ∑ᶠ j, x j)²`. Both sums are `finsum`, so they are `0` when infinitely many
sizes are nonzero; when every size is `0` the total is `0` and, with `x / 0 = 0`, `R = 0`.

Source: E. H. Simpson, *Measurement of Diversity*, Nature 163 (1949), p. 688; K. Leder, R. Sun,
Z. Wang and X. Zhang, *Parameter estimation from single patient, single time-point sequencing
data of recurrent tumors*, Journal of Mathematical Biology 89(5) (2024), 51,
<https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1, Eq. (2.2). -/
noncomputable def simpsonIndex {ι : Type*} (x : ι → ℕ) : ℝ :=
  ∑ᶠ i, ((x i : ℝ) / ∑ᶠ j, (x j : ℝ)) ^ 2

/-- **Relative clone sizes.** For sizes `x : Fin S → ℕ` with positive total, the point of the
standard simplex on `Fin S` with weights `x i / ∑ j, x j`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.2). -/
noncomputable def relativeSizes {S : ℕ} (x : Fin S → ℕ) (hx : 0 < ∑ i, x i) :
    StdSimplex ℝ (Fin S) where
  weights := Finsupp.equivFunOnFinite.symm fun i => (x i : ℝ) / ∑ j, (x j : ℝ)
  nonneg := by
    intro i
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_equivFunOnFinite_symm]
    positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [← Finset.sum_div, div_self]
    exact_mod_cast hx.ne'

/-- **Weights of the relative clone sizes.** For sizes `x : Fin S → ℕ` with positive total,
the weight of clone `i` is `x i / ∑ j, x j`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.2). -/
@[simp] theorem relativeSizes_weights {S : ℕ} (x : Fin S → ℕ) (hx : 0 < ∑ i, x i) (i : Fin S) :
    (relativeSizes x hx).weights i = (x i : ℝ) / ∑ j, (x j : ℝ) := by
  simp [relativeSizes]

/-- **The Simpson index is nonnegative.** For all clone sizes `x`, `simpsonIndex x ≥ 0`.

Source: E. H. Simpson, *Measurement of Diversity*, Nature 163 (1949), p. 688. -/
theorem simpsonIndex_nonneg {ι : Type*} (x : ι → ℕ) : 0 ≤ simpsonIndex x :=
  finsum_nonneg fun _ => sq_nonneg _

/-- **The Simpson index is at most one.** If only finitely many of the clone sizes `x` are
nonzero, then `simpsonIndex x ≤ 1`.

Source: E. H. Simpson, *Measurement of Diversity*, Nature 163 (1949), p. 688. -/
theorem simpsonIndex_le_one {ι : Type*} (x : ι → ℕ) (hx : (Function.support x).Finite) :
    simpsonIndex x ≤ 1 := by
  classical
  set s := hx.toFinset with hs
  have hsupp : ∀ j, x j ≠ 0 → j ∈ s := fun j hj => by
    rw [hs, Set.Finite.mem_toFinset]
    exact hj
  have hT : ∑ᶠ j, (x j : ℝ) = ∑ j ∈ s, (x j : ℝ) :=
    finsum_eq_sum_of_support_subset _ fun j hj => hsupp j fun h => hj (by simp [h])
  have hS : simpsonIndex x = ∑ i ∈ s, ((x i : ℝ) / ∑ j ∈ s, (x j : ℝ)) ^ 2 := by
    rw [simpsonIndex, hT]
    exact finsum_eq_sum_of_support_subset _ fun i hi => hsupp i fun h => hi (by simp [h])
  rw [hS]
  rcases eq_or_ne (∑ j ∈ s, (x j : ℝ)) 0 with hT0 | hT0
  · simp [hT0]
  · have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := s) (f := fun j => (x j : ℝ))
      fun j _ => Nat.cast_nonneg _
    calc ∑ i ∈ s, ((x i : ℝ) / ∑ j ∈ s, (x j : ℝ)) ^ 2
        = (∑ i ∈ s, (x i : ℝ) ^ 2) / (∑ j ∈ s, (x j : ℝ)) ^ 2 := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => div_pow _ _ _
      _ ≤ 1 := div_le_one_of_le₀ hsq (sq_nonneg _)

/-- **Simpson index and inverse Simpson index.** For sizes `x : Fin S → ℕ` with positive total,
`simpsonIndex x` is the reciprocal of the inverse Simpson index of the relative sizes.

Source: E. H. Simpson, *Measurement of Diversity*, Nature 163 (1949), p. 688. -/
theorem simpsonIndex_eq_inv_inverseSimpson {S : ℕ} (x : Fin S → ℕ) (hx : 0 < ∑ i, x i) :
    simpsonIndex x =
      (Domains.Biology.Ecology.InverseSimpson.inverseSimpson (relativeSizes x hx))⁻¹ := by
  have h := (Domains.Biology.Ecology.InverseSimpson.inverseSimpson_eq_iff_sum_sq_eq_inv
    (relativeSizes x hx) (∑ i, (relativeSizes x hx).weights i ^ 2)⁻¹).2 (inv_inv _).symm
  rw [h, inv_inv, simpsonIndex, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [relativeSizes_weights]

/-- **Bounds on the Simpson index.** For sizes `x : Fin S → ℕ` with positive total,
`1 / S ≤ simpsonIndex x ≤ 1`.

Source: E. H. Simpson, *Measurement of Diversity*, Nature 163 (1949), p. 688. -/
theorem simpsonIndex_mem_Icc {S : ℕ} (x : Fin S → ℕ) (hx : 0 < ∑ i, x i) :
    (S : ℝ)⁻¹ ≤ simpsonIndex x ∧ simpsonIndex x ≤ 1 := by
  obtain ⟨h1, hS⟩ :=
    Domains.Biology.Ecology.InverseSimpson.inverseSimpson_bounds (relativeSizes x hx)
  rw [simpsonIndex_eq_inv_inverseSimpson x hx]
  exact ⟨inv_anti₀ (by linarith) hS, inv_le_one_of_one_le₀ h1⟩

/-- **When the Simpson index is one.** For sizes `x : Fin S → ℕ` with positive total,
`simpsonIndex x = 1` exactly when some clone `i` holds every cell, `x i = ∑ j, x j`.

Source: E. H. Simpson, *Measurement of Diversity*, Nature 163 (1949), p. 688. -/
theorem simpsonIndex_eq_one_iff {S : ℕ} (x : Fin S → ℕ) (hx : 0 < ∑ i, x i) :
    simpsonIndex x = 1 ↔ ∃ i, x i = ∑ j, x j := by
  rw [simpsonIndex_eq_inv_inverseSimpson x hx, inv_eq_one,
    Domains.Biology.Ecology.InverseSimpson.inverseSimpson_eq_one_iff]
  have hT : (0 : ℝ) < ∑ j, (x j : ℝ) := by exact_mod_cast hx
  simp only [relativeSizes_weights]
  simp only [div_eq_one_iff_eq hT.ne']
  simp only [← Nat.cast_sum, Nat.cast_inj]

/-! ### The stochastic model -/

/-- **Noise of the recurrence model.** A triple `(ωₛ, ωₘ, ωᵣ)`: the noise `ωₛ` of the forest
of potential sensitive cells, the uniform coordinates `ωₘ c k` of the mutation clock of the
potential sensitive cell `c`, and the noise `ωᵣ (c, k)` of the forest of potential resistant
cells founded by the `k`-th potential mutation of `c`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.1. -/
abbrev Noise : Type :=
  BirthDeathTumourTree.Noise × (BirthDeathTumourTree.Cell → ℕ → I) ×
    (BirthDeathTumourTree.Cell × ℕ → BirthDeathTumourTree.Noise)

/-- **Law of the noise.** The product of `BirthDeathTumourTree.noiseLaw 0` for `ωₛ`,
independent uniform laws on `[0, 1]` for the coordinates `ωₘ c k`, and independent copies of
`BirthDeathTumourTree.noiseLaw 0` for the forests `ωᵣ q`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.1. -/
noncomputable def noiseLaw : Measure Noise :=
  (BirthDeathTumourTree.noiseLaw 0).prod
    ((Measure.infinitePi fun _ : BirthDeathTumourTree.Cell =>
        Measure.infinitePi fun _ : ℕ => (volume : Measure I)).prod
      (Measure.infinitePi fun _ : BirthDeathTumourTree.Cell × ℕ =>
        BirthDeathTumourTree.noiseLaw 0))

instance : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

/-- **Sensitive population.** `Z₀ⁿ(t)`: the population size at time `t` of the forest with `n`
founders, birth rate `r₀` and death rate `d₀`, driven by `ωₛ`
(`BirthDeathTumourTree.popSize n r₀ d₀ t ωₛ`).

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.1. -/
noncomputable def sensitiveSize (P : Params) (n : ℕ) (t : ℝ) (ω : Noise) : ℕ :=
  BirthDeathTumourTree.popSize n P.r₀ P.d₀ t ω.1

/-- **Mutation times.** The `k`-th potential mutation time (`k = 0, 1, …`) of the potential
sensitive cell `c`: its birth time plus `∑_{j ≤ k} -ln U_{c,j} / n^(-α)`, where
`U_{c,j} = ωₘ c j`, with `ln 0 = 0`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.1. -/
noncomputable def mutationTime (P : Params) (n : ℕ) (ω : Noise) (c : BirthDeathTumourTree.Cell)
    (k : ℕ) : ℝ :=
  BirthDeathTumourTree.birthTime P.r₀ P.d₀ ω.1 c.1 c.2 +
    ∑ j ∈ Finset.range (k + 1), -Real.log (ω.2.1 c j : ℝ) / (n : ℝ) ^ (-P.α)

/-- **Mutant clones.** The `k`-th potential mutation of the potential sensitive cell `c`
happens, `q = (c, k)`: `c` is born (`BirthDeathTumourTree.IsBorn n r₀ d₀ ωₛ`) and its `k`-th
mutation time is before the end `birthTime c + lifetime c` of its life.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.1. -/
def IsMutant (P : Params) (n : ℕ) (ω : Noise) (q : BirthDeathTumourTree.Cell × ℕ) : Prop :=
  BirthDeathTumourTree.IsBorn n P.r₀ P.d₀ ω.1 q.1.1 q.1.2 ∧
    mutationTime P n ω q.1 q.2 <
      BirthDeathTumourTree.birthTime P.r₀ P.d₀ ω.1 q.1.1 q.1.2 +
        BirthDeathTumourTree.lifetime P.r₀ P.d₀ ω.1 q.1

open Classical in
/-- **Clone sizes.** `X_q(t)`: for a mutant clone `q = (c, k)`, the population size at time
`t - mutationTime c k` of the forest with one founder, birth rate `r₁` and death rate `d₁`,
driven by `ωᵣ q`; `0` when `q` is not a mutant clone.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Sections 2.1 and 2.2. -/
noncomputable def cloneSize (P : Params) (n : ℕ) (t : ℝ) (ω : Noise)
    (q : BirthDeathTumourTree.Cell × ℕ) : ℕ :=
  if IsMutant P n ω q then
    BirthDeathTumourTree.popSize 1 P.r₁ P.d₁ (t - mutationTime P n ω q.1 q.2) (ω.2.2 q)
  else 0

/-- **Resistant population.** `Z₁ⁿ(t) = ∑ᶠ q, X_q(t)`, a `finsum` (`0` when infinitely many
clones are nonempty at `t`).

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.1. -/
noncomputable def resistantSize (P : Params) (n : ℕ) (t : ℝ) (ω : Noise) : ℕ :=
  ∑ᶠ q, cloneSize P n t ω q

/-- **Clones that never go extinct.** The forest of potential resistant cells of `q` has a
living cell at every time `s ≥ 0` (`BirthDeathTumourTree.Survives 1 r₁ d₁ s`).

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.2. -/
def NeverExtinct (P : Params) (ω : Noise) (q : BirthDeathTumourTree.Cell × ℕ) : Prop :=
  ∀ s, 0 ≤ s → ω.2.2 q ∈ BirthDeathTumourTree.Survives 1 P.r₁ P.d₁ s

/-- **Number of surviving clones.** `I_n(t)`: the number of mutant clones `q = (c, k)` with
`mutationTime c k < t` that never go extinct (`Set.ncard`, `0` if infinitely many).

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.2. -/
noncomputable def cloneCount (P : Params) (n : ℕ) (t : ℝ) (ω : Noise) : ℕ :=
  {q | IsMutant P n ω q ∧ mutationTime P n ω q.1 q.2 < t ∧ NeverExtinct P ω q}.ncard

/-- **Number of observed clones.** `Î_n(t)`: the number of mutant clones `q = (c, k)` with
`mutationTime c k < t` whose forest has a living cell at time `t - mutationTime c k`
(`Set.ncard`, `0` if infinitely many).

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.2, Remark 2.3. -/
noncomputable def aliveCloneCount (P : Params) (n : ℕ) (t : ℝ) (ω : Noise) : ℕ :=
  {q | IsMutant P n ω q ∧ mutationTime P n ω q.1 q.2 < t ∧
    ω.2.2 q ∈ BirthDeathTumourTree.Survives 1 P.r₁ P.d₁ (t - mutationTime P n ω q.1 q.2)}.ncard

/-- **Simpson index of the resistant clones.** `R_n(t)`: `simpsonIndex` of the clone sizes
`X_q(t)`, so `∑ᶠ q, (X_q(t) / Z₁ⁿ(t))²`, and `0` when `Z₁ⁿ(t) = 0`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Section 2.2, Eq. (2.2). -/
noncomputable def simpsonAt (P : Params) (n : ℕ) (t : ℝ) (ω : Noise) : ℝ :=
  simpsonIndex (cloneSize P n t ω)

/-- **Recurrence of the tumour.** The resistant population reaches `n`: `n ≤ Z₁ⁿ(t)` for some
`t ≥ 0`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.1) with `β = 1`, Remark 2.5. -/
def Recurs (P : Params) (n : ℕ) (ω : Noise) : Prop :=
  ∃ t, 0 ≤ t ∧ n ≤ resistantSize P n t ω

/-- **Recurrence time.** `γ_n = inf {t ≥ 0 : n ≤ Z₁ⁿ(t)}`; as an infimum in `ℝ` it is `0` when
the resistant population never reaches `n`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.1) with `β = 1`. -/
noncomputable def recurrenceTime (P : Params) (n : ℕ) (ω : Noise) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ n ≤ resistantSize P n t ω}

/-- **The recurrence time is nonnegative.** For all parameters, `n` and noise `ω`, `γ_n ≥ 0`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.1). -/
theorem recurrenceTime_nonneg (P : Params) (n : ℕ) (ω : Noise) : 0 ≤ recurrenceTime P n ω :=
  Real.sInf_nonneg fun _ ht => ht.1

/-- **Recurrence time without recurrence.** For all parameters, `n` and noise `ω`, if the
resistant population never reaches `n`, then `recurrenceTime P n ω = 0`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.1) and Remark 2.5. -/
theorem recurrenceTime_of_not_recurs {P : Params} {n : ℕ} {ω : Noise} (h : ¬ Recurs P n ω) :
    recurrenceTime P n ω = 0 := by
  have he : {t : ℝ | 0 ≤ t ∧ n ≤ resistantSize P n t ω} = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun ht => h ⟨t, ht⟩
  rw [recurrenceTime, he, Real.sInf_empty]

/-- **The Simpson index of the resistant clones lies in `[0, 1]`.** For all parameters, `n`,
times `t` and noise `ω` such that only finitely many clones are nonempty at `t`,
`0 ≤ R_n(t) ≤ 1`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
Eq. (2.2). -/
theorem simpsonAt_le_one {P : Params} {n : ℕ} {t : ℝ} {ω : Noise}
    (h : (Function.support (cloneSize P n t ω)).Finite) :
    0 ≤ simpsonAt P n t ω ∧ simpsonAt P n t ω ≤ 1 :=
  ⟨simpsonIndex_nonneg _, simpsonIndex_le_one _ h⟩

/-- **Surviving clones are observed.** For all parameters, `n`, times `t` and noise `ω` such
that only finitely many mutant clones born before `t` are alive at `t`, `I_n(t) ≤ Î_n(t)`.

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1,
proof of Corollary 1. -/
theorem cloneCount_le_aliveCloneCount {P : Params} {n : ℕ} {t : ℝ} {ω : Noise}
    (hfin : {q | IsMutant P n ω q ∧ mutationTime P n ω q.1 q.2 < t ∧
      ω.2.2 q ∈ BirthDeathTumourTree.Survives 1 P.r₁ P.d₁
        (t - mutationTime P n ω q.1 q.2)}.Finite) :
    cloneCount P n t ω ≤ aliveCloneCount P n t ω :=
  Set.ncard_le_ncard (fun _ ⟨hm, ht, hs⟩ => ⟨hm, ht, hs _ (sub_nonneg.2 ht.le)⟩) hfin

end Domains.Biology.CancerGenomics.RecurrentTumourClones
