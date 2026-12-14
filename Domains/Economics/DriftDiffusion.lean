/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.HittingTime

/-!
# Choice processes and drift-diffusion models

Fudenberg, Strack and Strzalecki observe binary choices together with decision times: a choice
process is a probability distribution on `A × T`, with `A = {l, r}` and `T = [0, ∞)`, and `p(t)` is
the probability of the correct choice conditional on stopping at time `t`. In a drift-diffusion
model (DDM) the decision is made when the signal `Z_t = δ t + α √2 B_t`, for a standard Brownian
motion `B`, first reaches the symmetric boundary `±b(t)`, choosing `l` at the upper boundary and
`r` at the lower one.

This file defines choice processes with continuous densities of decision times, the accuracy
`p(t)` they determine, increasing, decreasing and constant accuracy, and the choice process of a
DDM. The alternative `l` is `true` and `r` is `false`.

## References

[D. Fudenberg, P. Strack and T. Strzalecki, *Speed, accuracy, and the optimal timing of choices*
(Section I.A and Section I.B, pp. 3654–3656, Definitions 1 and 2 and equations (1) and
(2))][fudenberg2018speed]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Domains.Economics.DriftDiffusion

/-! ### Choice processes and accuracy -/

/-- **Choice process with decision-time densities.** A choice process `Q`, a distribution on
`{l, r} × [0, ∞)` with `l` written `true`, has decision-time densities `gL` and `gR` if these are
nonnegative, continuous on `(0, ∞)` with `gL + gR > 0` there, and the two parts of the
distribution of the decision time, on the choice `l` and on the choice `r`, have densities `gL` and
`gR` on `(0, ∞)`: `Q({l} × s) = ∫_{s ∩ (0, ∞)} gL` and `Q({r} × s) = ∫_{s ∩ (0, ∞)} gR` for every
measurable `s`, the integrals being taken with respect to Lebesgue measure on `(0, ∞)`.

The source assumes that a choice process has full support so that conditional probabilities given
the decision time are well defined; the densities, assumed as on the page, are how this statement
makes them well defined.

The densities are assumed, as on the page; the source's proof also takes a density of the decision
time as given (Appendix, proof of Theorem 1).

Source: [D. Fudenberg, P. Strack and T. Strzalecki, *Speed, accuracy, and the optimal timing of
choices* (Section I.A, pp. 3654–3655, choice processes and their decomposition by decision
time)][fudenberg2018speed]; the density reading is the one the page assumes. -/
def HasDecisionTimeDensities (Q : Measure (Bool × ℝ≥0)) (gL gR : ℝ≥0 → ℝ) : Prop :=
  (∀ t, 0 ≤ gL t) ∧ (∀ t, 0 ≤ gR t) ∧ ContinuousOn gL (Set.Ioi 0) ∧
    ContinuousOn gR (Set.Ioi 0) ∧ (∀ t, 0 < t → 0 < gL t + gR t) ∧
    ∀ s : Set ℝ≥0, MeasurableSet s →
      Q ({true} ×ˢ s) = ∫⁻ x in {x : ℝ | 0 < x ∧ x.toNNReal ∈ s}, ENNReal.ofReal (gL x.toNNReal) ∧
      Q ({false} ×ˢ s) = ∫⁻ x in {x : ℝ | 0 < x ∧ x.toNNReal ∈ s}, ENNReal.ofReal (gR x.toNNReal)

/-- **Accuracy.** For decision-time densities `gL` (choice `l`) and `gR` (choice `r`) and the
correct alternative `correct` (`true` for `l`), the probability of the correct choice conditional
on stopping at time `t` is `p(t) = g_correct(t) / (gL(t) + gR(t))`.

Source: [D. Fudenberg, P. Strack and T. Strzalecki, *Speed, accuracy, and the optimal timing of
choices* (Section I.A, p. 3655, the probability p(t) of the correct choice conditional on stopping
at t)][fudenberg2018speed]; computing it as a ratio of the decision-time densities is the reading
here. -/
noncomputable def accuracy (correct : Bool) (gL gR : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (if correct then gL t else gR t) / (gL t + gR t)

/-- **Increasing accuracy.** There is increasing accuracy when `p` is monotone increasing on the
decision times `t > 0`, where the densities define it.

Source: [D. Fudenberg, P. Strack and T. Strzalecki, *Speed, accuracy, and the optimal timing of
choices* (Section I.A, p. 3655, Definition 1)][fudenberg2018speed]. -/
def HasIncreasingAccuracy (p : ℝ≥0 → ℝ) : Prop :=
  MonotoneOn p (Set.Ioi 0)

/-- **Decreasing accuracy.** There is decreasing accuracy when `p` is monotone decreasing on the
decision times `t > 0`.

Source: [D. Fudenberg, P. Strack and T. Strzalecki, *Speed, accuracy, and the optimal timing of
choices* (Section I.A, p. 3655, Definition 1)][fudenberg2018speed]. -/
def HasDecreasingAccuracy (p : ℝ≥0 → ℝ) : Prop :=
  AntitoneOn p (Set.Ioi 0)

/-- **Constant accuracy.** There is constant accuracy when `p` is constant on the decision times
`t > 0`.

Source: [D. Fudenberg, P. Strack and T. Strzalecki, *Speed, accuracy, and the optimal timing of
choices* (Section I.A, p. 3655, Definition 1)][fudenberg2018speed]. -/
def HasConstantAccuracy (p : ℝ≥0 → ℝ) : Prop :=
  ∃ c : ℝ, ∀ t, 0 < t → p t = c

/-- The accuracy of a correct choice and of an incorrect choice add up to one where
`gL + gR > 0`.

Source: derived here. -/
theorem accuracy_add_accuracy_not (correct : Bool) {gL gR : ℝ≥0 → ℝ} {t : ℝ≥0}
    (h : 0 < gL t + gR t) : accuracy correct gL gR t + accuracy (!correct) gL gR t = 1 := by
  cases correct <;>
    simp [accuracy, ← add_div, div_self h.ne', add_comm]

/-- Accuracy lies in `[0, 1]` for nonnegative densities with `gL + gR > 0`.

Source: derived here. -/
theorem accuracy_mem_Icc (correct : Bool) {gL gR : ℝ≥0 → ℝ} {t : ℝ≥0} (hL : 0 ≤ gL t)
    (hR : 0 ≤ gR t) (h : 0 < gL t + gR t) : accuracy correct gL gR t ∈ Set.Icc 0 1 := by
  cases correct
  · simp only [accuracy, Bool.false_eq_true, ↓reduceIte]
    exact ⟨div_nonneg hR h.le, (div_le_one h).2 (by linarith)⟩
  · simp only [accuracy, ↓reduceIte]
    exact ⟨div_nonneg hL h.le, (div_le_one h).2 (by linarith)⟩

/-! ### Drift-diffusion models -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Signal of a DDM.** For a process `B`, a drift `δ` and `α`, the signal is
`Z_t = δ t + α √2 B_t`; in a DDM, `B` is a standard Brownian motion, so `Z` is a Brownian motion
with drift `δ` and volatility `α √2`, started at `0`.

Source: [D. Fudenberg, P. Strack and T. Strzalecki, *Speed, accuracy, and the optimal timing of
choices* (Section I.B, p. 3655, equation (1))][fudenberg2018speed]. -/
noncomputable def ddmSignal (B : ℝ≥0 → Ω → ℝ) (δ α : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  δ * t + α * √2 * B t ω

/-- **Hitting time of a DDM.** For a boundary `b`, the hitting time is
`τ = inf {t ≥ 0 : |Z_t| ≥ b(t)}`, the first time the absolute value of the signal reaches the
boundary, and `∞` if it never does. It is Mathlib's `hittingAfter` of the process `|Z_t| - b(t)`
in `[0, ∞)` after time `0`.

Source: [D. Fudenberg, P. Strack and T. Strzalecki, *Speed, accuracy, and the optimal timing of
choices* (Section I.B, p. 3656, equation (2))][fudenberg2018speed]. -/
noncomputable def ddmHittingTime (B : ℝ≥0 → Ω → ℝ) (δ α : ℝ) (b : ℝ≥0 → ℝ) :
    Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω => |ddmSignal B δ α t ω| - b t) (Set.Ici 0) 0

/-- **Decision time and choice of a DDM.** The decision time is the hitting time `τ` (read as `0`
where it is infinite, a null event under the source's assumption that the agent stops in finite
time with probability one), and the choice is `l` if `Z_τ = b(τ)` and `r` otherwise; at the
hitting time of a continuous signal with `b(τ) ≠ 0`, `Z_τ = -b(τ)` is the only other case.

Source: [D. Fudenberg, P. Strack and T. Strzalecki, *Speed, accuracy, and the optimal timing of
choices* (Section I.B, p. 3656, the decision rule choosing l if Z_τ = b(τ) and r if
Z_τ = −b(τ))][fudenberg2018speed]; the value on the null events is the reading here. -/
noncomputable def ddmOutcome (B : ℝ≥0 → Ω → ℝ) (δ α : ℝ) (b : ℝ≥0 → ℝ) (ω : Ω) :
    Bool × ℝ≥0 := by
  classical
  exact
    (decide (ddmSignal B δ α ((ddmHittingTime B δ α b ω).untopD 0) ω =
      b ((ddmHittingTime B δ α b ω).untopD 0)), (ddmHittingTime B δ α b ω).untopD 0)

/-- **Choice process of a DDM.** `P(δ, α, b)` is the distribution of the choice and the decision
time of the DDM with signal `Z_t = δ t + α √2 B_t` and boundary `b`; a choice process has the DDM
representation `(δ, α, b)` if it is `P(δ, α, b)`.

Source: [D. Fudenberg, P. Strack and T. Strzalecki, *Speed, accuracy, and the optimal timing of
choices* (Section I.B, p. 3656, the choice process P(δ, α, b) and Definition
2)][fudenberg2018speed]. -/
noncomputable def ddmChoiceProcess (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (δ α : ℝ)
    (b : ℝ≥0 → ℝ) : Measure (Bool × ℝ≥0) :=
  P.map (ddmOutcome B δ α b)

end Domains.Economics.DriftDiffusion
