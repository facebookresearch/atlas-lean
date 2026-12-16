/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.MonotoneConvergence
import Domains.Biology.Epidemiology.SIRExistence

/-!
# Viable and safe sets of the SIR model under an ICU constraint

Normalized susceptible and infectious densities `s, i` evolve under a contact-reducing control
`u(t) ∈ [0, uMax]`, `0 ≤ uMax < β`:

  `s' = -(β - u) s i`,   `i' = (β - u) s i - γ i`,

with `β, γ > 0`, on the triangle `𝕋 = {(s, i) ∈ (0, 1]² : s + i ≤ 1}`. An ICU capacity
`i_M ∈ (0, 1)` imposes `i(t) ≤ i_M` for all `t ≥ 0`. Controls are Lebesgue measurable
(`IsAdmissible`), so trajectories are Carathéodory solutions (`IsSolution`): continuous functions
satisfying the integrated equations.

With `σ_c = γ / (β - c)` (`threshold`), the boundary curve `Φ_c` (`boundary σ_c i_M`) is `i_M` on
`(0, σ_c)` and `σ_c + i_M - s + σ_c log (s / σ_c)` for `s ≥ σ_c`; `Φ₀` is the curve for `c = 0`
and `Φ_max` the one for `c = uMax`.

## Main results

* `IsSolution.s_eq_mul_exp`, `IsSolution.i_eq_mul_exp`, `IsSolution.add_eq`: the
  integrating-factor forms of `s` and `i`, and `s + i = s₀ + i₀ - γ ∫₀ᵗ i`.
* `IsSolution.mem_triangle`: the triangle `𝕋` is invariant.
* `IsSolution.firstIntegral_eq`: along any admissible control,
  `s + i - σ log s` changes by `∫₀ᵗ (σ (β - u) - γ) i`; hence it is conserved under a constant
  control `c` with `σ = σ_c` (`IsSolution.firstIntegral_eq_of_const`), non-decreasing for
  `σ = σ_max` (`IsSolution.monotoneOn_firstIntegral_max`) and non-increasing for `σ = σ₀`
  (`IsSolution.antitoneOn_firstIntegral_zero`): the laminar-flow comparison.
* `continuous_boundary`, `antitone_boundary`, `boundary_le`, `boundary_eq_iff`,
  `boundary_zero_le_boundary_max`: properties of the boundary curves.
* `IsSolution.asymptotics`: `s` is strictly decreasing, `i(t) → 0`, and `s(t) → s_∞` with
  `0 < s_∞ < 1` and `s_∞ < σ_max`; `IsSolution.limit_lt_threshold_zero`: `s_∞ < γ / β` when
  `u ∈ L¹(0, ∞)`.
* `viableSet_eq`, `safeSet_eq`: `𝓑 = {(s, i) ∈ 𝕋 : 0 < i ≤ Φ_max(s)}` and
  `𝓐 = {(s, i) ∈ 𝕋 : 0 < i ≤ Φ₀(s)}`; `le_of_mem_safeSet`: from `𝓐`, every admissible control
  keeps `i ≤ i_M`.
* `IsSolution.eq_of_initial`: uniqueness of trajectories.

Existence of a trajectory for a non-constant measurable control is deferred to
`WantedExt.Biology.Epidemiology.ICUConstrainedSIRWanted`; constant controls are covered here
(`exists_isSolution_const`), via `MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg`.

## References

* L. Freddi and D. Goreac, *Infinite horizon optimal control of a SIR epidemic under an ICU
  constraint*, Journal of Convex Analysis 31(2) (2024), 525–562; numbering from the preprint
  arXiv:2306.10513: Theorem 2.1, Lemma 2.3, Proposition 2.4, Theorem 2.6, Definition 3.1 and
  Theorems 3.2–3.3.
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.ICUConstrainedSIR

/-- **Admissible control.** A control with bound `uMax` is a Lebesgue-measurable function
`u : ℝ → ℝ` with `0 ≤ u(t) ≤ uMax` at every time `t`: a representative, with values in
`[0, uMax]` everywhere, of an element of `L^∞(0, ∞; [0, uMax])`. Only its values on `[0, ∞)`
enter the dynamics, where it lowers the transmission rate from `β` to `β - u(t)`.
Source: Freddi and Goreac, arXiv:2306.10513, Section 1 (the control set `U`). -/
structure IsAdmissible (uMax : ℝ) (u : ℝ → ℝ) : Prop where
  /-- The control is Lebesgue measurable. -/
  measurable : Measurable u
  /-- The control is nonnegative. -/
  nonneg : ∀ t, 0 ≤ u t
  /-- The control is at most `uMax`. -/
  le : ∀ t, u t ≤ uMax

/-- **Trajectory of the controlled SIR system.** `(s, i)` solves
`s' = -(β - u) s i`, `i' = (β - u) s i - γ i` on `[0, ∞)` in the Carathéodory sense: `s` and
`i` are continuous on `[0, ∞)` and, for every `t ≥ 0`,
`s(t) = s(0) - ∫₀ᵗ (β - u) s i` and `i(t) = i(0) + ∫₀ᵗ ((β - u) s i - γ i)`.
This is the source's notion of solution (absolutely continuous functions satisfying the
equations almost everywhere), written in integral form.
Source: Freddi and Goreac, arXiv:2306.10513, eq. (1.1) and Theorem 2.1. -/
structure IsSolution (β γ : ℝ) (u s i : ℝ → ℝ) : Prop where
  /-- The susceptible density is continuous on `[0, ∞)`. -/
  continuousOn_s : ContinuousOn s (Ici 0)
  /-- The infectious density is continuous on `[0, ∞)`. -/
  continuousOn_i : ContinuousOn i (Ici 0)
  /-- Integrated susceptible equation. -/
  s_eq : ∀ t, 0 ≤ t → s t = s 0 - ∫ τ in (0 : ℝ)..t, (β - u τ) * s τ * i τ
  /-- Integrated infectious equation. -/
  i_eq : ∀ t, 0 ≤ t → i t = i 0 + ∫ τ in (0 : ℝ)..t, ((β - u τ) * s τ * i τ - γ * i τ)

/-- **The invariant triangle** `𝕋 = {(s, i) ∈ (0, 1]² : s + i ≤ 1}` of normalized
susceptible and infectious densities. Source: Freddi and Goreac, arXiv:2306.10513,
Theorem 2.1. -/
def triangle : Set (ℝ × ℝ) := {x | x.1 ∈ Ioc 0 1 ∧ x.2 ∈ Ioc 0 1 ∧ x.1 + x.2 ≤ 1}

/-- **Immunity threshold under a constant control.** `σ_c = γ / (β - c)`: under the constant
control `c < β` and for `i > 0`, `i` grows exactly while `s > σ_c`; `σ₀ = γ / β` is the
herd-immunity threshold. For `c = β`, Lean's convention `γ / 0 = 0` applies; the results
assume `c < β`.
Source: Freddi and Goreac, arXiv:2306.10513, Section 2 (the herd-immunity threshold `γ / β`) and
Section 3 (the maximum points `γ / (β - c)` of the trajectories of constant controls). -/
noncomputable def threshold (β γ c : ℝ) : ℝ := γ / (β - c)

/-- **Boundary curve of the viability zones.** For a threshold `σ > 0` and an ICU capacity
`i_M`, `Φ(s) = i_M` for `s < σ` and `Φ(s) = σ + i_M - s + σ log (s / σ)` for `s ≥ σ`: the
constant `i_M` glued to the level curve of `s + i - σ log s` through its peak `(σ, i_M)`.
`Φ₀ = boundary (threshold β γ 0) i_M` and `Φ_max = boundary (threshold β γ uMax) i_M`.
The case `s ≤ 0`, outside the model, falls in the first branch.
Source: Freddi and Goreac, arXiv:2306.10513, Section 3 (the curves `Φ₀` and `Φ_max`). -/
noncomputable def boundary (σ iM s : ℝ) : ℝ :=
  if s < σ then iM else σ + iM - s + σ * log (s / σ)

/-- **First integral of the SIR system.** `V_σ(s, i) = s + i - σ log s`. For `σ = σ_c` with
`0 ≤ c < β`, it is conserved along trajectories of the constant control `c` that start with
`s(0) > 0` (see `IsSolution.firstIntegral_eq_of_const`). It is used only for `s > 0`.
Source: Freddi and Goreac, arXiv:2306.10513, eq. (2.6). -/
noncomputable def firstIntegral (σ s i : ℝ) : ℝ := s + i - σ * log s

/-- **Viable set.** `𝓑` is the set of initial states `(s₀, i₀) ∈ 𝕋` from which some admissible
control (bound `uMax`) has a trajectory with `i(t) ≤ i_M` for all `t ≥ 0`. Trajectories are
unique (`IsSolution.eq_of_initial`). Source: Freddi and Goreac, arXiv:2306.10513,
Definition 3.1. -/
def viableSet (β γ uMax iM : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ triangle ∧ ∃ u, IsAdmissible uMax u ∧ ∃ s i, IsSolution β γ u s i ∧ s 0 = x.1 ∧
    i 0 = x.2 ∧ ∀ t, 0 ≤ t → i t ≤ iM}

/-- **Safe set.** `𝓐` is the set of initial states `(s₀, i₀) ∈ 𝕋` whose uncontrolled
trajectory (`u ≡ 0`) keeps `i(t) ≤ i_M` for all `t ≥ 0`; such a trajectory exists
(`exists_isSolution_const`) and is unique (`IsSolution.eq_of_initial`).
Source: Freddi and Goreac, arXiv:2306.10513, Definition 3.1. -/
def safeSet (β γ iM : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ triangle ∧ ∃ s i, IsSolution β γ (fun _ => 0) s i ∧ s 0 = x.1 ∧ i 0 = x.2 ∧
    ∀ t, 0 ≤ t → i t ≤ iM}

/-! ### Thresholds and boundary curves -/

section Boundary

variable {β γ c σ σ' iM s : ℝ}

/-- **The threshold is positive.** `σ_c > 0` for `γ > 0` and `c < β`. -/
theorem threshold_pos (hγ : 0 < γ) (hc : c < β) : 0 < threshold β γ c :=
  div_pos hγ (sub_pos.2 hc)

/-- **Defining relation of the threshold.** `σ_c (β - c) = γ` for `c < β`. -/
theorem threshold_mul (hc : c < β) : threshold β γ c * (β - c) = γ :=
  div_mul_cancel₀ γ (sub_pos.2 hc).ne'

/-- **Control raises the threshold.** `σ₀ = γ / β ≤ σ_max = γ / (β - uMax)` for `γ ≥ 0` and
`0 ≤ uMax < β`. Source: Freddi and Goreac, arXiv:2306.10513, Remark 2.5. -/
theorem threshold_zero_le (hγ : 0 ≤ γ) {uMax : ℝ} (hu0 : 0 ≤ uMax) (huβ : uMax < β) :
    threshold β γ 0 ≤ threshold β γ uMax :=
  div_le_div_of_nonneg_left hγ (sub_pos.2 huβ) (by linarith)

/-- **Control strictly raises the threshold.** `σ₀ < σ_max` for `γ > 0` and `0 < uMax < β`.
Source: Freddi and Goreac, arXiv:2306.10513, Remark 2.5. -/
theorem threshold_zero_lt (hγ : 0 < γ) {uMax : ℝ} (hu0 : 0 < uMax) (huβ : uMax < β) :
    threshold β γ 0 < threshold β γ uMax :=
  div_lt_div_of_pos_left hγ (sub_pos.2 huβ) (by linarith)

theorem boundary_of_lt (h : s < σ) : boundary σ iM s = iM := by simp [boundary, h]

theorem boundary_of_le (h : σ ≤ s) : boundary σ iM s = σ + iM - s + σ * log (s / σ) := by
  simp [boundary, not_lt.2 h]

/-- `σ log (x / σ) - x` is antitone on `[σ, ∞)`. -/
private theorem mul_log_div_sub_le (hσ : 0 < σ) {a b : ℝ} (ha : σ ≤ a) (hab : a ≤ b) :
    σ * log (b / σ) - b ≤ σ * log (a / σ) - a := by
  have ha0 : 0 < a := hσ.trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have h := log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [log_div hb0.ne' ha0.ne'] at h
  rw [log_div hb0.ne' hσ.ne', log_div ha0.ne' hσ.ne']
  have h1 : σ * (log b - log a) ≤ σ * (b / a - 1) := mul_le_mul_of_nonneg_left h hσ.le
  have h2 : σ * (b / a - 1) ≤ b - a := by
    have : b - a - σ * (b / a - 1) = (a - σ) * (b - a) / a := by field_simp
    have : 0 ≤ (a - σ) * (b - a) / a :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) ha0.le
    linarith
  nlinarith

/-- `σ log (x / σ) - x` is strictly antitone on `[σ, ∞)`. -/
private theorem mul_log_div_sub_lt (hσ : 0 < σ) {a b : ℝ} (ha : σ ≤ a) (hab : a < b) :
    σ * log (b / σ) - b < σ * log (a / σ) - a := by
  have ha0 : 0 < a := hσ.trans_le ha
  have hb0 : 0 < b := ha0.trans hab
  have h := log_lt_sub_one_of_pos (div_pos hb0 ha0) (by
    rw [Ne, div_eq_one_iff_eq ha0.ne']; exact hab.ne')
  rw [log_div hb0.ne' ha0.ne'] at h
  rw [log_div hb0.ne' hσ.ne', log_div ha0.ne' hσ.ne']
  have h1 : σ * (log b - log a) < σ * (b / a - 1) := mul_lt_mul_of_pos_left h hσ
  have h2 : σ * (b / a - 1) ≤ b - a := by
    have : b - a - σ * (b / a - 1) = (a - σ) * (b - a) / a := by field_simp
    have : 0 ≤ (a - σ) * (b - a) / a :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) ha0.le
    linarith
  nlinarith

/-- **The boundary curve through its maximum.** For `σ ≠ 0`,
`Φ(s) = i_M + (σ - x + σ log (x / σ))` with `x = max s σ`. -/
theorem boundary_eq_max (hσ : σ ≠ 0) (s : ℝ) :
    boundary σ iM s = iM + (σ - max s σ + σ * log (max s σ / σ)) := by
  rcases lt_or_ge s σ with h | h
  · rw [boundary_of_lt h, max_eq_right h.le, div_self hσ, log_one]; ring
  · rw [boundary_of_le h, max_eq_left h]; ring

/-- **Continuity of the boundary curve.** For `σ > 0`, `Φ` is continuous on `ℝ`; the two
branches meet at `s = σ` with value `i_M`. -/
theorem continuous_boundary (hσ : 0 < σ) : Continuous (boundary σ iM) := by
  rw [funext (boundary_eq_max hσ.ne')]
  have hm : Continuous fun s : ℝ => max s σ := continuous_id.max continuous_const
  refine continuous_const.add ((continuous_const.sub hm).add (continuous_const.mul
    ((hm.div_const σ).log fun s => ?_)))
  exact (div_pos (hσ.trans_le (le_max_right s σ)) hσ).ne'

/-- **Monotonicity of the boundary curve.** For `σ > 0`, `Φ` is non-increasing on `ℝ`. -/
theorem antitone_boundary (hσ : 0 < σ) : Antitone (boundary σ iM) := by
  intro a b hab
  rw [boundary_eq_max hσ.ne', boundary_eq_max hσ.ne']
  have := mul_log_div_sub_le hσ (le_max_right a σ) (max_le_max hab le_rfl)
  linarith

/-- **Strict monotonicity past the peak.** For `σ > 0`, `Φ` is strictly decreasing on
`[σ, ∞)`. -/
theorem strictAntiOn_boundary (hσ : 0 < σ) : StrictAntiOn (boundary σ iM) (Ici σ) := by
  intro a ha b _ hab
  rw [boundary_of_le ha, boundary_of_le (le_trans ha hab.le)]
  have := mul_log_div_sub_lt hσ ha hab
  linarith

/-- **Peak value of the boundary curve.** `Φ(σ) = i_M`. -/
theorem boundary_self (hσ : σ ≠ 0) : boundary σ iM σ = iM := by
  rw [boundary_of_le le_rfl, div_self hσ, log_one]; ring

/-- **The boundary curve stays below the ICU capacity.** For `σ > 0`, `Φ(s) ≤ i_M`. -/
theorem boundary_le (hσ : 0 < σ) (s : ℝ) : boundary σ iM s ≤ iM := by
  rw [boundary_eq_max hσ.ne']
  have := mul_log_div_sub_le hσ le_rfl (le_max_right s σ)
  rw [div_self hσ.ne', log_one] at this
  linarith

/-- **Where the boundary curve reaches the ICU capacity.** For `σ > 0`, `Φ(s) = i_M` exactly
when `s ≤ σ`: the peak of the level curve is at `s = σ`. -/
theorem boundary_eq_iff (hσ : 0 < σ) : boundary σ iM s = iM ↔ s ≤ σ := by
  refine ⟨fun h => not_lt.1 fun hs => ?_, fun h => ?_⟩
  · have := strictAntiOn_boundary (iM := iM) hσ (mem_Ici.2 le_rfl) (mem_Ici.2 hs.le) hs
    rw [boundary_self hσ.ne', h] at this
    exact this.false
  · rcases h.lt_or_eq with h | rfl
    · exact boundary_of_lt h
    · exact boundary_self hσ.ne'

/-- **Level curve through the peak.** For `0 < σ ≤ s`, the point `(s, Φ(s))` lies on the level
set `s + i - σ log s = σ + i_M - σ log σ` of the first integral. -/
theorem firstIntegral_boundary (hσ : 0 < σ) (hs : σ ≤ s) :
    firstIntegral σ s (boundary σ iM s) = σ + iM - σ * log σ := by
  rw [firstIntegral, boundary_of_le hs, log_div (hσ.trans_le hs).ne' hσ.ne']
  ring

/-- **The level curves of the first integral peak at `s = σ`.** For `σ, s > 0` and any `K`,
the point `i = K - s + σ log s` of the level curve `s + i - σ log s = K` satisfies
`i ≤ K - σ + σ log σ`. Source: Freddi and Goreac, arXiv:2306.10513, Section 3 (property 2 of
the trajectories of constant controls). -/
theorem level_le (hσ : 0 < σ) (hs : 0 < s) (K : ℝ) :
    K - s + σ * log s ≤ K - σ + σ * log σ := by
  have hl := log_le_sub_one_of_pos (div_pos hs hσ)
  rw [log_div hs.ne' hσ.ne'] at hl
  have : σ * (log s - log σ) ≤ σ * (s / σ - 1) := mul_le_mul_of_nonneg_left hl hσ.le
  rw [mul_sub σ (s / σ), mul_div_cancel₀ s hσ.ne', mul_one] at this
  linarith

/-- **Comparison of boundary curves.** For `0 < σ ≤ σ'`, `Φ_σ(s) ≤ Φ_σ'(s)` for every `s`. -/
theorem boundary_mono (hσ : 0 < σ) (hσσ' : σ ≤ σ') (s : ℝ) :
    boundary σ iM s ≤ boundary σ' iM s := by
  rcases lt_or_ge s σ' with h | h
  · rw [boundary_of_lt h]; exact boundary_le hσ s
  have hσ' : 0 < σ' := hσ.trans_le hσσ'
  have hs : 0 < s := hσ'.trans_le h
  rw [boundary_of_le (hσσ'.trans h), boundary_of_le h, log_div hs.ne' hσ.ne',
    log_div hs.ne' hσ'.ne']
  have h1 := log_le_sub_one_of_pos (div_pos hσ' hσ)
  rw [log_div hσ'.ne' hσ.ne'] at h1
  have h1' : σ * (log σ' - log σ) ≤ σ * (σ' / σ - 1) := mul_le_mul_of_nonneg_left h1 hσ.le
  rw [mul_sub σ (σ' / σ), mul_div_cancel₀ σ' hσ.ne', mul_one] at h1'
  have h2 : 0 ≤ (σ' - σ) * (log s - log σ') :=
    mul_nonneg (sub_nonneg.2 hσσ') (sub_nonneg.2 (log_le_log hσ' h))
  nlinarith

/-- **Strict comparison of boundary curves.** For `0 < σ < σ'` and `s > σ`,
`Φ_σ(s) < Φ_σ'(s)`. -/
theorem boundary_lt_boundary (hσ : 0 < σ) (hσσ' : σ < σ') (hs : σ < s) :
    boundary σ iM s < boundary σ' iM s := by
  rcases lt_or_ge s σ' with h | h
  · rw [boundary_of_lt h]
    exact lt_of_le_of_ne (boundary_le hσ s) fun he => (not_le.2 hs) ((boundary_eq_iff hσ).1 he)
  have hσ' : 0 < σ' := hσ.trans hσσ'
  have hs0 : 0 < s := hσ'.trans_le h
  rw [boundary_of_le hs.le, boundary_of_le h, log_div hs0.ne' hσ.ne', log_div hs0.ne' hσ'.ne']
  have h1 := log_lt_sub_one_of_pos (div_pos hσ' hσ) (by
    rw [Ne, div_eq_one_iff_eq hσ.ne']; exact hσσ'.ne')
  rw [log_div hσ'.ne' hσ.ne'] at h1
  have h1' : σ * (log σ' - log σ) < σ * (σ' / σ - 1) := mul_lt_mul_of_pos_left h1 hσ
  rw [mul_sub σ (σ' / σ), mul_div_cancel₀ σ' hσ.ne', mul_one] at h1'
  have h2 : 0 ≤ (σ' - σ) * (log s - log σ') :=
    mul_nonneg (sub_nonneg.2 hσσ'.le) (sub_nonneg.2 (log_le_log hσ' h))
  nlinarith

/-- **Comparison `Φ₀ ≤ Φ_max`.** For `γ > 0` and `0 ≤ uMax < β`, the boundary curve of the
uncontrolled flow lies below that of the maximal control: `Φ₀(s) ≤ Φ_max(s)` for every `s`.
Source: Freddi and Goreac, arXiv:2306.10513, Section 3 (the curves `Φ₀` and `Φ_max`,
Figure 3). -/
theorem boundary_zero_le_boundary_max (hγ : 0 < γ) {uMax : ℝ} (hu0 : 0 ≤ uMax)
    (huβ : uMax < β) (s : ℝ) :
    boundary (threshold β γ 0) iM s ≤ boundary (threshold β γ uMax) iM s :=
  boundary_mono (threshold_pos hγ (by linarith)) (threshold_zero_le hγ.le hu0 huβ) s

end Boundary

/-! ### Trajectories -/

/-- **Admissible controls are interval integrable.** -/
theorem IsAdmissible.intervalIntegrable {uMax : ℝ} {u : ℝ → ℝ} (hu : IsAdmissible uMax u)
    (a b : ℝ) : IntervalIntegrable u volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := uMax) measure_Ioc_lt_top.ne
    hu.measurable.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hu.nonneg t)]
  exact hu.le t

/-- If `y(τ) = y(0) + ∫₀^τ a y` on `[0, t]`, with `a` integrable and `y` continuous there, then
`y(t) = y(0) e^{∫₀ᵗ a}`. -/
private theorem eq_mul_exp_of_eq_add_integral {a y : ℝ → ℝ} {t : ℝ}
    (ha : IntervalIntegrable a volume 0 t) (hy : ContinuousOn y (uIcc 0 t))
    (heq : ∀ τ ∈ uIcc 0 t, y τ = y 0 + ∫ r in (0 : ℝ)..τ, a r * y r) :
    y t = y 0 * exp (∫ r in (0 : ℝ)..t, a r) := by
  have h0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have hay : IntervalIntegrable (fun r => a r * y r) volume 0 t := ha.mul_continuousOn hy
  have hA := ha.absolutelyContinuousOnInterval_intervalIntegral h0
  have hI := hay.absolutelyContinuousOnInterval_intervalIntegral h0
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨K, hK⟩ := (contDiff_exp.contDiffOn (s := Icc (-M) M) (n := 1)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hE : AbsolutelyContinuousOnInterval (fun τ => exp (-∫ r in (0 : ℝ)..τ, a r)) 0 t :=
    hK.comp_absolutelyContinuousOnInterval (g := fun τ => -∫ r in (0 : ℝ)..τ, a r)
      (fun τ hτ => by
        obtain ⟨h1, h2⟩ := abs_le.1 (by simpa [Real.norm_eq_abs] using hM τ hτ)
        exact ⟨by linarith, by linarith⟩) hA.neg
  set F : ℝ → ℝ := fun τ => (y 0 + ∫ r in (0 : ℝ)..τ, a r * y r) *
    exp (-∫ r in (0 : ℝ)..τ, a r) with hF
  have hFac : AbsolutelyContinuousOnInterval F 0 t :=
    ((contDiffOn_const (c := y 0)).absolutelyContinuousOnInterval.add hI).fun_mul hE
  have hd : ∀ᵐ x, x ∈ uIcc 0 t → HasDerivAt F 0 x := by
    filter_upwards [hay.ae_hasDerivAt_integral, ha.ae_hasDerivAt_integral] with x h1 h2 hx
    have hY := (h1 hx 0 h0).const_add (y 0)
    have hEx := ((h2 hx 0 h0).neg).exp
    convert hY.mul hEx using 1
    have := heq x hx
    rw [← this]
    ring
  obtain ⟨C, hC⟩ := hFac.const_of_ae_hasDerivAt_zero hd
  have hFt := hC t right_mem_uIcc
  have hF0 := hC 0 h0
  simp only [hF, intervalIntegral.integral_same, neg_zero, exp_zero, add_zero, mul_one]
    at hF0 hFt
  rw [← heq t right_mem_uIcc] at hFt
  calc y t = y t * exp (-∫ r in (0 : ℝ)..t, a r) * exp (∫ r in (0 : ℝ)..t, a r) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ = y 0 * exp (∫ r in (0 : ℝ)..t, a r) := by rw [hFt, ← hF0]

/-- Integrated form of an increment: `∫₀ᵇ g - ∫₀ᵃ g = ∫ₐᵇ g ≥ 0` for `g ≥ 0`. -/
private theorem monotoneOn_of_eq_add_integral {V g : ℝ → ℝ}
    (hV : ∀ t, 0 ≤ t → V t = V 0 + ∫ τ in (0 : ℝ)..t, g τ)
    (hg : ∀ t, 0 ≤ t → IntervalIntegrable g volume 0 t) (hpos : ∀ t, 0 ≤ t → 0 ≤ g t) :
    MonotoneOn V (Ici 0) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  have hsub := intervalIntegral.integral_interval_sub_left (hg b hb) (hg a ha)
  have hnn : 0 ≤ ∫ τ in a..b, g τ :=
    intervalIntegral.integral_nonneg hab fun τ hτ => hpos τ (ha.trans hτ.1)
  rw [hV a ha, hV b hb]
  linarith

private theorem antitoneOn_of_eq_add_integral {V g : ℝ → ℝ}
    (hV : ∀ t, 0 ≤ t → V t = V 0 + ∫ τ in (0 : ℝ)..t, g τ)
    (hg : ∀ t, 0 ≤ t → IntervalIntegrable g volume 0 t) (hneg : ∀ t, 0 ≤ t → g t ≤ 0) :
    AntitoneOn V (Ici 0) := by
  have := monotoneOn_of_eq_add_integral (V := fun t => -V t) (g := fun t => -g t)
    (fun t ht => by rw [hV t ht, intervalIntegral.integral_neg]; ring)
    (fun t ht => (hg t ht).neg) (fun t ht => neg_nonneg.2 (hneg t ht))
  exact fun a ha b hb hab => neg_le_neg_iff.1 (this ha hb hab)

namespace IsSolution

variable {β γ uMax : ℝ} {u s i : ℝ → ℝ}

private theorem cs (h : IsSolution β γ u s i) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn s (uIcc 0 t) :=
  h.continuousOn_s.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)

private theorem ci (h : IsSolution β γ u s i) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn i (uIcc 0 t) :=
  h.continuousOn_i.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)

private theorem ii_rate (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i) {t : ℝ}
    (ht : 0 ≤ t) : IntervalIntegrable (fun τ => (β - u τ) * i τ) volume 0 t :=
  (intervalIntegrable_const.sub (hu.intervalIntegrable 0 t)).mul_continuousOn (h.ci ht)

private theorem ii_force (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i) {t : ℝ}
    (ht : 0 ≤ t) : IntervalIntegrable (fun τ => (β - u τ) * s τ * i τ) volume 0 t :=
  ((intervalIntegrable_const.sub (hu.intervalIntegrable 0 t)).mul_continuousOn
    (h.cs ht)).mul_continuousOn (h.ci ht)

private theorem ii_growth (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i) {t : ℝ}
    (ht : 0 ≤ t) : IntervalIntegrable (fun τ => (β - u τ) * s τ - γ) volume 0 t :=
  ((intervalIntegrable_const.sub (hu.intervalIntegrable 0 t)).mul_continuousOn
    (h.cs ht)).sub intervalIntegrable_const

private theorem ii_i (h : IsSolution β γ u s i) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable i volume 0 t :=
  (h.ci ht).intervalIntegrable

/-- **Susceptibles, integrating-factor form.** Along a trajectory of an admissible control,
`s(t) = s(0) e^{-∫₀ᵗ (β - u) i}` for `t ≥ 0`.
Source: Freddi and Goreac, arXiv:2306.10513, proof of Theorem 2.1. -/
theorem s_eq_mul_exp (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i) {t : ℝ}
    (ht : 0 ≤ t) : s t = s 0 * exp (-∫ τ in (0 : ℝ)..t, (β - u τ) * i τ) := by
  rw [← intervalIntegral.integral_neg]
  refine eq_mul_exp_of_eq_add_integral (h.ii_rate hu ht).neg (h.cs ht) fun τ hτ => ?_
  rw [uIcc_of_le ht] at hτ
  rw [h.s_eq τ hτ.1, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  ring

/-- **Infectives, integrating-factor form.** Along a trajectory of an admissible control,
`i(t) = i(0) e^{∫₀ᵗ ((β - u) s - γ)}` for `t ≥ 0`.
Source: Freddi and Goreac, arXiv:2306.10513, proof of Theorem 2.1. -/
theorem i_eq_mul_exp (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i) {t : ℝ}
    (ht : 0 ≤ t) : i t = i 0 * exp (∫ τ in (0 : ℝ)..t, ((β - u τ) * s τ - γ)) := by
  refine eq_mul_exp_of_eq_add_integral (h.ii_growth hu ht) (h.ci ht) fun τ hτ => ?_
  rw [uIcc_of_le ht] at hτ
  rw [h.i_eq τ hτ.1]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  ring

/-- **Positivity of susceptibles.** Along a trajectory of an admissible control, if `s(0) > 0`,
then `s(t) > 0` for all `t ≥ 0`. -/
theorem s_pos (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i) (hs0 : 0 < s 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < s t := by
  rw [h.s_eq_mul_exp hu ht]; positivity

/-- **Positivity of infectives.** Along a trajectory of an admissible control, if `i(0) > 0`,
then `i(t) > 0` for all `t ≥ 0`. -/
theorem i_pos (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i) (hi0 : 0 < i 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < i t := by
  rw [h.i_eq_mul_exp hu ht]; positivity

theorem i_nonneg (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i) (hi0 : 0 ≤ i 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ i t := by
  rw [h.i_eq_mul_exp hu ht]; positivity

/-- **Integrated balance.** Along a trajectory of an admissible control,
`s(t) + i(t) = s(0) + i(0) - γ ∫₀ᵗ i` for `t ≥ 0`.
Source: Freddi and Goreac, arXiv:2306.10513, Lemma 2.3, eq. (2.3). -/
theorem add_eq (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i) {t : ℝ} (ht : 0 ≤ t) :
    s t + i t = s 0 + i 0 - γ * ∫ τ in (0 : ℝ)..t, i τ := by
  rw [h.s_eq t ht, h.i_eq t ht,
    intervalIntegral.integral_sub (h.ii_force hu ht) ((h.ii_i ht).const_mul γ),
    intervalIntegral.integral_const_mul]
  ring

/-- **Susceptibles never increase.** Along a trajectory of an admissible control with bound
`uMax ≤ β`, if `s(0) ≥ 0` and `i(0) ≥ 0`, then `s(t) ≤ s(0)` for all `t ≥ 0`. -/
theorem s_le (hu : IsAdmissible uMax u) (huβ : uMax ≤ β) (h : IsSolution β γ u s i)
    (hs0 : 0 ≤ s 0) (hi0 : 0 ≤ i 0) {t : ℝ} (ht : 0 ≤ t) : s t ≤ s 0 := by
  rw [h.s_eq_mul_exp hu ht]
  refine mul_le_of_le_one_right hs0 (exp_le_one_iff.2 (neg_nonpos.2 ?_))
  exact intervalIntegral.integral_nonneg ht fun τ hτ =>
    mul_nonneg (by linarith [hu.le τ]) (h.i_nonneg hu hi0 hτ.1)

/-- **Invariance of the triangle.** A trajectory of an admissible control (`γ ≥ 0`) that starts
in `𝕋` stays in `𝕋`.
Source: Freddi and Goreac, arXiv:2306.10513, Theorem 2.1. -/
theorem mem_triangle (hu : IsAdmissible uMax u) (hγ : 0 ≤ γ)
    (h : IsSolution β γ u s i) (hx : (s 0, i 0) ∈ triangle) {t : ℝ} (ht : 0 ≤ t) :
    (s t, i t) ∈ triangle := by
  obtain ⟨⟨hs0, -⟩, ⟨hi0, -⟩, hsum⟩ := hx
  have hst := h.s_pos hu hs0 ht
  have hit := h.i_pos hu hi0 ht
  have hint : 0 ≤ ∫ τ in (0 : ℝ)..t, i τ :=
    intervalIntegral.integral_nonneg ht fun τ hτ => (h.i_pos hu hi0 hτ.1).le
  have hadd := h.add_eq hu ht
  have : s t + i t ≤ 1 := by simp only at hsum; nlinarith
  exact ⟨⟨hst, by linarith⟩, ⟨hit, by linarith⟩, this⟩

/-- **Time-varying first integral.** Along a trajectory of an admissible control with
`s(0) > 0`, for every `σ` and `t ≥ 0`,
`s(t) + i(t) - σ log s(t) = s(0) + i(0) - σ log s(0) + ∫₀ᵗ (σ (β - u) - γ) i`.
Source: Freddi and Goreac, arXiv:2306.10513, Lemma 2.3 and proof of Theorem 3.2. -/
theorem firstIntegral_eq (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i) (hs0 : 0 < s 0)
    (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    firstIntegral σ (s t) (i t) =
      firstIntegral σ (s 0) (i 0) + ∫ τ in (0 : ℝ)..t, (σ * (β - u τ) - γ) * i τ := by
  have hlog : log (s t) = log (s 0) + -∫ τ in (0 : ℝ)..t, (β - u τ) * i τ := by
    rw [h.s_eq_mul_exp hu ht, log_mul hs0.ne' (exp_pos _).ne', log_exp]
  have hint : ∫ τ in (0 : ℝ)..t, (σ * (β - u τ) - γ) * i τ =
      σ * (∫ τ in (0 : ℝ)..t, (β - u τ) * i τ) - γ * ∫ τ in (0 : ℝ)..t, i τ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((h.ii_rate hu ht).const_mul σ) ((h.ii_i ht).const_mul γ)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    ring
  have hadd := h.add_eq hu ht
  rw [firstIntegral, firstIntegral, hlog, hint]
  linear_combination hadd

private theorem coeff_eq {c : ℝ} (hcβ : c < β) (v : ℝ) :
    threshold β γ c * (β - v) - γ = γ * (c - v) / (β - c) := by
  have : β - c ≠ 0 := (sub_pos.2 hcβ).ne'
  rw [threshold]
  field_simp
  ring

/-- **Laminar-flow comparison, controls at most `c`.** If `u` is an admissible control with
`u ≤ c < β` everywhere and `γ ≥ 0`, then along a trajectory of `u` with `s(0) > 0`, `i(0) ≥ 0`,
the first integral `s + i - σ_c log s` is non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_firstIntegral (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i)
    (hs0 : 0 < s 0) (hi0 : 0 ≤ i 0) (hγ : 0 ≤ γ) {c : ℝ} (hcβ : c < β) (huc : ∀ t, u t ≤ c) :
    MonotoneOn (fun t => firstIntegral (threshold β γ c) (s t) (i t)) (Ici 0) :=
  monotoneOn_of_eq_add_integral (fun t ht => h.firstIntegral_eq hu hs0 _ ht)
    (fun t ht => ((h.ii_rate hu ht).const_mul (threshold β γ c) |>.sub
      ((h.ii_i ht).const_mul γ)).congr
      (fun r _ => by ring))
    (fun t ht => by
      rw [coeff_eq hcβ]
      exact mul_nonneg (div_nonneg (mul_nonneg hγ (sub_nonneg.2 (huc t))) (sub_pos.2 hcβ).le)
        (h.i_nonneg hu hi0 ht))

/-- **Laminar-flow comparison, controls at least `c`.** If `u` is an admissible control with
`c ≤ u` everywhere, `c < β` and `γ ≥ 0`, then along a trajectory of `u` with `s(0) > 0`,
`i(0) ≥ 0`, the first integral `s + i - σ_c log s` is non-increasing on `[0, ∞)`. -/
theorem antitoneOn_firstIntegral (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i)
    (hs0 : 0 < s 0) (hi0 : 0 ≤ i 0) (hγ : 0 ≤ γ) {c : ℝ} (hcβ : c < β) (hcu : ∀ t, c ≤ u t) :
    AntitoneOn (fun t => firstIntegral (threshold β γ c) (s t) (i t)) (Ici 0) :=
  antitoneOn_of_eq_add_integral (fun t ht => h.firstIntegral_eq hu hs0 _ ht)
    (fun t ht => ((h.ii_rate hu ht).const_mul (threshold β γ c) |>.sub
      ((h.ii_i ht).const_mul γ)).congr
      (fun r _ => by ring))
    (fun t ht => by
      rw [coeff_eq hcβ]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hγ (sub_nonpos.2 (hcu t))) (sub_pos.2 hcβ).le)
        (h.i_nonneg hu hi0 ht))

/-- **Laminar flow under the maximal control.** Along a trajectory of any admissible control
(`uMax < β`, `γ ≥ 0`, `s(0) > 0`, `i(0) ≥ 0`), `s + i - σ_max log s` with
`σ_max = γ / (β - uMax)` is non-decreasing on `[0, ∞)`: trajectories cross the level curves of
the maximal control upwards. Source: Freddi and Goreac, arXiv:2306.10513, proof of
Theorem 3.2. -/
theorem monotoneOn_firstIntegral_max (hu : IsAdmissible uMax u) (huβ : uMax < β)
    (h : IsSolution β γ u s i) (hs0 : 0 < s 0) (hi0 : 0 ≤ i 0) (hγ : 0 ≤ γ) :
    MonotoneOn (fun t => firstIntegral (threshold β γ uMax) (s t) (i t)) (Ici 0) :=
  h.monotoneOn_firstIntegral hu hs0 hi0 hγ huβ hu.le

/-- **Laminar flow without control.** Along a trajectory of any admissible control
(`0 < β`, `γ ≥ 0`, `s(0) > 0`, `i(0) ≥ 0`), `s + i - σ₀ log s` with `σ₀ = γ / β` is
non-increasing on `[0, ∞)`: trajectories cross the level curves of the uncontrolled flow
downwards. Source: Freddi and Goreac, arXiv:2306.10513, proof of Proposition 2.4(2) (the
inequality `s + i - s₀ - i₀ ≤ (γ / β) log (s / s₀)`). -/
theorem antitoneOn_firstIntegral_zero (hu : IsAdmissible uMax u) (hβ : 0 < β)
    (h : IsSolution β γ u s i) (hs0 : 0 < s 0) (hi0 : 0 ≤ i 0) (hγ : 0 ≤ γ) :
    AntitoneOn (fun t => firstIntegral (threshold β γ 0) (s t) (i t)) (Ici 0) :=
  h.antitoneOn_firstIntegral hu hs0 hi0 hγ hβ hu.nonneg

/-- **Conservation law under a constant control.** Along a trajectory of the constant control
`c` with `0 ≤ c < β` and `s(0) > 0`, `s + i - σ_c log s` (`σ_c = γ / (β - c)`) is constant on
`[0, ∞)`. Source: Freddi and Goreac, arXiv:2306.10513, eq. (2.6). -/
theorem firstIntegral_eq_of_const {c : ℝ} (hc0 : 0 ≤ c) (hcβ : c < β)
    (h : IsSolution β γ (fun _ => c) s i) (hs0 : 0 < s 0) {t : ℝ} (ht : 0 ≤ t) :
    firstIntegral (threshold β γ c) (s t) (i t) = firstIntegral (threshold β γ c) (s 0) (i 0) := by
  have hu : IsAdmissible c fun _ => c := ⟨measurable_const, fun _ => hc0, fun _ => le_rfl⟩
  rw [h.firstIntegral_eq hu hs0 _ ht, threshold_mul hcβ, sub_self]
  simp

/-- **Susceptibles strictly decrease.** For an admissible control with `uMax < β` and a
trajectory with `s(0) > 0`, `i(0) > 0`, `s` is strictly decreasing on `[0, ∞)`.
Source: Freddi and Goreac, arXiv:2306.10513, Proposition 2.4(1). -/
theorem strictAntiOn_s (hu : IsAdmissible uMax u) (huβ : uMax < β) (h : IsSolution β γ u s i)
    (hs0 : 0 < s 0) (hi0 : 0 < i 0) : StrictAntiOn s (Ici 0) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  have hab' : IntervalIntegrable (fun τ => (β - u τ) * i τ) volume a b :=
    (h.ii_rate hu hb).mono_set (by
      rw [uIcc_of_le hb, uIcc_of_le hab.le]; exact Icc_subset_Icc ha le_rfl)
  have hpos : 0 < ∫ τ in a..b, (β - u τ) * i τ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hab' (fun τ hτ =>
      mul_pos (by linarith [hu.le τ]) (h.i_pos hu hi0 (ha.trans hτ.1.le))) hab
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (h.ii_rate hu ha) hab'
  rw [h.s_eq_mul_exp hu ha, h.s_eq_mul_exp hu hb, ← hsplit, neg_add, exp_add, ← mul_assoc]
  exact mul_lt_of_lt_one_right (by positivity) (exp_lt_one_iff.2 (neg_lt_zero.2 hpos))

private theorem exists_tendsto_of_antitoneOn {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0))
    (hb : ∀ t, 0 ≤ t → 0 ≤ f t) : ∃ L, Tendsto f atTop (𝓝 L) ∧ ∀ t, 0 ≤ t → L ≤ f t := by
  have hmax : ∀ t : ℝ, max t 0 ∈ Ici (0 : ℝ) := fun t => le_max_right t 0
  have hlim : Tendsto f atTop (𝓝 (⨅ t, f (max t 0))) :=
    (tendsto_atTop_ciInf (f := fun t => f (max t 0))
      (fun a b hab => hf (hmax a) (hmax b) (max_le_max hab le_rfl))
      ⟨0, by rintro _ ⟨t, rfl⟩; exact hb _ (hmax t)⟩).congr'
      (eventually_atTop.2 ⟨0, fun t ht => by simp only [max_eq_left ht]⟩)
  exact ⟨_, hlim, fun t ht => le_of_tendsto hlim
    (eventually_atTop.2 ⟨t, fun τ hτ => hf ht (ht.trans hτ) hτ⟩)⟩

/-- **Asymptotic behaviour of controlled trajectories.** Let `γ > 0`, let `u` be an admissible
control with `uMax < β`, and let `(s, i)` be a trajectory starting in `𝕋`. Then `s` is strictly
decreasing on `[0, ∞)`, `i(t) → 0`, and `s(t) → s_∞` with `0 < s_∞ < 1` and
`s_∞ < σ_max = γ / (β - uMax)`.
Source: Freddi and Goreac, arXiv:2306.10513, Proposition 2.4. -/
theorem asymptotics (hu : IsAdmissible uMax u) (huβ : uMax < β) (hγ : 0 < γ)
    (h : IsSolution β γ u s i) (hx : (s 0, i 0) ∈ triangle) :
    StrictAntiOn s (Ici 0) ∧ ∃ sInf : ℝ, Tendsto s atTop (𝓝 sInf) ∧ Tendsto i atTop (𝓝 0) ∧
      0 < sInf ∧ sInf < 1 ∧ sInf < threshold β γ uMax := by
  have hs0 : 0 < s 0 := hx.1.1
  have hs1 : s 0 ≤ 1 := hx.1.2
  have hi0 : 0 < i 0 := hx.2.1.1
  have hspos := fun t (ht : 0 ≤ t) => h.s_pos hu hs0 ht
  have hipos := fun t (ht : 0 ≤ t) => h.i_pos hu hi0 ht
  have hstrict := h.strictAntiOn_s hu huβ hs0 hi0
  obtain ⟨sInf, hsl, hsle⟩ :=
    exists_tendsto_of_antitoneOn hstrict.antitoneOn fun t ht => (hspos t ht).le
  obtain ⟨L', hsum, -⟩ := exists_tendsto_of_antitoneOn (f := fun t => s t + i t)
    (antitoneOn_of_eq_add_integral (g := fun τ => -(γ * i τ))
      (fun t ht => by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, h.add_eq hu ht]
        ring)
      (fun t ht => ((h.ii_i ht).const_mul γ).neg)
      (fun t ht => neg_nonpos.2 (mul_nonneg hγ.le (hipos t ht).le)))
    (fun t ht => (add_pos (hspos t ht) (hipos t ht)).le)
  have hil' : Tendsto i atTop (𝓝 (L' - sInf)) :=
    (hsum.sub hsl).congr fun t => add_sub_cancel_left (s t) (i t)
  have hintle : ∀ t, 0 ≤ t → γ * ∫ τ in (0 : ℝ)..t, i τ ≤ s 0 + i 0 := fun t ht => by
    have := h.add_eq hu ht
    linarith [hspos t ht, hipos t ht]
  -- The epidemic dies out: a positive limit of `i` would make `∫₀ᵗ i` unbounded.
  have hL0 : L' - sInf = 0 := by
    by_contra hne
    have hLnn : 0 ≤ L' - sInf :=
      ge_of_tendsto hil' (eventually_atTop.2 ⟨0, fun t ht => (hipos t ht).le⟩)
    have hLpos : 0 < L' - sInf := lt_of_le_of_ne hLnn (Ne.symm hne)
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hil'.eventually (lt_mem_nhds (half_lt_self hLpos)))
    have ha : 0 ≤ max t₁ 0 := le_max_right _ _
    have haT : max t₁ 0 ≤ max t₁ 0 + 2 * ((s 0 + i 0) / γ + 1) / (L' - sInf) :=
      le_add_of_nonneg_right (by positivity)
    have hT := ha.trans haT
    have hiaT : IntervalIntegrable i volume (max t₁ 0)
        (max t₁ 0 + 2 * ((s 0 + i 0) / γ + 1) / (L' - sInf)) :=
      (h.ii_i hT).mono_set (by
        rw [uIcc_of_le hT, uIcc_of_le haT]; exact Icc_subset_Icc ha le_rfl)
    have h1 := intervalIntegral.integral_mono_on haT intervalIntegrable_const hiaT
      fun τ hτ => (ht₁ τ ((le_max_left _ _).trans hτ.1)).le
    have h4 : 2 * ((s 0 + i 0) / γ + 1) / (L' - sInf) * ((L' - sInf) / 2) =
        (s 0 + i 0) / γ + 1 := by field_simp
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, h4] at h1
    have h2 : 0 ≤ ∫ τ in (0 : ℝ)..max t₁ 0, i τ :=
      intervalIntegral.integral_nonneg ha fun τ hτ => (hipos τ hτ.1).le
    have h3 := hintle _ hT
    rw [← intervalIntegral.integral_add_adjacent_intervals (h.ii_i ha) hiaT] at h3
    have h6 : γ * ((s 0 + i 0) / γ + 1) ≤ γ * ((∫ τ in (0 : ℝ)..max t₁ 0, i τ) +
        ∫ τ in max t₁ 0..max t₁ 0 + 2 * ((s 0 + i 0) / γ + 1) / (L' - sInf), i τ) :=
      mul_le_mul_of_nonneg_left (by linarith) hγ.le
    have h5 : γ * ((s 0 + i 0) / γ + 1) = s 0 + i 0 + γ := by field_simp
    linarith
  have hil : Tendsto i atTop (𝓝 0) := hL0 ▸ hil'
  -- `s` stays above a positive bound.
  have hlow : ∀ t, 0 ≤ t → s 0 * exp (-(β * ((s 0 + i 0) / γ))) ≤ s t := fun t ht => by
    rw [h.s_eq_mul_exp hu ht]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) hs0.le
    have h1 : ∫ τ in (0 : ℝ)..t, (β - u τ) * i τ ≤ ∫ τ in (0 : ℝ)..t, β * i τ :=
      intervalIntegral.integral_mono_on ht (h.ii_rate hu ht) ((h.ii_i ht).const_mul β)
        fun τ hτ => mul_le_mul_of_nonneg_right (by linarith [hu.nonneg τ]) (hipos τ hτ.1).le
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 : ∫ τ in (0 : ℝ)..t, i τ ≤ (s 0 + i 0) / γ := by
      rw [le_div_iff₀ hγ, mul_comm]; exact hintle t ht
    have hβ : 0 ≤ β := (hu.nonneg 0).trans ((hu.le 0).trans huβ.le)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hβ)
  have hpos : 0 < sInf := (by positivity : 0 < s 0 * exp (-(β * ((s 0 + i 0) / γ)))).trans_le
    (ge_of_tendsto hsl (eventually_atTop.2 ⟨0, hlow⟩))
  have hlt1 : sInf < 1 := ((hsle 1 zero_le_one).trans_lt
    (hstrict (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one)).trans_le hs1
  -- If `s_∞ ≥ σ_max`, then `i` never decreases.
  have hlt : sInf < threshold β γ uMax := by
    by_contra hge
    have hge := not_lt.1 hge
    have hσ := threshold_pos hγ huβ
    have hgrow : ∀ t, 0 ≤ t → i 0 ≤ i t := fun t ht => by
      rw [h.i_eq_mul_exp hu ht]
      refine le_mul_of_one_le_right hi0.le
        (one_le_exp (intervalIntegral.integral_nonneg ht fun τ hτ => ?_))
      have h1 : threshold β γ uMax ≤ s τ := hge.trans (hsle τ hτ.1)
      have h2 : (β - uMax) * threshold β γ uMax ≤ (β - u τ) * s τ :=
        mul_le_mul (by linarith [hu.le τ]) h1 hσ.le (by linarith [hu.le τ])
      rw [mul_comm, threshold_mul huβ] at h2
      linarith
    have := ge_of_tendsto hil (eventually_atTop.2 ⟨0, hgrow⟩)
    linarith
  exact ⟨hstrict, sInf, hsl, hil, hpos, hlt1, hlt⟩

/-- **Herd immunity under an integrable control.** Let `γ > 0`, let `u` be an admissible
control with bound `uMax < β` and `u ∈ L¹(0, ∞)`, and let `(s, i)` be a trajectory starting in
`𝕋` with `s(t) → s_∞` as `t → ∞`. Then `s_∞ < σ₀ = γ / β`: the herd-immunity threshold is
crossed. Source: Freddi and Goreac, arXiv:2306.10513, Theorem 2.6. -/
theorem limit_lt_threshold_zero (hu : IsAdmissible uMax u) (huβ : uMax < β) (hγ : 0 < γ)
    (h : IsSolution β γ u s i) (hx : (s 0, i 0) ∈ triangle) (hL1 : IntegrableOn u (Ioi 0))
    {sInf : ℝ} (hs : Tendsto s atTop (𝓝 sInf)) : sInf < threshold β γ 0 := by
  obtain ⟨hstrict, -, -, hil, -⟩ := h.asymptotics hu huβ hγ hx
  have hs0 : 0 < s 0 := hx.1.1
  have hs1 : s 0 ≤ 1 := hx.1.2
  have hi0 : 0 < i 0 := hx.2.1.1
  have hβ : 0 < β := (hu.nonneg 0).trans_lt ((hu.le 0).trans_lt huβ)
  have hsle : ∀ t, 0 ≤ t → sInf ≤ s t := fun t ht => le_of_tendsto hs
    (eventually_atTop.2 ⟨t, fun τ hτ => hstrict.antitoneOn ht (ht.trans hτ) hτ⟩)
  by_contra hge
  have hge := not_lt.1 hge
  have hgrow : ∀ t, 0 ≤ t → i 0 * exp (-∫ τ in Ioi (0 : ℝ), u τ) ≤ i t := fun t ht => by
    rw [h.i_eq_mul_exp hu ht]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hi0.le
    have h1 : ∫ τ in (0 : ℝ)..t, -u τ ≤ ∫ τ in (0 : ℝ)..t, ((β - u τ) * s τ - γ) :=
      intervalIntegral.integral_mono_on ht (hu.intervalIntegrable 0 t).neg (h.ii_growth hu ht)
        fun τ hτ => by
          have hsτ : threshold β γ 0 ≤ s τ := hge.trans (hsle τ hτ.1)
          rw [threshold, sub_zero, div_le_iff₀ hβ] at hsτ
          have hs1' : s τ ≤ 1 := (h.s_le hu huβ.le hs0.le hi0.le hτ.1).trans hs1
          nlinarith [mul_nonneg (hu.nonneg τ) (sub_nonneg.2 hs1')]
    have h2 : ∫ τ in (0 : ℝ)..t, u τ ≤ ∫ τ in Ioi (0 : ℝ), u τ := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_mono_set hL1 (ae_of_all _ fun τ => hu.nonneg τ)
        (ae_of_all _ fun x (hx : x ∈ Ioc 0 t) => Ioc_subset_Ioi_self hx)
    rw [intervalIntegral.integral_neg] at h1
    linarith
  have h1 := ge_of_tendsto hil (eventually_atTop.2 ⟨0, hgrow⟩)
  have h2 : 0 < i 0 * exp (-∫ τ in Ioi (0 : ℝ), u τ) := by positivity
  linarith

end IsSolution

/-! ### Viable and safe sets -/

/-- `σ log x - x` is non-decreasing on `(0, σ]`. -/
private theorem mul_log_sub_mono {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ σ) : σ * log a - a ≤ σ * log b - b := by
  have hb0 : 0 < b := ha.trans_le hab
  have h := one_sub_inv_le_log_of_pos (div_pos hb0 ha)
  rw [inv_div, log_div hb0.ne' ha.ne'] at h
  have h1 : σ * (1 - a / b) ≤ σ * (log b - log a) := mul_le_mul_of_nonneg_left h hσ.le
  have h2 : b - a ≤ σ * (1 - a / b) := by
    have : σ * (1 - a / b) - (b - a) = (σ - b) * (b - a) / b := by field_simp
    have : 0 ≤ (σ - b) * (b - a) / b :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hb0.le
    linarith
  nlinarith

/-- Staying below the boundary curve: the first integral does not increase. -/
private theorem le_of_firstIntegral_le {σ iM : ℝ} {s i : ℝ → ℝ} (hσ : 0 < σ)
    (hs : ∀ t, 0 ≤ t → 0 < s t) (hsle : ∀ t, 0 ≤ t → s t ≤ s 0)
    (hV : ∀ t, 0 ≤ t → firstIntegral σ (s t) (i t) ≤ firstIntegral σ (s 0) (i 0))
    (h0 : i 0 ≤ boundary σ iM (s 0)) {t : ℝ} (ht : 0 ≤ t) : i t ≤ iM := by
  have hVt := hV t ht
  have hs0 := hs 0 le_rfl
  have hst := hs t ht
  unfold firstIntegral at hVt
  rcases lt_or_ge (s 0) σ with hlt | hge
  · rw [boundary_of_lt hlt] at h0
    have := mul_log_sub_mono hσ hst (hsle t ht) hlt.le
    linarith
  · rw [boundary_of_le hge, log_div hs0.ne' hσ.ne', mul_sub] at h0
    have := level_le hσ hst 0
    linarith

/-- Leaving the region below the boundary curve: the first integral does not decrease and `s`
reaches `σ`. -/
private theorem exists_lt_of_firstIntegral_ge {σ iM : ℝ} {s i : ℝ → ℝ} (hσ : 0 < σ)
    (hs0 : 0 < s 0) (hcont : ContinuousOn s (Ici 0)) (hreach : ∃ T, 0 ≤ T ∧ s T ≤ σ)
    (hV : ∀ t, 0 ≤ t → firstIntegral σ (s 0) (i 0) ≤ firstIntegral σ (s t) (i t))
    (h0 : boundary σ iM (s 0) < i 0) : ∃ t, 0 ≤ t ∧ iM < i t := by
  rcases lt_or_ge (s 0) σ with hlt | hge
  · exact ⟨0, le_rfl, by rwa [boundary_of_lt hlt] at h0⟩
  obtain ⟨T, hT, hsT⟩ := hreach
  obtain ⟨c, hc, hsc⟩ :=
    intermediate_value_Icc' hT (hcont.mono Icc_subset_Ici_self) ⟨hsT, hge⟩
  refine ⟨c, hc.1, ?_⟩
  have hVc := hV c hc.1
  rw [boundary_of_le hge, log_div hs0.ne' hσ.ne', mul_sub] at h0
  unfold firstIntegral at hVc
  rw [hsc] at hVc
  linarith

namespace IsSolution

variable {β γ uMax : ℝ} {u s i : ℝ → ℝ}

/-- **Below `Φ_c`, every control `u ≥ c` respects the ICU constraint.** Let `γ > 0`, let `u`
be an admissible control with `uMax < β`, and let `c < β` with `c ≤ u(t)` for all `t`. A
trajectory with `s(0) > 0`, `i(0) ≥ 0` and `i(0) ≤ Φ_c(s(0))` satisfies `i(t) ≤ i_M` for all
`t ≥ 0`. For `c = 0` this covers every admissible control; for `c = uMax`, the maximal control.
Source: Freddi and Goreac, arXiv:2306.10513, Section 3 (laminar-flow argument). -/
theorem le_of_le_boundary (hu : IsAdmissible uMax u) (huβ : uMax < β) (hγ : 0 < γ)
    (h : IsSolution β γ u s i) (hs0 : 0 < s 0) (hi0 : 0 ≤ i 0) {c iM : ℝ} (hcβ : c < β)
    (hcu : ∀ t, c ≤ u t) (hle : i 0 ≤ boundary (threshold β γ c) iM (s 0)) {t : ℝ}
    (ht : 0 ≤ t) : i t ≤ iM :=
  le_of_firstIntegral_le (threshold_pos hγ hcβ) (fun _ ht => h.s_pos hu hs0 ht)
    (fun _ ht => h.s_le hu huβ.le hs0.le hi0 ht)
    (fun _ ht => h.antitoneOn_firstIntegral hu hs0 hi0 hγ.le hcβ hcu (mem_Ici.2 le_rfl)
      (mem_Ici.2 ht) ht) hle ht

/-- **Above `Φ_max`, every control breaches the ICU constraint.** Let `γ > 0`, let `u` be an
admissible control with `uMax < β`, and let `(s, i)` be a trajectory starting in `𝕋` with
`i(0) > Φ_max(s(0))`. Then `i(t) > i_M` for some `t ≥ 0`.
Source: Freddi and Goreac, arXiv:2306.10513, proof of Theorem 3.2. -/
theorem exists_lt_of_boundary_lt (hu : IsAdmissible uMax u) (huβ : uMax < β) (hγ : 0 < γ)
    (h : IsSolution β γ u s i) (hx : (s 0, i 0) ∈ triangle) {iM : ℝ}
    (hlt : boundary (threshold β γ uMax) iM (s 0) < i 0) : ∃ t, 0 ≤ t ∧ iM < i t := by
  have hs0 : 0 < s 0 := hx.1.1
  have hi0 : 0 < i 0 := hx.2.1.1
  obtain ⟨-, sInf, hsl, -, -, -, hσ⟩ := h.asymptotics hu huβ hγ hx
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hsl.eventually (gt_mem_nhds hσ))
  exact exists_lt_of_firstIntegral_ge (threshold_pos hγ huβ) hs0 h.continuousOn_s
    ⟨max T 0, le_max_right _ _, (hT _ (le_max_left _ _)).le⟩
    (fun t ht => h.monotoneOn_firstIntegral_max hu huβ hs0 hi0.le hγ.le (mem_Ici.2 le_rfl)
      (mem_Ici.2 ht) ht) hlt

end IsSolution

/-- **Trajectories of constant controls exist.** For `γ ≥ 0`, any constant control `c` and any
`s₀, i₀ ≥ 0`, the controlled SIR system has a trajectory with `s(0) = s₀`, `i(0) = i₀`: the
Kermack–McKendrick solution with transmission rate `β - c` and population `N = 1`.
Source: Freddi and Goreac, arXiv:2306.10513, Theorem 2.1 (for constant controls). -/
theorem exists_isSolution_const {β γ : ℝ} (hγ : 0 ≤ γ) (c : ℝ) {s₀ i₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hi₀ : 0 ≤ i₀) : ∃ s i : ℝ → ℝ, IsSolution β γ (fun _ => c) s i ∧ s 0 = s₀ ∧ i 0 = i₀ := by
  obtain ⟨S, I, R, hsol, hS0, hI0, -⟩ :=
    MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg (β := β - c) (N := 1) hγ hs₀
      hi₀ le_rfl
  have hdS := hsol.hasDerivAt_susceptible
  have hdI := hsol.hasDerivAt_infected
  have hcS : ContinuousOn S (Ici 0) := fun t ht => (hdS t ht).continuousAt.continuousWithinAt
  have hcI : ContinuousOn I (Ici 0) := fun t ht => (hdI t ht).continuousAt.continuousWithinAt
  have hsub : ∀ {t : ℝ}, 0 ≤ t → uIcc 0 t ⊆ Ici 0 := fun ht => by
    rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  refine ⟨S, I, ⟨hcS, hcI, fun t ht => ?_, fun t ht => ?_⟩, hS0, hI0⟩
  · have h1 := hcS.mono (hsub ht)
    have h2 := hcI.mono (hsub ht)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => hdS τ (hsub ht hτ))
      (ContinuousOn.intervalIntegrable (by fun_prop))
    simp only [div_one, intervalIntegral.integral_neg] at this
    change S t = S 0 - ∫ τ in (0 : ℝ)..t, (β - c) * S τ * I τ
    linarith
  · have h1 := hcS.mono (hsub ht)
    have h2 := hcI.mono (hsub ht)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => hdI τ (hsub ht hτ))
      (ContinuousOn.intervalIntegrable (by fun_prop))
    simp only [div_one] at this
    change I t = I 0 + ∫ τ in (0 : ℝ)..t, ((β - c) * S τ * I τ - γ * I τ)
    linarith

/-- **Uniqueness of trajectories.** Two trajectories of the same admissible control with the
same initial values agree on `[0, ∞)`. Source: Freddi and Goreac, arXiv:2306.10513,
Theorem 2.1. -/
theorem IsSolution.eq_of_initial {β γ uMax : ℝ} {u s i s' i' : ℝ → ℝ}
    (hu : IsAdmissible uMax u) (h : IsSolution β γ u s i) (h' : IsSolution β γ u s' i')
    (hs : s 0 = s' 0) (hi : i 0 = i' 0) {t : ℝ} (ht : 0 ≤ t) : s t = s' t ∧ i t = i' t := by
  set d : ℝ → ℝ := fun τ => |s τ - s' τ| + |i τ - i' τ| with hd
  have hcd : ContinuousOn d (Ici 0) := by
    have := h.continuousOn_s; have := h.continuousOn_i
    have := h'.continuousOn_s; have := h'.continuousOn_i
    fun_prop
  have hd0 : ∀ τ, 0 ≤ d τ := fun τ => by positivity
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuousOn_i.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h'.continuousOn_s.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
  set C := (|β| + |uMax|) * (|B₁| + |B₂|) with hC
  have hC0 : 0 ≤ C := by positivity
  -- Lipschitz estimate of the force term on `[0, t]`.
  have hpt : ∀ x ∈ Icc 0 t,
      |(β - u x) * s x * i x - (β - u x) * s' x * i' x| ≤ C * d x := by
    intro x hx
    have e : (β - u x) * s x * i x - (β - u x) * s' x * i' x =
        (β - u x) * ((s x - s' x) * i x + s' x * (i x - i' x)) := by ring
    rw [e, abs_mul]
    have hbu : |β - u x| ≤ |β| + |uMax| := (abs_sub _ _).trans (add_le_add le_rfl (by
      rw [abs_of_nonneg (hu.nonneg x)]; exact (hu.le x).trans (le_abs_self _)))
    have hi1 : |i x| ≤ |B₁| :=
      (by simpa [Real.norm_eq_abs] using hB₁ x hx : |i x| ≤ B₁).trans (le_abs_self _)
    have hs2 : |s' x| ≤ |B₂| :=
      (by simpa [Real.norm_eq_abs] using hB₂ x hx : |s' x| ≤ B₂).trans (le_abs_self _)
    have hinner : |(s x - s' x) * i x + s' x * (i x - i' x)| ≤ (|B₁| + |B₂|) * d x := by
      calc _ ≤ |s x - s' x| * |i x| + |s' x| * |i x - i' x| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |s x - s' x| * |B₁| + |B₂| * |i x - i' x| :=
            add_le_add (mul_le_mul_of_nonneg_left hi1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hs2 (abs_nonneg _))
        _ ≤ (|B₁| + |B₂|) * d x := by
            simp only [hd]
            nlinarith [mul_nonneg (abs_nonneg B₁) (abs_nonneg (i x - i' x)),
              mul_nonneg (abs_nonneg B₂) (abs_nonneg (s x - s' x))]
    calc |β - u x| * |(s x - s' x) * i x + s' x * (i x - i' x)|
        ≤ (|β| + |uMax|) * ((|B₁| + |B₂|) * d x) :=
          mul_le_mul hbu hinner (abs_nonneg _) (by positivity)
      _ = C * d x := by rw [hC]; ring
  have hdi : ∀ τ ∈ Icc 0 t, IntervalIntegrable d volume 0 τ := fun τ hτ =>
    (hcd.mono (by rw [uIcc_of_le hτ.1]; exact Icc_subset_Ici_self)).intervalIntegrable
  set K := 2 * C + |γ| with hK
  have hbound : ∀ τ ∈ Icc 0 t, d τ ≤ K * ∫ r in (0 : ℝ)..τ, d r := by
    intro τ hτ
    have hsub : ∀ x ∈ Ioc 0 τ, x ∈ Icc 0 t := fun x hx => ⟨hx.1.le, hx.2.trans hτ.2⟩
    have e1 : s τ - s' τ = ∫ r in (0 : ℝ)..τ,
        ((β - u r) * s' r * i' r - (β - u r) * s r * i r) := by
      rw [intervalIntegral.integral_sub (h'.ii_force hu hτ.1) (h.ii_force hu hτ.1),
        h.s_eq τ hτ.1, h'.s_eq τ hτ.1, hs]
      ring
    have e2 : i τ - i' τ = ∫ r in (0 : ℝ)..τ,
        (((β - u r) * s r * i r - γ * i r) - ((β - u r) * s' r * i' r - γ * i' r)) := by
      rw [intervalIntegral.integral_sub
        ((h.ii_force hu hτ.1).sub ((h.ii_i hτ.1).const_mul γ))
        ((h'.ii_force hu hτ.1).sub ((h'.ii_i hτ.1).const_mul γ)),
        h.i_eq τ hτ.1, h'.i_eq τ hτ.1, hi]
      ring
    have b1 : |s τ - s' τ| ≤ ∫ r in (0 : ℝ)..τ, C * d r := by
      rw [e1, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hτ.1 (ae_of_all _ fun x hx => ?_)
        ((hdi τ hτ).const_mul C)
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hpt x (hsub x hx)
    have b2 : |i τ - i' τ| ≤ ∫ r in (0 : ℝ)..τ, (C + |γ|) * d r := by
      rw [e2, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hτ.1 (ae_of_all _ fun x hx => ?_)
        ((hdi τ hτ).const_mul (C + |γ|))
      have e : ((β - u x) * s x * i x - γ * i x) - ((β - u x) * s' x * i' x - γ * i' x) =
          ((β - u x) * s x * i x - (β - u x) * s' x * i' x) - γ * (i x - i' x) := by ring
      rw [Real.norm_eq_abs, e]
      have hγi : |γ * (i x - i' x)| ≤ |γ| * d x := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
      calc _ ≤ |(β - u x) * s x * i x - (β - u x) * s' x * i' x| + |γ * (i x - i' x)| :=
            abs_sub _ _
        _ ≤ C * d x + |γ| * d x := add_le_add (hpt x (hsub x hx)) hγi
        _ = (C + |γ|) * d x := by ring
    rw [intervalIntegral.integral_const_mul] at b1 b2
    change |s τ - s' τ| + |i τ - i' τ| ≤ _
    rw [hK]
    linarith
  -- Grönwall's inequality for `D(τ) = ∫₀^τ d`.
  have hD := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (f := fun τ => ∫ r in (0 : ℝ)..τ, d r) (f' := d) (a := 0) (b := t)
    (by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := t)
        (f := d) ((hcd.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).integrableOn_compact
          isCompact_uIcc)
      rwa [uIcc_of_le ht] at this)
    (fun x hx => intervalIntegral.integral_hasDerivWithinAt_right (s := Ici x) (t := Ioi x)
      (hdi x ⟨hx.1, hx.2.le⟩)
      ((hcd.mono (Ioi_subset_Ici hx.1)).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi x)
      ((hcd x hx.1).mono (Ioi_subset_Ici hx.1)))
    (by simp)
    (fun x hx => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hd0 x),
        abs_of_nonneg (intervalIntegral.integral_nonneg hx.1 fun r _ => hd0 r)]
      exact hbound x ⟨hx.1, hx.2.le⟩)
  have h0 := hbound t ⟨ht, le_rfl⟩
  rw [hD t ⟨ht, le_rfl⟩, mul_zero] at h0
  have h1 : |s t - s' t| = 0 := le_antisymm (by linarith [abs_nonneg (i t - i' t)]) (abs_nonneg _)
  have h2 : |i t - i' t| = 0 := le_antisymm (by linarith [abs_nonneg (s t - s' t)]) (abs_nonneg _)
  exact ⟨sub_eq_zero.1 (abs_eq_zero.1 h1), sub_eq_zero.1 (abs_eq_zero.1 h2)⟩

/-- **Characterization of the viable set.** For `γ > 0`, `0 ≤ uMax < β` and every ICU capacity
`i_M`, `𝓑 = {(s, i) ∈ 𝕋 : 0 < i ≤ Φ_max(s)}`: from below `Φ_max` the constant control `uMax`
keeps `i ≤ i_M`, and from above it every admissible control breaches the constraint.
Source: Freddi and Goreac, arXiv:2306.10513, Theorem 3.2. -/
theorem viableSet_eq {β γ uMax iM : ℝ} (hγ : 0 < γ) (hu0 : 0 ≤ uMax) (huβ : uMax < β) :
    viableSet β γ uMax iM =
      {x | x ∈ triangle ∧ 0 < x.2 ∧ x.2 ≤ boundary (threshold β γ uMax) iM x.1} := by
  ext ⟨s₀, i₀⟩
  simp only [viableSet, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, u, hu, s, i, h, hs, hi, hle⟩
    refine ⟨hx, hx.2.1.1, not_lt.1 fun hlt => ?_⟩
    subst hs hi
    obtain ⟨t, ht, hlt'⟩ := h.exists_lt_of_boundary_lt hu huβ hγ hx hlt
    exact (hle t ht).not_gt hlt'
  · rintro ⟨hx, -, hle⟩
    have hu : IsAdmissible uMax fun _ => uMax := ⟨measurable_const, fun _ => hu0, fun _ => le_rfl⟩
    obtain ⟨s, i, h, hs, hi⟩ := exists_isSolution_const (β := β) hγ.le uMax hx.1.1.le hx.2.1.1.le
    refine ⟨hx, fun _ => uMax, hu, s, i, h, hs, hi, fun t ht => ?_⟩
    subst hs hi
    exact h.le_of_le_boundary hu huβ hγ hx.1.1 hx.2.1.1.le huβ (fun _ => le_rfl) hle ht

/-- **Characterization of the safe set.** For `β, γ > 0` and every ICU capacity `i_M`,
`𝓐 = {(s, i) ∈ 𝕋 : 0 < i ≤ Φ₀(s)}`. Source: Freddi and Goreac, arXiv:2306.10513,
Theorem 3.3. -/
theorem safeSet_eq {β γ iM : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    safeSet β γ iM = {x | x ∈ triangle ∧ 0 < x.2 ∧ x.2 ≤ boundary (threshold β γ 0) iM x.1} := by
  have hu : IsAdmissible 0 fun _ => (0 : ℝ) := ⟨measurable_const, fun _ => le_rfl, fun _ => le_rfl⟩
  ext ⟨s₀, i₀⟩
  simp only [safeSet, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, s, i, h, hs, hi, hle⟩
    refine ⟨hx, hx.2.1.1, not_lt.1 fun hlt => ?_⟩
    subst hs hi
    obtain ⟨t, ht, hlt'⟩ := h.exists_lt_of_boundary_lt hu hβ hγ hx hlt
    exact (hle t ht).not_gt hlt'
  · rintro ⟨hx, -, hle⟩
    obtain ⟨s, i, h, hs, hi⟩ := exists_isSolution_const (β := β) hγ.le 0 hx.1.1.le hx.2.1.1.le
    refine ⟨hx, s, i, h, hs, hi, fun t ht => ?_⟩
    subst hs hi
    exact h.le_of_le_boundary hu hβ hγ hx.1.1 hx.2.1.1.le hβ (fun _ => le_rfl) hle ht

/-- **From the safe set, no control can breach the ICU constraint.** For `γ > 0`, an
admissible control `u` with `uMax < β`, and a trajectory starting at a point of `𝓐`,
`i(t) ≤ i_M` for all `t ≥ 0`. This strengthens the defining property of `𝓐` in
Freddi and Goreac, arXiv:2306.10513, Definition 3.1, which asks it of `u ≡ 0` only. -/
theorem le_of_mem_safeSet {β γ uMax iM : ℝ} {u s i : ℝ → ℝ} (hu : IsAdmissible uMax u)
    (huβ : uMax < β) (hγ : 0 < γ) (h : IsSolution β γ u s i) (hx : (s 0, i 0) ∈ safeSet β γ iM)
    {t : ℝ} (ht : 0 ≤ t) : i t ≤ iM := by
  have hβ : 0 < β := (hu.nonneg 0).trans_lt ((hu.le 0).trans_lt huβ)
  rw [safeSet_eq hβ hγ] at hx
  exact h.le_of_le_boundary hu huβ hγ hx.1.1.1 hx.1.2.1.1.le hβ hu.nonneg hx.2.2 ht

end Domains.Biology.Epidemiology.ICUConstrainedSIR
