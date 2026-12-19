/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Analysis.ODE.FilippovSolution
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Ring

/-!
# The SIR model with a threshold-triggered lockdown

The SIR equations with a state-dependent contact rate,
`x' = -x y f(y)`, `y' = x y f(y) - γ y`, `z' = γ y`, in which a central planner lowers the
contact rate from `β` to `β̄ < β` once the infected fraction reaches the threshold `k`:
`f(y) = β` for `y < k` and `f(y) = β̄` for `y ≥ k`.  The right-hand side is discontinuous across
`y = k`, so solutions are taken in the sense of Filippov
(`MathlibExt.Analysis.ODE.FilippovSolution.IsFilippovSolution`).

## Main definitions

* `lockdownContact β β' k`: the threshold contact rate.
* `feedbackField f γ`, `lockdownField β β' γ k`: the vector field of the feedback SIR system, and
  its instance for the threshold contact rate.
* `uncontrolledPeak ε ρ`: the maximum `1 - ρ + ρ log ρ - ρ log (1 - ε)` of the infected fraction
  of the uncontrolled SIR model with `ρ = γ / β`, started at `(1 - ε, ε, 0)`.
* `lockdownFloor ε ρ ρ'`: the infected fraction `m(ε, ρ, ρ')` at which the uncontrolled orbit
  reaches the susceptible fraction `ρ' = γ / β̄`, or `ε` when it starts below `ρ'`.

## References

* M. Alutto, G. Como, F. Fagnani, "On SIR epidemic models with feedback-controlled interactions
  and network effects", arXiv:2105.01538, Section 2 (equation (1), Remark 1 with equation (6))
  and Section 3 (equations (7) and (8)), https://doi.org/10.48550/arXiv.2105.01538; published in
  CDC 2021, pp. 5562–5567, https://doi.org/10.1109/CDC45484.2021.9683007.
-/

@[expose] public section

open Real Filter

namespace Domains.Biology.Epidemiology.ThresholdLockdownSIR

/-- The threshold contact rate: `β` while the infected fraction is below `k`, and the reduced
rate `β'` once it reaches `k`.

Source: Alutto, Como and Fagnani, arXiv:2105.01538, Section 3, equation (7). -/
noncomputable def lockdownContact (β β' k y : ℝ) : ℝ := if y < k then β else β'

/-- The vector field `(x, y, z) ↦ (-x y f(y), x y f(y) - γ y, γ y)` of the SIR model with contact
rate `f` depending on the infected fraction and recovery rate `γ`.

Source: Alutto, Como and Fagnani, arXiv:2105.01538, Section 2, equation (1), for a contact rate
depending on the infected fraction `y` only. -/
def feedbackField (f : ℝ → ℝ) (γ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(p.1 * p.2.1 * f p.2.1), p.1 * p.2.1 * f p.2.1 - γ * p.2.1, γ * p.2.1)

/-- The vector field of the SIR model under the threshold lockdown: contact rate `β` below the
infected threshold `k`, and `β'` from `k` on.

Source: Alutto, Como and Fagnani, arXiv:2105.01538, Section 3, equations (1) and (7). -/
noncomputable def lockdownField (β β' γ k : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  feedbackField (lockdownContact β β' k) γ

/-- The quantity `1 - ρ + ρ log ρ - ρ log (1 - ε)`. With `ρ = γ / β` and `ρ < 1 - ε`, it is the
maximal infected fraction that the source gives for the uncontrolled SIR model started at
`(x, y, z) = (1 - ε, ε, 0)`.

Source: Alutto, Como and Fagnani, arXiv:2105.01538, Section 2, Remark 1, equation (6). -/
noncomputable def uncontrolledPeak (ε ρ : ℝ) : ℝ := 1 - ρ + ρ * log ρ - ρ * log (1 - ε)

/-- The infected fraction `m(ε, ρ, ρ')` of the uncontrolled orbit from `(1 - ε, ε, 0)` at the
susceptible fraction `ρ'`, `1 - ρ' + ρ log (ρ' / (1 - ε))`, when `ρ' ≤ 1 - ε`; and `ε` when
`1 - ε < ρ'`. Here `ρ = γ / β` and `ρ' = γ / β'`.

Source: Alutto, Como and Fagnani, arXiv:2105.01538, Section 3, equation (8); the boundary value
`ρ' = 1 - ε` (where the two branches agree, `lockdownFloor_of_eq`) is derived here. -/
noncomputable def lockdownFloor (ε ρ ρ' : ℝ) : ℝ :=
  if ρ' ≤ 1 - ε then 1 - ρ' + ρ * log (ρ' / (1 - ε)) else ε

/-- Below the threshold the threshold field is the uncontrolled `β`-SIR field.

Source: derived here. -/
theorem lockdownField_of_lt {β β' γ k : ℝ} {p : ℝ × ℝ × ℝ} (h : p.2.1 < k) :
    lockdownField β β' γ k p = feedbackField (fun _ => β) γ p := by
  simp [lockdownField, feedbackField, lockdownContact, h]

/-- From the threshold on, the threshold field is the locked-down `β'`-SIR field.

Source: derived here. -/
theorem lockdownField_of_ge {β β' γ k : ℝ} {p : ℝ × ℝ × ℝ} (h : k ≤ p.2.1) :
    lockdownField β β' γ k p = feedbackField (fun _ => β') γ p := by
  simp [lockdownField, feedbackField, lockdownContact, not_lt.mpr h]

/-- Away from the threshold `y = k` the threshold field is continuous.

Source: derived here. -/
theorem continuousAt_lockdownField {β β' γ k : ℝ} {p : ℝ × ℝ × ℝ} (h : p.2.1 ≠ k) :
    ContinuousAt (lockdownField β β' γ k) p := by
  have hcont : ∀ c : ℝ, Continuous (feedbackField (fun _ => c) γ) := by
    intro c
    unfold feedbackField
    fun_prop
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hev : lockdownField β β' γ k =ᶠ[nhds p] feedbackField (fun _ => β) γ := by
      have : ∀ᶠ q : ℝ × ℝ × ℝ in nhds p, q.2.1 < k :=
        (continuous_fst.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hlt)
      exact this.mono fun q hq => lockdownField_of_lt hq
    exact ((hcont β).continuousAt).congr hev.symm
  · have hev : lockdownField β β' γ k =ᶠ[nhds p] feedbackField (fun _ => β') γ := by
      have : ∀ᶠ q : ℝ × ℝ × ℝ in nhds p, k < q.2.1 :=
        (continuous_fst.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hgt)
      exact this.mono fun q hq => lockdownField_of_ge hq.le
    exact ((hcont β').continuousAt).congr hev.symm

open MathlibExt.Analysis.ODE.FilippovSolution MeasureTheory Set

/-- On the threshold `y = k`, the uncontrolled field `feedbackField β` (the limit from `y < k`) is
a Filippov value of the threshold field.

Source: derived here. -/
theorem feedbackField_below_mem_filippovSet {β β' γ k : ℝ} {p : ℝ × ℝ × ℝ} (hp : p.2.1 = k) :
    feedbackField (fun _ => β) γ p ∈ filippovSet (lockdownField β β' γ k) p := by
  have hopen : IsOpenMap (fun q : ℝ × ℝ × ℝ => q.2.1) := isOpenMap_fst.comp isOpenMap_snd
  have hcont : Continuous (fun q : ℝ × ℝ × ℝ => q.2.1) := continuous_fst.comp continuous_snd
  refine mem_filippovSet_of_eqOn_open (U := {q : ℝ × ℝ × ℝ | q.2.1 < k})
    (isOpen_lt hcont continuous_const) ?_ (fun q hq => lockdownField_of_lt hq) ?_
  · have h := hopen.preimage_closure_eq_closure_preimage hcont (Iio k)
    have : p ∈ (fun q : ℝ × ℝ × ℝ => q.2.1) ⁻¹' closure (Iio k) := by
      rw [closure_Iio]; exact le_of_eq hp
    rw [h] at this
    exact this
  · unfold feedbackField
    fun_prop

/-- On the threshold `y = k`, the locked-down field `feedbackField β'` (the limit from `y > k`) is
a Filippov value of the threshold field.

Source: derived here. -/
theorem feedbackField_above_mem_filippovSet {β β' γ k : ℝ} {p : ℝ × ℝ × ℝ} (hp : p.2.1 = k) :
    feedbackField (fun _ => β') γ p ∈ filippovSet (lockdownField β β' γ k) p := by
  have hopen : IsOpenMap (fun q : ℝ × ℝ × ℝ => q.2.1) := isOpenMap_fst.comp isOpenMap_snd
  have hcont : Continuous (fun q : ℝ × ℝ × ℝ => q.2.1) := continuous_fst.comp continuous_snd
  refine mem_filippovSet_of_eqOn_open (U := {q : ℝ × ℝ × ℝ | k < q.2.1})
    (isOpen_lt continuous_const hcont) ?_ (fun q hq => lockdownField_of_ge (le_of_lt hq)) ?_
  · have h := hopen.preimage_closure_eq_closure_preimage hcont (Ioi k)
    have : p ∈ (fun q : ℝ × ℝ × ℝ => q.2.1) ⁻¹' closure (Ioi k) := by
      rw [closure_Ioi]; exact le_of_eq hp.symm
    rw [h] at this
    exact this
  · unfold feedbackField
    fun_prop

/-- **The segment between the one-sided fields on the threshold.** On `y = k` every convex
combination of the uncontrolled field `feedbackField β` and the locked-down field
`feedbackField β'` is a Filippov value of the threshold field: the Filippov set at a point of the
threshold contains the segment joining the two one-sided limits.

Source: derived here. -/
theorem segment_subset_filippovSet_lockdownField {β β' γ k : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p.2.1 = k) :
    segment ℝ (feedbackField (fun _ => β) γ p) (feedbackField (fun _ => β') γ p) ⊆
      filippovSet (lockdownField β β' γ k) p :=
  (convex_filippovSet _ p).segment_subset (feedbackField_below_mem_filippovSet hp)
    (feedbackField_above_mem_filippovSet hp)

/-- The two branches of `lockdownFloor` agree at `ρ' = 1 - ε`.

Source: derived here. -/
theorem lockdownFloor_of_eq {ε ρ : ℝ} : lockdownFloor ε ρ (1 - ε) = ε := by
  by_cases h : 1 - ε = 0
  · simp [lockdownFloor, h]
    linarith
  · have h1 : (1 - ε) / (1 - ε) = 1 := div_self h
    simp [lockdownFloor, h1]

/-- At `ρ = 1 - ε` the uncontrolled peak is the initial infected fraction `ε`.

Source: derived here. -/
theorem uncontrolledPeak_of_eq (ε : ℝ) : uncontrolledPeak ε (1 - ε) = ε := by
  simp only [uncontrolledPeak]
  ring

end Domains.Biology.Epidemiology.ThresholdLockdownSIR
