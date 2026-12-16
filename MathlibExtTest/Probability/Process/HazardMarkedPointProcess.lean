/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.HazardMarkedPointProcess

/-!
# Tests for marked point processes with history-dependent rates

With rate `0` no event happens almost surely; a process that has one event at rate `1` and
then stops has the exponential density for its event time; a two-mark process (`Y := Bool`) with
rates `2` and `1` has density `2 exp (-3 t)` for mark `true` and `exp (-3 t)` for mark `false`;
and a process of constant rate `1` has exactly `K` events with probability `0`, for every `K`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExtTest.Probability.Process.HazardMarkedPointProcess

open HazardProcess

/-- With rate `0`, the process has no event almost surely. -/
example : inputMeasure (eventSet (X := Unit) (Y := Unit) (fun _ _ _ => (0 : ℝ))
    (fun _ _ => ()) () 0 0 (fun _ => ()) univ) = 1 := by
  have hint : ∀ x : Unit,
      LocallyIntegrable (totalRate (fun _ _ (_ : Unit) => (0 : ℝ)) x) volume := by
    intro x
    have : totalRate (fun (_ : Unit) _ (_ : Unit) => (0 : ℝ)) x = fun _ => 0 :=
      funext fun _ => by simp [totalRate]
    rw [this]
    exact locallyIntegrable_const _
  have h := measure_eventSet (rate := fun (_ : Unit) _ (_ : Unit) => (0 : ℝ))
    (next := fun _ _ => ()) (fun _ _ _ => le_rfl) (fun _ _ => measurable_const) hint 0 ()
    le_rfl (fun _ => ()) MeasurableSet.univ
  rw [ENNReal.ofReal_zero] at h
  rw [h]
  simp [density, totalRate, volume_pi]

/-- The rates of a process with one event at rate `1`, after which nothing happens: the state
`true` is armed, `false` is spent. -/
noncomputable def oneShotRate (x : Bool) (_ : ℝ) (_ : Unit) : ℝ := if x then 1 else 0

/-- The density of exactly one event at time `t > 0` is `exp (-t)`. -/
example {t : Fin 1 → ℝ} (ht : 0 < t 0) :
    density oneShotRate (fun _ _ => false) 1 true 0 (fun _ => ()) t =
      ENNReal.ofReal (Real.exp (-t 0)) := by
  simp [density, oneShotRate, totalRate, indicator_of_mem (show t 0 ∈ Ioi 0 from ht)]

/-- With constant rate `1`, the probability of exactly `K` events vanishes: the density is
`0` for every `K`. -/
example (K : ℕ) (t : Fin K → ℝ) :
    density (X := Unit) (Y := Unit) (fun _ _ _ => (1 : ℝ)) (fun _ _ => ()) K () 0
      (fun _ => ()) t = 0 := by
  have hint : ∀ x : Unit,
      LocallyIntegrable (totalRate (fun _ _ (_ : Unit) => (1 : ℝ)) x) volume := by
    intro x
    have : totalRate (fun (_ : Unit) _ (_ : Unit) => (1 : ℝ)) x = fun _ => 1 :=
      funext fun _ => by simp [totalRate]
    rw [this]
    exact locallyIntegrable_const _
  rw [density_eq (fun _ _ _ => zero_le_one) hint]
  have htot : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (totalRate (X := Unit) (Y := Unit)
      (fun _ _ _ => (1 : ℝ)) (stateBefore (fun _ _ => ()) K () (fun _ => ()) t u) u) = ⊤ := by
    simp [totalRate]
  rw [htot]
  simp

/-- The rates of a two-mark process (`Y := Bool`) that fires once with rate `2` for mark `true`
and rate `1` for mark `false`, then stops. -/
noncomputable def twoMarkRate (x : Bool) (_ : ℝ) (y : Bool) : ℝ :=
  if x then (if y then 2 else 1) else 0

/-- For the two-mark process, the density of one event of mark `true` at time `t > 0` is
`2 exp (-3 t)`. -/
example {t : Fin 1 → ℝ} (ht : 0 < t 0) :
    density twoMarkRate (fun _ _ => false) 1 true 0 (fun _ => true) t =
      ENNReal.ofReal (2 * Real.exp (-(3 * t 0))) := by
  have htot : ∀ u : ℝ, totalRate twoMarkRate true u = 3 := fun _ => by
    simp [totalRate, twoMarkRate]
    norm_num
  have htot0 : ∀ u : ℝ, totalRate twoMarkRate false u = 0 := fun _ => by
    simp [totalRate, twoMarkRate]
  simp [density, twoMarkRate, indicator_of_mem (show t 0 ∈ Ioi 0 from ht), htot, htot0, mul_comm]

/-- For the two-mark process, the density of one event of mark `false` at time `t > 0` is
`exp (-3 t)`. -/
example {t : Fin 1 → ℝ} (ht : 0 < t 0) :
    density twoMarkRate (fun _ _ => false) 1 true 0 (fun _ => false) t =
      ENNReal.ofReal (Real.exp (-(3 * t 0))) := by
  have htot : ∀ u : ℝ, totalRate twoMarkRate true u = 3 := fun _ => by
    simp [totalRate, twoMarkRate]
    norm_num
  have htot0 : ∀ u : ℝ, totalRate twoMarkRate false u = 0 := fun _ => by
    simp [totalRate, twoMarkRate]
  simp [density, twoMarkRate, indicator_of_mem (show t 0 ∈ Ioi 0 from ht), htot, htot0, mul_comm]

end MathlibExtTest.Probability.Process.HazardMarkedPointProcess
