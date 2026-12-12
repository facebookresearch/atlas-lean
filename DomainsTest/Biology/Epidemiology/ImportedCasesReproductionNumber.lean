/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ImportedCasesReproductionNumber
import Mathlib.Tactic.NormNum

/-! Tests of reproduction-number estimation with imported cases, on the one-day serial interval
`w_1 = 1`: an imported case is an infector in the total infectiousness, the window and its cut at
day `0`, the posterior shape (which reads the local counts only), the conjugate posterior when the
window has no local case, a one-component serial-interval mixture, and the zero mass of the delay
of `0` days in the discretized serial interval. -/

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.Epidemiology.ImportedCasesReproductionNumber

namespace DomainsTest.Biology.Epidemiology.ImportedCasesReproductionNumber

-- The one-day serial interval: `w_1 = 1` and `w_s = 0` for `s ≠ 1`.
noncomputable def oneDayWeights : ℕ → ℝ := fun s => if s = 1 then 1 else 0

theorem oneDayWeights_nonneg (s : ℕ) : 0 ≤ oneDayWeights s := by
  unfold oneDayWeights
  split_ifs <;> norm_num

-- One imported case on day `0` and no local case: the total infectiousness of day `1` is `1`.
example : totalInfectiousness (fun _ => 0) (fun u => if u = 0 then 1 else 0) oneDayWeights 1 =
    1 := by
  simp [totalInfectiousness, oneDayWeights]

-- The same curve has no infectiousness on day `2`: the one-day serial interval reads day `1`.
example : totalInfectiousness (fun _ => 0) (fun u => if u = 0 then 1 else 0) oneDayWeights 2 =
    0 := by
  simp [totalInfectiousness, oneDayWeights]

-- A local and an imported case on day `0` count alike.
example : totalInfectiousness (fun u => if u = 0 then 1 else 0) (fun u => if u = 0 then 1 else 0)
    oneDayWeights 1 = 2 := by
  simp [totalInfectiousness, oneDayWeights]
  norm_num

example : window 2 5 = {3, 4, 5} := by decide

-- The window is cut at day `0` when `τ > t`.
example : window 3 1 = {0, 1} := by decide

-- Two local cases on each of the two days of the window `{2, 3}` and the prior shape `1`.
example : posteriorShape 1 (fun _ => 2) 1 3 = 5 := by
  simp [posteriorShape, window]
  norm_num

-- With no local case in the window, the hypothesis on days without infectiousness holds, and the
-- posterior is a gamma density of shape `a`.
example (Iimp : ℕ → ℕ) (R : ℝ) :
    windowLikelihood (fun _ => 0) Iimp oneDayWeights 1 3 R * gammaPDFReal 2 1⁻¹ R /
        ∫ r, windowLikelihood (fun _ => 0) Iimp oneDayWeights 1 3 r ∂gammaMeasure 2 1⁻¹ =
      gammaPDFReal 2 (posteriorScale 1 (fun _ => 0) Iimp oneDayWeights 1 3)⁻¹ R := by
  have h := (posterior_eq_gammaPDFReal two_pos one_pos oneDayWeights_nonneg (fun _ => 0) Iimp 1 3
    (fun _ _ _ => rfl)).2.1 R
  rwa [show posteriorShape 2 (fun _ => 0) 1 3 = 2 by simp [posteriorShape]] at h

-- A one-component mixture is a probability law.
example (Iloc Iimp : ℕ → ℕ)
    (hpos : ∀ k ∈ window 1 3, totalInfectiousness Iloc Iimp oneDayWeights k = 0 → Iloc k = 0) :
    IsProbabilityMeasure (posteriorMixture 1 1 Iloc Iimp 1 3 (fun _ : Fin 1 => oneDayWeights)) :=
  (posteriorMixture_eq_withDensity one_pos one_pos Iloc Iimp 1 3 one_pos _
    (fun _ => oneDayWeights_nonneg) (fun _ => hpos)).1

-- The delay of `0` days gets no mass.
example (g : ℝ → ℝ) : discretizedSerialInterval g 0 = 0 := by
  simp [discretizedSerialInterval, serialIntervalMass]

end DomainsTest.Biology.Epidemiology.ImportedCasesReproductionNumber
